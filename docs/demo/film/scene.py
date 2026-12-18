"""Build and render the 3D shots of the NoCompiler demo film in Blender (EEVEE).

    blender -b --factory-startup -P scene.py -- OUT_DIR [--stills 3,10,25] [--from F --to F] [--anchors]
                                                 [--pct 50] [--samples 32] [--no-blur]

One set, a workshop: the Compiler's bench on the left, a conveyor running
right through the inspection bench (the Checker's), and a crate at the end.
Every transform, light and screen is a pure function of time, `update(t)`,
called before each frame. Textures come from textures.py (OUT_DIR/tex) and
Poly Haven (OUT_DIR/polyhaven, assets.py). Frames go to OUT_DIR/frames;
compose.py adds captions, grading and the end card.
"""

import json
import math
import os
import random
import sys

import bpy
from mathutils import Euler, Vector

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import content  # noqa: E402
import kit  # noqa: E402
import robots  # noqa: E402
import story  # noqa: E402
from kit import (box, cylinder, empty, lerp, parent, plane, principled, pulse, ramp, smooth,  # noqa: E402
                 sphere, vlerp)
from story import V_BELT, X_A, X_B, X_BELT0, X_BELT1, X_GATE, Y_SPOT, Z_TOP  # noqa: E402
from timeline import BEAT, FPS, H, NFRAMES, STORY, TAGS, W, shot, to_story  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else []
OUT = os.path.abspath(argv[0] if argv else os.path.join(HERE, "..", "out"))
TEX = os.path.join(OUT, "tex")
PH = os.path.join(OUT, "polyhaven")
FONTS = os.path.join(OUT, "fonts")
SYMBOL_BOLD = os.environ.get("NOC_FILM_SYMBOLS_BOLD", "/usr/share/fonts/dejavu-sans-mono-fonts/DejaVuSansMono-Bold.ttf")
META = json.load(open(os.path.join(TEX, "blocks.json")))


def arg(name, default=None):
    return argv[argv.index(name) + 1] if name in argv else default


P = lambda *v: Vector(v)  # noqa: E731

WHITE = (0.85, 0.92, 1.0)
RED = (1.0, 0.06, 0.04)
GREEN = (0.16, 0.95, 0.45)
CYAN = robots.CYAN
WARM = (1.0, 0.62, 0.32)

# ---------------------------------------------------------------- render setup

for ob in list(bpy.data.objects):
    bpy.data.objects.remove(ob)
sc = bpy.context.scene
sc.render.engine = "BLENDER_EEVEE"
sc.render.resolution_x, sc.render.resolution_y = W, H
sc.render.resolution_percentage = int(arg("--pct", "100"))
sc.render.fps = FPS
sc.render.image_settings.file_format = "PNG"
ee = sc.eevee
ee.taa_render_samples = int(arg("--samples", "48"))
for attr, val in [("use_raytracing", True), ("ray_tracing_method", "SCREEN"), ("volumetric_tile_size", "4"),
                  ("volumetric_samples", 64), ("volumetric_ray_depth", 1), ("volumetric_end", 16.0),
                  ("use_shadows", True), ("shadow_ray_count", 2), ("shadow_step_count", 8),
                  ("use_volumetric_shadows", True), ("fast_gi_method", "GLOBAL_ILLUMINATION"),
                  ("shadow_pool_size", "1024"), ("clamp_surface_indirect", 10.0)]:
    if hasattr(ee, attr):
        try:
            setattr(ee, attr, val)
        except Exception:
            pass
if hasattr(ee, "ray_tracing_options"):
    ee.ray_tracing_options.resolution_scale = "1"
sc.view_settings.view_transform = "AgX"
try:
    sc.view_settings.look = "AgX - Medium High Contrast"
except Exception:
    pass

world = bpy.data.worlds.new("dark")
sc.world = world
world.use_nodes = True
wn = world.node_tree
bgn = wn.nodes["Background"]
bgn.inputs["Color"].default_value = (0.006, 0.006, 0.008, 1)
bgn.inputs["Strength"].default_value = 1.0

# ---------------------------------------------------------------- materials

M_FLOOR = kit.pbr("floor", PH, "concrete_floor_worn_001", "2k", scale=0.35, tint=(0.55, 0.52, 0.5), rough=(0.35, 0.9))
M_WALL = kit.pbr("wall", PH, "factory_brick", "2k", scale=0.4, tint=(0.42, 0.38, 0.36), rough=(0.5, 1.0))
M_WOOD = kit.pbr("bench_wood", PH, "wood_table_001", "2k", scale=0.8, tint=(0.8, 0.7, 0.62), rough=(0.25, 0.7))
M_PLATE = kit.pbr("steel_plate", PH, "metal_plate", "2k", scale=0.9, tint=(0.22, 0.23, 0.25), rough=(0.25, 0.6), metal=0.9)
M_STEEL = kit.noise_rough(principled("steel", (0.30, 0.31, 0.33), rough=0.35, metal=1.0), 20, 0.25, 0.5, 0.02)
M_DARKSTEEL = kit.noise_rough(principled("darksteel", (0.045, 0.046, 0.05), rough=0.4, metal=0.9), 18, 0.3, 0.55, 0.02)
M_RUBBER = principled("rubber", (0.012, 0.012, 0.013), rough=0.75)
M_YELLOW = kit.noise_rough(principled("hazard", (0.55, 0.36, 0.02), rough=0.5), 25, 0.4, 0.7, 0.05)
M_BLOCK = kit.noise_rough(principled("block_body", (0.03, 0.032, 0.036), rough=0.3, metal=0.85), 30, 0.22, 0.4, 0.01)
M_RIM = kit.glow_lit("block_rim", (0.02, 0.02, 0.02), rough=0.2, strength=5.0)
M_BAR = kit.emissive("line_bar", (1, 1, 1), 1.6, by_object=True, blend=True)
M_STRIP = kit.glow_lit("light_strip", (0.03, 0.03, 0.03), rough=0.25, strength=7.0)
M_SPARK = kit.emissive("spark", (1, 1, 1), 40.0, by_object=True)
M_GLOW = kit.emissive("glow_obj", (1, 1, 1), 6.0, by_object=True, blend=True)


def belt_material():
    """Dark rubber with ribs; the ribs slide along +X with the belt."""
    m, nt, out = kit.nodes_mat("belt")
    b = nt.nodes.new("ShaderNodeBsdfPrincipled")
    b.inputs["Base Color"].default_value = (0.014, 0.014, 0.016, 1)
    b.inputs["Roughness"].default_value = 0.7
    tc = nt.nodes.new("ShaderNodeTexCoord")
    mp = nt.nodes.new("ShaderNodeMapping")
    mp.name = "belt_offset"
    nt.links.new(tc.outputs["Object"], mp.inputs["Vector"])
    wv = nt.nodes.new("ShaderNodeTexWave")
    wv.wave_type = "BANDS"
    wv.bands_direction = "X"
    wv.inputs["Scale"].default_value = 3.0
    wv.inputs["Distortion"].default_value = 0.0
    nt.links.new(mp.outputs[0], wv.inputs["Vector"])
    bp = nt.nodes.new("ShaderNodeBump")
    bp.inputs["Strength"].default_value = 0.35
    nt.links.new(wv.outputs["Fac"], bp.inputs["Height"])
    nt.links.new(bp.outputs["Normal"], b.inputs["Normal"])
    nt.links.new(b.outputs[0], out.inputs[0])
    return m, mp


M_BELT, BELT_MAP = belt_material()


def face_material(key):
    """A block's face: dark glass with the code glowing; the object's colour R
    reveals the text top-down (0..1), G scales its brightness."""
    m, nt, out = kit.nodes_mat("face_" + key)
    b = nt.nodes.new("ShaderNodeBsdfPrincipled")
    b.inputs["Base Color"].default_value = (0.01, 0.011, 0.013, 1)
    b.inputs["Roughness"].default_value = 0.22
    b.inputs["Metallic"].default_value = 0.2
    tex = nt.nodes.new("ShaderNodeTexImage")
    tex.image = kit.image(os.path.join(TEX, f"block_{key}.png"))
    tex.interpolation = "Cubic"
    tc = nt.nodes.new("ShaderNodeTexCoord")
    nt.links.new(tc.outputs["UV"], tex.inputs["Vector"])
    sep = nt.nodes.new("ShaderNodeSeparateXYZ")
    nt.links.new(tc.outputs["UV"], sep.inputs[0])
    oi = nt.nodes.new("ShaderNodeObjectInfo")
    sc_ = nt.nodes.new("ShaderNodeSeparateColor")
    nt.links.new(oi.outputs["Color"], sc_.inputs[0])
    # mask = uv.y > 1 - reveal
    one_minus = nt.nodes.new("ShaderNodeMath")
    one_minus.operation = "SUBTRACT"
    one_minus.inputs[0].default_value = 1.0
    nt.links.new(sc_.outputs[0], one_minus.inputs[1])
    gt = nt.nodes.new("ShaderNodeMath")
    gt.operation = "GREATER_THAN"
    nt.links.new(sep.outputs[1], gt.inputs[0])
    nt.links.new(one_minus.outputs[0], gt.inputs[1])
    mask = nt.nodes.new("ShaderNodeMath")
    mask.operation = "MULTIPLY"
    nt.links.new(gt.outputs[0], mask.inputs[0])
    nt.links.new(tex.outputs["Alpha"], mask.inputs[1])
    strength = nt.nodes.new("ShaderNodeMath")
    strength.operation = "MULTIPLY"
    nt.links.new(mask.outputs[0], strength.inputs[0])
    nt.links.new(sc_.outputs[1], strength.inputs[1])
    s2 = nt.nodes.new("ShaderNodeMath")
    s2.operation = "MULTIPLY"
    s2.inputs[1].default_value = 2.6
    nt.links.new(strength.outputs[0], s2.inputs[0])
    nt.links.new(tex.outputs["Color"], b.inputs["Emission Color"])
    nt.links.new(s2.outputs[0], b.inputs["Emission Strength"])
    nt.links.new(b.outputs[0], out.inputs[0])
    return m


def scratches(m, amount=0.22):
    """Scratches and scuffs: thin bright streaks and broad worn patches."""
    nt = m.node_tree
    b = [n for n in nt.nodes if n.bl_idname == "ShaderNodeBsdfPrincipled"][0]
    tc = nt.nodes.new("ShaderNodeTexCoord")
    mp = nt.nodes.new("ShaderNodeMapping")
    mp.inputs["Scale"].default_value = (2.0, 90.0, 2.0)
    mp.inputs["Rotation"].default_value = (0.3, 0.0, 0.5)
    nt.links.new(tc.outputs["Object"], mp.inputs["Vector"])
    nz = nt.nodes.new("ShaderNodeTexNoise")
    nz.inputs["Scale"].default_value = 6.0
    nz.inputs["Detail"].default_value = 4.0
    nt.links.new(mp.outputs[0], nz.inputs["Vector"])
    cr = nt.nodes.new("ShaderNodeMapRange")
    cr.inputs["From Min"].default_value = 0.70
    cr.inputs["From Max"].default_value = 0.78
    nt.links.new(nz.outputs["Fac"], cr.inputs["Value"])
    nz2 = nt.nodes.new("ShaderNodeTexNoise")
    nz2.inputs["Scale"].default_value = 14.0
    nz2.inputs["Detail"].default_value = 10.0
    nt.links.new(tc.outputs["Object"], nz2.inputs["Vector"])
    cr2 = nt.nodes.new("ShaderNodeMapRange")
    cr2.inputs["From Min"].default_value = 0.58
    cr2.inputs["From Max"].default_value = 0.72
    cr2.inputs["To Max"].default_value = 0.5
    nt.links.new(nz2.outputs["Fac"], cr2.inputs["Value"])
    mx = nt.nodes.new("ShaderNodeMath")
    mx.operation = "MAXIMUM"
    nt.links.new(cr.outputs["Result"], mx.inputs[0])
    nt.links.new(cr2.outputs["Result"], mx.inputs[1])
    mul = nt.nodes.new("ShaderNodeMath")
    mul.operation = "MULTIPLY"
    mul.inputs[1].default_value = amount * 4
    nt.links.new(mx.outputs[0], mul.inputs[0])
    col = nt.nodes.new("ShaderNodeMix")
    col.data_type = "RGBA"
    col.inputs["A"].default_value = b.inputs["Base Color"].default_value[:]
    col.inputs["B"].default_value = (0.30, 0.29, 0.27, 1)
    nt.links.new(mul.outputs[0], col.inputs["Factor"])
    nt.links.new(col.outputs["Result"], b.inputs["Base Color"])
    return m


def dent_bump(m):
    """Shading-only dents: a lumpy normal from cloudy noise and a few round pits."""
    nt = m.node_tree
    b = [n for n in nt.nodes if n.bl_idname == "ShaderNodeBsdfPrincipled"][0]
    tc = nt.nodes.new("ShaderNodeTexCoord")
    nz = nt.nodes.new("ShaderNodeTexNoise")
    nz.inputs["Scale"].default_value = 7.0
    nz.inputs["Detail"].default_value = 2.0
    nt.links.new(tc.outputs["Object"], nz.inputs["Vector"])
    vo = nt.nodes.new("ShaderNodeTexVoronoi")
    vo.inputs["Scale"].default_value = 9.0
    nt.links.new(tc.outputs["Object"], vo.inputs["Vector"])
    pit = nt.nodes.new("ShaderNodeMapRange")
    pit.inputs["From Min"].default_value = 0.0
    pit.inputs["From Max"].default_value = 0.22
    pit.inputs["To Min"].default_value = -1.0
    pit.inputs["To Max"].default_value = 0.0
    nt.links.new(vo.outputs["Distance"], pit.inputs["Value"])
    add = nt.nodes.new("ShaderNodeMath")
    add.operation = "ADD"
    nt.links.new(nz.outputs["Fac"], add.inputs[0])
    nt.links.new(pit.outputs["Result"], add.inputs[1])
    bp = nt.nodes.new("ShaderNodeBump")
    bp.inputs["Strength"].default_value = 0.55
    bp.inputs["Distance"].default_value = 0.02
    nt.links.new(add.outputs[0], bp.inputs["Height"])
    nt.links.new(bp.outputs["Normal"], b.inputs["Normal"])
    return m


FACE_MATS = {}
for k in META:
    if not k.startswith("_"):
        FACE_MATS[(k, False)] = face_material(k)
        FACE_MATS[(k, True)] = dent_bump(scratches(face_material(k), amount=0.07))
        FACE_MATS[(k, True)].name = "face_worn_" + k
M_BLOCK_WORN = scratches(kit.noise_rough(principled("block_worn", (0.045, 0.043, 0.042), rough=0.42, metal=0.8), 30, 0.3, 0.6, 0.03),
                         amount=0.35)
DENTS = []
for i in range(5):
    tx = bpy.data.textures.new(f"dents{i}", "VORONOI" if i % 2 else "CLOUDS")
    tx.noise_scale = 0.07 + 0.02 * i
    DENTS.append(tx)

# ---------------------------------------------------------------- the room

floor = plane("floor", 30, 30, M_FLOOR)
floor.rotation_euler = (math.radians(-90), 0, 0)
floor.location = (0, 0, 0)
back = box("back_wall", (16, 0.3, 6), (0.5, 2.45, 3.0), M_WALL)
left = box("left_wall", (0.3, 14, 6), (-5.4, -2.0, 3.0), M_WALL)
right_w = box("right_wall", (0.3, 14, 6), (7.6, -2.0, 3.0), M_WALL)
ceiling = box("ceiling", (16, 14, 0.2), (0.5, -2.0, 4.6), M_DARKSTEEL)
for i, x in enumerate((-4.0, -1.2, 1.6, 4.4)):
    box(f"beam{i}", (0.22, 12, 0.35), (x, -2.0, 4.35), M_DARKSTEEL, bev=0.01)

# high windows in the back wall: cool night light, shafts through the haze
M_WINDOW = kit.emissive("window", (0.45, 0.6, 1.0), 2.2)
M_MULLION = principled("mullion", (0.02, 0.02, 0.022), rough=0.5, metal=0.6)
for i, x in enumerate((-3.2, -0.2, 2.8)):
    plane(f"window{i}", 1.5, 1.3, M_WINDOW, (x, 2.29, 3.25))
    for k in (-1, 0, 1):
        box(f"mull_v{i}{k}", (0.04, 0.05, 1.3), (x + k * 0.5, 2.27, 3.25), M_MULLION)
    box(f"mull_h{i}", (1.5, 0.05, 0.04), (x, 2.27, 3.25), M_MULLION)
    kit.area_light(f"window_light{i}", (x, 2.2, 3.25), (x + 0.9, -2.2, 0.0), 1.4, (0.55, 0.68, 1.0), 220.0,
                   size_y=1.2, spread=math.radians(14))

# the loading door, far right: warm daylight beyond
M_DAY = kit.emissive("daylight", (1.0, 0.86, 0.7), 3.0)
plane("door_light", 2.0, 2.8, M_DAY, (5.9, 2.31, 1.4))
for x in (4.85, 6.95):
    box(f"door_post{x}", (0.14, 0.2, 2.9), (x, 2.25, 1.45), M_YELLOW, bev=0.01)
box("door_head", (2.3, 0.2, 0.16), (5.9, 2.25, 2.9), M_YELLOW, bev=0.01)
kit.area_light("door_spill", (5.9, 2.6, 1.6), (5.4, -1.0, 0.6), 2.0, (1.0, 0.84, 0.66), 400.0, size_y=2.8)

# haze
fog = box("haze", (13.0, 14.0, 4.5), (0.5, -4.6, 2.25))
fm, fnt, fout = kit.nodes_mat("haze")
vol = fnt.nodes.new("ShaderNodeVolumePrincipled")
vol.inputs["Density"].default_value = float(arg("--haze", "0.03"))
vol.inputs["Anisotropy"].default_value = 0.45
fnt.links.new(vol.outputs[0], fout.inputs["Volume"])
fog.data.materials.append(fm)

# ---------------------------------------------------------------- the Compiler's bench

BX = X_A - 0.25
box("cbench_top", (1.9, 0.86, 0.07), (BX, 0.0, Z_TOP - 0.035), M_WOOD, bev=0.008)
for sx in (-1, 1):
    for sy in (-1, 1):
        box(f"cbench_leg{sx}{sy}", (0.07, 0.07, Z_TOP - 0.07), (BX + sx * 0.88, sy * 0.36, (Z_TOP - 0.07) / 2), M_DARKSTEEL, bev=0.005)
box("cbench_shelf", (1.8, 0.76, 0.03), (BX, 0.0, 0.22), M_DARKSTEEL, bev=0.004)
box("cbench_apron", (1.9, 0.03, 0.12), (BX, -0.42, Z_TOP - 0.12), M_DARKSTEEL, bev=0.004)


def place_model(asset, loc, yaw=0.0, scale=1.0):
    path = os.path.join(PH, asset, f"{asset}_1k.gltf")
    if not os.path.exists(path):
        return None
    r = kit.import_gltf(path, asset)
    r.location = loc
    r.rotation_euler = (0, 0, yaw)
    r.scale = (scale, scale, scale)
    return r


place_model("metal_tool_chest", (BX - 0.45, 0.05, 0.235), yaw=0.0, scale=0.9)
place_model("metal_tool_chest", (-4.6, 1.6, 0.0), yaw=math.radians(10))
place_model("steel_frame_shelves_03", (-1.4, 2.0, 0.0))
place_model("steel_frame_shelves_03", (3.2, 2.0, 0.0), yaw=math.radians(180))
place_model("drill_press_01", (-4.6, 0.4, 0.0), yaw=math.radians(80))
place_model("Barrel_01", (4.2, 1.55, 0.0))
place_model("Barrel_01", (4.75, 1.75, 0.0), yaw=1.0)
for i, (x, y, z, yaw) in enumerate([(6.4, 0.9, 0.0, 0.2), (6.75, 1.1, 0.0, -0.3), (6.55, 1.0, 0.345, 0.5),
                                     (6.6, -0.9, 0.0, 0.1), (-4.9, -0.8, 0.0, 0.4)]):
    place_model("cardboard_box_01", (x, y, z), yaw=yaw, scale=1.6)
for x in (X_A - 0.1, X_GATE):
    lamp = place_model("caged_hanging_light", (x, 0.05, 2.75), yaw=0.0)
    cylinder(f"cord{x}", 0.006, 1.8, (x - 0.5, 0.05, 3.65), M_RUBBER)
    cylinder(f"cord2{x}", 0.006, 1.8, (x + 0.5, 0.05, 3.65), M_RUBBER)
    cylinder(f"lamp_tube{x}", 0.018, 0.95, (x, 0.05, 2.1), kit.emissive(f"tube{x}", (1.0, 0.8, 0.6) if x < 0 else (0.85, 0.92, 1.0), 6.0),
             rot=(0, math.pi / 2, 0))
# the Compiler's practical: a warm work lamp over his bench
L_WORK = kit.spot_light("work_lamp", (X_A - 0.1, 0.0, 2.02), (X_A - 0.2, 0.0, Z_TOP), WARM, 260.0, angle=75, blend=0.7, radius=0.25)
L_WORK_FILL = kit.area_light("work_fill", (X_A - 0.1, -1.6, 2.2), (X_A, 0.4, 1.1), 1.8, (1.0, 0.75, 0.55), 70.0)
L_GATE = kit.spot_light("gate_lamp", (X_GATE, -0.1, 2.0), (X_GATE, 0.0, Z_TOP), (0.85, 0.9, 1.0), 180.0, angle=70, blend=0.7, radius=0.25)
L_KEY = kit.area_light("room_key", (-0.5, -4.5, 3.4), (-0.5, 0.5, 0.9), 4.0, (0.75, 0.82, 1.0), 120.0)
L_RIM = kit.area_light("room_rim", (0.0, 2.0, 3.2), (0.0, -1.0, 1.0), 5.0, (0.6, 0.72, 1.0), 160.0, size_y=1.0)

# the sheet chute: a tube from the ceiling that drops source code onto a reading stand
STAND = P(X_A - 0.72, -0.02, Z_TOP + 0.22)
STAND_N = P(0.78, -0.55, 0.30).normalized()
chute = cylinder("chute", 0.13, 1.9, (STAND.x - 0.05, 0.05, 3.25), M_STEEL, bev=0.01)
cylinder("chute_mouth", 0.16, 0.12, (STAND.x - 0.05, 0.05, 2.28), M_YELLOW, r2=0.13, bev=0.01)
stand = box("stand", (0.36, 0.48, 0.015), (0, 0, 0), M_DARKSTEEL, bev=0.004)
stand.location = STAND - STAND_N * 0.012
stand.rotation_euler = STAND_N.to_track_quat("Z", "Y").to_euler()
cylinder("stand_post", 0.012, 0.2, (STAND.x - 0.06, STAND.y + 0.05, Z_TOP + 0.1), M_STEEL)
CHUTE_MOUTH = P(STAND.x - 0.05, 0.05, 2.2)

# ---------------------------------------------------------------- the conveyor

BL = X_BELT1 - X_BELT0 + 0.3
BC = (X_BELT0 + X_BELT1) / 2
belt = box("belt", (BL, 0.62, 0.04), (BC, 0.0, Z_TOP - 0.02), M_BELT)
for sy in (-1, 1):
    box(f"rail{sy}", (BL + 0.1, 0.04, 0.12), (BC, sy * 0.34, Z_TOP - 0.03), M_YELLOW, bev=0.008)
    box(f"rail_lip{sy}", (BL + 0.1, 0.05, 0.015), (BC, sy * 0.345, Z_TOP + 0.035), M_STEEL, bev=0.004)
ROLLERS = []
for i in range(int(BL / 0.25)):
    x = X_BELT0 - 0.15 + i * 0.25
    if abs(x - X_GATE) < 0.7:
        continue
    r = cylinder(f"roller{i}", 0.035, 0.6, (x, 0, Z_TOP - 0.08), M_STEEL, rot=(math.pi / 2, 0, 0), seg=16)
    ROLLERS.append(r)
for i, x in enumerate([X_BELT0 + 0.3, X_BELT0 + 1.8, X_GATE + 1.3, X_GATE + 2.6, X_BELT1 - 0.2]):
    for sy in (-1, 1):
        box(f"belt_leg{i}{sy}", (0.06, 0.06, Z_TOP - 0.1), (x, sy * 0.3, (Z_TOP - 0.1) / 2), M_DARKSTEEL, bev=0.004)
# the crate at the end
CRATE = P(X_BELT1 + 0.55, 0.0, 0.0)
for nm, size, off in [("front", (0.9, 0.04, 0.7), (0, -0.48, 0.35)), ("back", (0.9, 0.04, 0.7), (0, 0.48, 0.35)),
                      ("left", (0.04, 1.0, 0.7), (-0.45, 0, 0.35)), ("right", (0.04, 1.0, 0.7), (0.45, 0, 0.35)),
                      ("bottom", (0.9, 1.0, 0.04), (0, 0, 0.04))]:
    box("crate_" + nm, size, CRATE + Vector(off), M_WOOD, bev=0.006)

# ---------------------------------------------------------------- the inspection bench

PED_W, PED_D = 1.4, 1.1
ped = box("pedestal", (PED_W, PED_D, Z_TOP - 0.06), (X_GATE, 0.0, (Z_TOP - 0.06) / 2), M_PLATE, bev=0.02)
box("ped_plinth", (PED_W + 0.08, PED_D + 0.08, 0.08), (X_GATE, 0.0, 0.04), M_DARKSTEEL, bev=0.01)
box("ped_cap", (PED_W + 0.04, PED_D + 0.04, 0.05), (X_GATE, 0.0, Z_TOP - 0.065), M_DARKSTEEL, bev=0.01)
for sy in (-1, 1):
    box(f"ped_strip{sy}", (PED_W - 0.04, 0.012, 0.012), (X_GATE, sy * (PED_D / 2 + 0.006), Z_TOP - 0.1), M_STRIP)

# the engraving: Fn.check_sound, cut into a steel plate on the base's front
TH = META["_theorem"]
PLATE_W = 1.22
PLATE_H = PLATE_W * TH["h_px"] / TH["w_px"]
PLATE_Y = -PED_D / 2 - 0.012
PLATE_Z = 0.50


def engraving_material():
    m, nt, out = kit.nodes_mat("engraving")
    b = nt.nodes.new("ShaderNodeBsdfPrincipled")
    b.inputs["Metallic"].default_value = 1.0
    b.inputs["Base Color"].default_value = (0.62, 0.6, 0.56, 1)
    tex = nt.nodes.new("ShaderNodeTexImage")
    tex.image = kit.image(os.path.join(TEX, "theorem.png"), non_color=True)
    tex.interpolation = "Cubic"
    tc = nt.nodes.new("ShaderNodeTexCoord")
    nt.links.new(tc.outputs["UV"], tex.inputs["Vector"])
    # brushed steel: stretched noise for roughness
    mp = nt.nodes.new("ShaderNodeMapping")
    mp.inputs["Scale"].default_value = (1.0, 60.0, 1.0)
    nt.links.new(tc.outputs["UV"], mp.inputs["Vector"])
    nz = nt.nodes.new("ShaderNodeTexNoise")
    nz.inputs["Scale"].default_value = 40.0
    nz.inputs["Detail"].default_value = 6.0
    nt.links.new(mp.outputs[0], nz.inputs["Vector"])
    mr = nt.nodes.new("ShaderNodeMapRange")
    mr.inputs["To Min"].default_value = 0.16
    mr.inputs["To Max"].default_value = 0.34
    nt.links.new(nz.outputs["Fac"], mr.inputs["Value"])
    # inside the cuts: darker and rougher
    mix_r = nt.nodes.new("ShaderNodeMix")
    mix_r.data_type = "FLOAT"
    nt.links.new(tex.outputs["Color"], mix_r.inputs["Factor"])
    nt.links.new(mr.outputs["Result"], mix_r.inputs["A"])
    mix_r.inputs["B"].default_value = 0.55
    nt.links.new(mix_r.outputs["Result"], b.inputs["Roughness"])
    mix_c = nt.nodes.new("ShaderNodeMix")
    mix_c.data_type = "RGBA"
    nt.links.new(tex.outputs["Color"], mix_c.inputs["Factor"])
    mix_c.inputs["A"].default_value = (0.62, 0.6, 0.56, 1)
    mix_c.inputs["B"].default_value = (0.12, 0.09, 0.05, 1)
    nt.links.new(mix_c.outputs["Result"], b.inputs["Base Color"])
    bp = nt.nodes.new("ShaderNodeBump")
    bp.inputs["Strength"].default_value = 0.9
    bp.inputs["Distance"].default_value = 0.002
    bp.invert = True
    nt.links.new(tex.outputs["Color"], bp.inputs["Height"])
    nt.links.new(bp.outputs["Normal"], b.inputs["Normal"])
    # a warm fill in the cuts, raised in the Lean shot (the object's alpha)
    oi = nt.nodes.new("ShaderNodeObjectInfo")
    em = nt.nodes.new("ShaderNodeMath")
    em.operation = "MULTIPLY"
    nt.links.new(tex.outputs["Color"], em.inputs[0])
    nt.links.new(oi.outputs["Alpha"], em.inputs[1])
    b.inputs["Emission Color"].default_value = (1.0, 0.62, 0.28, 1)
    nt.links.new(em.outputs[0], b.inputs["Emission Strength"])
    nt.links.new(b.outputs[0], out.inputs[0])
    return m


engr = plane("engraving", PLATE_W, PLATE_H, engraving_material(), (X_GATE, PLATE_Y - 0.004, PLATE_Z))
box("engraving_frame", (PLATE_W + 0.06, 0.012, PLATE_H + 0.06), (X_GATE, PLATE_Y + 0.004, PLATE_Z), M_DARKSTEEL, bev=0.004)
for sx in (-1, 1):
    for sz in (-1, 1):
        sphere(f"plate_bolt{sx}{sz}", 0.009, (X_GATE + sx * (PLATE_W / 2 + 0.014), PLATE_Y - 0.004, PLATE_Z + sz * (PLATE_H / 2 + 0.014)),
               M_STEEL, seg=12, rings=6)
L_RAKE = kit.spot_light("rake", (X_GATE - 1.0, PLATE_Y - 0.5, PLATE_Z + 0.35), (X_GATE, PLATE_Y, PLATE_Z), (1.0, 0.85, 0.7),
                        0.0, angle=30, blend=0.8, radius=0.02)

# the gantry: two posts behind the belt, a crossbar, a scan head over the belt
GY = 0.40
GTOP = 2.02
POSTS = []
for sx in (-1, 1):
    POSTS.append(box(f"post{sx}", (0.14, 0.14, GTOP - Z_TOP + 0.06), (X_GATE + sx * 0.55, GY, (GTOP + Z_TOP) / 2), M_DARKSTEEL, bev=0.01))
box("crossbar", (1.28, 0.16, 0.14), (X_GATE, GY, GTOP), M_DARKSTEEL, bev=0.012)
box("boom", (0.12, 0.78, 0.09), (X_GATE, GY - 0.36, GTOP - 0.03), M_DARKSTEEL, bev=0.01)
HEAD_POS = P(X_GATE, -0.32, GTOP - 0.12)
box("scan_head", (0.42, 0.14, 0.12), HEAD_POS, M_DARKSTEEL, bev=0.015)
EMITTER = HEAD_POS + P(0, -0.075, -0.03)
STRIPS = [box("scan_emitter", (0.38, 0.012, 0.03), EMITTER, M_STRIP)]
for sx in (-1, 1):
    STRIPS.append(box(f"post_strip{sx}", (0.02, 0.012, GTOP - Z_TOP - 0.1), (X_GATE + sx * 0.55, GY - 0.074, (GTOP + Z_TOP) / 2), M_STRIP))
STRIPS.append(box("bar_strip", (1.0, 0.012, 0.02), (X_GATE, GY - 0.082, GTOP - 0.03), M_STRIP))
L_STATE = kit.area_light("gate_state", HEAD_POS + P(0, 0.0, -0.08), (X_GATE, -0.1, Z_TOP), 0.5, WHITE, 0.0, size_y=0.2)
L_STATE2 = kit.point_light("gate_state2", (X_GATE, -0.75, Z_TOP + 0.35), WHITE, 0.0, radius=0.2)

# the monitor, on an arm from the left post
MON_C = P(X_GATE - 0.98, -0.52, 1.52)
MON_N = P(0.32, -1.0, 0.0).normalized()  # facing direction
mon = box("monitor", (0.70, 0.045, 0.46), (0, 0, 0), M_DARKSTEEL, bev=0.012)
mon.location = MON_C + MON_N * -0.03
mon.rotation_euler = kit.face_euler(MON_N)
cylinder("monitor_arm", 0.018, 0.75, (X_GATE - 0.78, 0.0, 1.52), M_STEEL, rot=(math.pi / 2, 0, math.radians(-25)))
SCREEN_IMG = kit.image(os.path.join(TEX, "screen", "0001.png"))
m_scr, snt, sout = kit.nodes_mat("screen")
stex = snt.nodes.new("ShaderNodeTexImage")
stex.image = SCREEN_IMG
semit = snt.nodes.new("ShaderNodeEmission")
semit.inputs["Strength"].default_value = 1.8
snt.links.new(stex.outputs["Color"], semit.inputs["Color"])
sgl = snt.nodes.new("ShaderNodeBsdfGlossy")
sgl.inputs["Roughness"].default_value = 0.08
sgl.inputs["Color"].default_value = (0.06, 0.06, 0.06, 1)
sadd = snt.nodes.new("ShaderNodeAddShader")
snt.links.new(semit.outputs[0], sadd.inputs[0])
snt.links.new(sgl.outputs[0], sadd.inputs[1])
snt.links.new(sadd.outputs[0], sout.inputs[0])
screen = plane("screen", 0.64, 0.40, m_scr)
screen.location = MON_C + MON_N * 0.0
screen.rotation_euler = kit.face_euler(MON_N)
L_SCREEN = kit.area_light("screen_light", MON_C + MON_N * 0.05, MON_C + MON_N * 1.0, 0.6, (0.9, 0.9, 1.0), 0.0, size_y=0.4)

# the hatch the Checker rises from
HATCH = P(X_GATE, 0.88, 0.0)
hatch = box("hatch_glow", (0.62, 0.62, 0.004), HATCH + P(0, 0, 0.003), M_GLOW)
box("hatch_frame", (0.72, 0.72, 0.01), HATCH + P(0, 0, 0.001), M_YELLOW)
L_HATCH = kit.point_light("hatch_light", HATCH + P(0, 0, 0.25), WHITE, 0.0, radius=0.3)

# ---------------------------------------------------------------- blocks

D_BLOCK = 0.22


def dent(ob, root, i, strength, subdiv):
    """Dents (inward only), in the block's own space so body and face agree."""
    sd = ob.modifiers.new("sub", "SUBSURF")
    sd.subdivision_type = "SIMPLE"
    sd.levels = sd.render_levels = subdiv
    d = ob.modifiers.new("dent", "DISPLACE")
    d.texture = DENTS[i % len(DENTS)]
    d.texture_coords = "OBJECT"
    d.texture_coords_object = root
    d.mid_level = 1.0
    d.strength = strength
    return ob


class Block:
    def __init__(self, name, key, worn=False, base=1.0, seed=0):
        m = META[key]
        self.worn, self.base = worn, base
        self.key, self.w, self.h = key, m["w"], m["h"]
        self.lines = m["lines"]
        self.pitch = m["pitch"] * self.h
        self.line_w = m["line_w"]
        self.H = self.h + 0.03
        self.root = empty(name)
        self.body = box(name + "_body", (self.w + 0.03, D_BLOCK, self.H), (0, 0, self.H / 2),
                        M_BLOCK_WORN if worn else M_BLOCK, bev=0.012)
        parent(self.body, self.root)
        self.face = plane(name + "_face", self.w, self.h, FACE_MATS[(key, worn)], (0, -D_BLOCK / 2 - 0.0015, self.H / 2))
        parent(self.face, self.root)
        if worn:
            # real dents in the body (inward, so it never covers the face); the
            # face stays flat and gets its dents in shading (dent_bump)
            dent(self.body, self.root, seed, 0.02, 4)
        self.rims = []
        hw, hh = self.w / 2 + 0.006, self.h / 2 + 0.006
        for i, (sz, off) in enumerate([((self.w + 0.024, 0.006, 0.006), (0, 0, hh)), ((self.w + 0.024, 0.006, 0.006), (0, 0, -hh)),
                                       ((0.006, 0.006, self.h + 0.012), (-hw, 0, 0)), ((0.006, 0.006, self.h + 0.012), (hw, 0, 0))]):
            r = box(f"{name}_rim{i}", sz, (off[0], -D_BLOCK / 2 - 0.003, self.H / 2 + off[2]), M_RIM)
            parent(r, self.root)
            self.rims.append(r)
        self.bars = []
        for i in range(2):
            b = plane(f"{name}_bar{i}", self.w * 0.96, self.pitch * 1.05, M_BAR, (0, -D_BLOCK / 2 - 0.004 - 0.001 * i, 0))
            parent(b, self.root)
            self.bars.append(b)
        self.parts = [self.root, self.body, self.face] + self.rims + self.bars

    def line_z(self, i):
        """Local z of line i's centre (i may be fractional)."""
        i0 = max(0, min(len(self.lines) - 1, int(math.floor(i))))
        i1 = min(len(self.lines) - 1, i0 + 1)
        v = lerp(self.lines[i0], self.lines[i1], i - i0) if i1 != i0 else self.lines[i0]
        return self.H / 2 - self.h / 2 + v * self.h

    def set(self, loc, reveal=1.0, grow=1.0, rim=(0.6, 0.7, 0.8), rim_glow=0.15, text=1.0, hidden=False, scale=1.0):
        for p in self.parts:
            p.hide_render = hidden
        if hidden:
            return
        self.root.location = loc
        s = scale * self.base
        self.root.scale = (s, s, s * max(0.02, grow))
        self.face.color = (reveal, text, 0, 1)
        for r in self.rims:
            r.color = (*rim, rim_glow)
        for b in self.bars:
            b.hide_render = True

    def bar(self, i, line, color, alpha):
        b = self.bars[i]
        b.hide_render = alpha <= 0.01
        if b.hide_render:
            return
        b.location.z = self.line_z(line)
        b.color = (*color, alpha)

    def face_point(self, line=None):
        z = self.line_z(line) if line is not None else self.H / 2
        s = self.root.scale
        return self.root.location + Vector((0, (-D_BLOCK / 2 - 0.003) * s.y, z * s.z))


BLOCKS = {}
for sname in ("s1", "s7"):
    for i, (a, b, p, who, key) in enumerate(story.BUILDS[sname]):
        BLOCKS[(sname, i)] = Block(f"blk_{sname}_{i}", key, worn=who == "compiler", seed=i)
B_BUG = Block("blk_bug", "o3", worn=True, base=1.2, seed=2)  # shot 2: the Compiler builds the -O3 block
B_REBUILD = Block("blk_rebuild", "g1", worn=True, seed=3)
B_O3 = Block("blk_o3", "o3", worn=True, base=1.2, seed=1)
B_AI = Block("blk_ai", "ai", base=0.6)

# the capability: a small hexagonal chip the checker hangs on the bug block
M_CAP = kit.glow_lit("cap", (0.02, 0.05, 0.03), rough=0.2, strength=2.2)
cap = cylinder("cap_chip", 0.04, 0.012, (0, 0, 0), M_CAP, seg=6, rot=(math.pi / 2, 0, 0))
cap_ring = kit.torus("cap_ring", 0.046, 0.003, (0, 0, 0), M_CAP, rot=(math.pi / 2, 0, 0), seg=6, mseg=6)
cap_text = kit.text_obj("cap_text", "cap", 0.026, principled("cap_ink", (0.0, 0.0, 0.0), 0.6), os.path.join(FONTS, "IBMPlexMono-SemiBold.ttf"))
cap_text.rotation_euler = (math.pi / 2, 0, 0)
L_CAP = kit.point_light("cap_light", (0, 0, 0), GREEN, 0.0, radius=0.02)
CAP_PARTS = [cap, cap_ring, cap_text]

# the equivalence sign between the two blocks
M_EQ = kit.glow_lit("equiv_sign", (0.05, 0.05, 0.05), rough=0.3, strength=2.5)
eq = kit.text_obj("equiv", "≡", 0.17, M_EQ, SYMBOL_BOLD, extrude=0.008)
eq.rotation_euler = (math.pi / 2, 0, 0)
L_EQ = kit.point_light("equiv_light", (0, 0, 0), GREEN, 0.0, radius=0.05)

# the scan fan: a triangle from the emitter to the two ends of the scanned line
fan_me = bpy.data.meshes.new("fan")
fan_me.from_pydata([(0, 0, 0), (1, 0, 0), (0, 1, 0)], [], [(0, 1, 2)])
FANS = []
for i in range(2):
    f = kit.link(bpy.data.objects.new(f"fan{i}", fan_me.copy()))
    f.data.materials.append(M_BAR)
    FANS.append(f)

# ---------------------------------------------------------------- sheets

SHEET_W, SHEET_H = 0.27, 0.38


def sheet_material(key):
    m, nt, out = kit.nodes_mat("sheet_" + key)
    b = nt.nodes.new("ShaderNodeBsdfPrincipled")
    # matte paper: a glossy sheen lays a white veil over the code
    b.inputs["Roughness"].default_value = 0.95
    if "Specular IOR Level" in b.inputs:
        b.inputs["Specular IOR Level"].default_value = 0.08
    tex = nt.nodes.new("ShaderNodeTexImage")
    tex.image = kit.image(os.path.join(TEX, f"sheet_{key}.png"))
    nt.links.new(tex.outputs["Color"], b.inputs["Base Color"])
    if "Subsurface Weight" in b.inputs:
        b.inputs["Subsurface Weight"].default_value = 0.05
    nt.links.new(b.outputs[0], out.inputs[0])
    m.use_backface_culling = False
    return m


SHEET_MATS = {k: sheet_material(k) for k in content.sheets()}
SHEETS = []
for i, (a, b, key) in enumerate(story.sheets()):
    s = plane(f"sheet{i}", SHEET_W, SHEET_H, SHEET_MATS[key])
    sub = s.modifiers.new("sub", "SUBSURF")
    sub.levels = sub.render_levels = 0
    s.data.polygons[0].use_smooth = True
    SHEETS.append((a, b, key, s))

# ---------------------------------------------------------------- sparks

N_SPARK = 72
SPARKS = []
for i in range(N_SPARK):
    sp = box(f"spark{i}", (0.0035, 0.0035, 0.028), (0, 0, 0), M_SPARK)
    sp.hide_render = True
    SPARKS.append(sp)
L_SPARK = kit.point_light("spark_light", (0, 0, 0), (1.0, 0.6, 0.25), 0.0, radius=0.02)

STRIKES = story.strikes()

# ---------------------------------------------------------------- characters

COMP = robots.Compiler(PH)
AGENT = robots.Agent()
CHECK = robots.Checker()
COMP_POS = P(X_A - 0.02, 0.62, 0.0)
CHECK_POS = P(X_GATE, 0.90, 0.0)

# ---------------------------------------------------------------- camera

cam_data = bpy.data.cameras.new("cam")
cam_data.dof.use_dof = True
cam_data.sensor_width = 36
cam_data.clip_start = 0.03
cam_data.clip_end = 200
cam = kit.link(bpy.data.objects.new("cam", cam_data))
sc.camera = cam


def bug_x(t):
    """The bug block's x in shot 3: it rides in and stops under the scan head."""
    return X_GATE - V_BELT * max(0.0, BEAT["scan0"] - t)


def pair_layout():
    w1, w2 = (B_O3.w + 0.03) * B_O3.base, (B_AI.w + 0.03) * B_AI.base
    total = w1 + 0.20 + w2
    left = X_GATE - total / 2
    return left + w1 / 2, left + w1 + 0.20 + w2 / 2, left + w1 + 0.10


O3_X, AI_X, EQ_X = pair_layout()
MON_EYE = MON_C + MON_N * 1.15

# camera segments: (t0, t1, [keys]); a hard cut between segments.
# key: (t, pos, look, lens, fstop, focus point)
CAM = [
    # 1. the workshop: from the sheet stand out to the whole line, the bench dark
    (0.0, 8.0, [
        (0.0, P(X_A + 0.45, -1.7, 1.62), P(X_A - 0.3, 0.15, 1.25), 34, 2.4, P(X_A - 0.2, 0.0, 1.2)),
        (3.2, P(X_A + 1.5, -2.6, 1.8), P(X_A - 0.1, 0.3, 1.25), 32, 2.8, P(X_A, 0.4, 1.2)),
        (8.0, P(2.6, -5.6, 2.55), P(0.3, 0.4, 1.05), 26, 4.0, P(0.0, 0.0, 1.1)),
    ]),
    # 2. a C function's sheet, the -O3 build
    (8.0, 10.3, [
        (8.0, STAND + STAND_N * 0.78 + P(0, 0, 0.06), STAND + P(0, 0, 0.01), 42, 2.8, STAND),
        (10.3, STAND + STAND_N * 0.66 + P(0, 0, 0.05), STAND + P(0, 0, 0.01), 42, 2.8, STAND),
    ]),
    (10.3, 12.2, [
        (10.3, P(X_A + 0.85, -1.5, 1.55), P(X_A - 0.25, 0.0, 1.12), 36, 2.2, P(X_A - 0.1, 0.0, 1.1)),
        (12.2, P(X_A + 0.55, -1.2, 1.32), P(X_A - 0.1, -0.05, 1.05), 42, 2.2, P(X_A, -0.08, 1.0)),
    ]),
    (12.2, 13.7, [   # the finished -O3 block's face
        (12.2, P(X_A + 0.16, -1.16, 1.2), P(X_A, Y_SPOT, 1.15), 42, 2.8, P(X_A, Y_SPOT - 0.13, 1.15)),
        (13.7, P(X_A + 0.12, -1.04, 1.18), P(X_A, Y_SPOT, 1.15), 42, 2.8, P(X_A, Y_SPOT - 0.13, 1.15)),
    ]),
    (13.7, 15.0, [   # he ships it
        (13.7, P(X_A + 0.6, -1.7, 1.35), P(X_A + 0.3, 0.0, 1.0), 38, 2.8, P(X_A + 0.3, -0.08, 1.0)),
        (15.0, P(X_A + 1.9, -1.8, 1.3), P(X_BELT0 + 0.5, 0.0, 1.0), 38, 2.8, P(X_BELT0 + 0.5, -0.08, 1.0)),
    ]),
    # 3. the Checker takes its place; the block is stopped at `lw`
    (15.0, 17.3, [
        (15.0, P(X_GATE + 1.5, -3.3, 1.45), P(X_GATE, 0.5, 1.3), 30, 2.8, P(X_GATE, 0.6, 1.3)),
        (17.3, P(X_GATE + 0.8, -2.5, 1.4), P(X_GATE, 0.2, 1.2), 34, 2.8, P(X_GATE, 0.0, 1.1)),
    ]),
    (17.3, 19.7, [
        (17.3, P(X_GATE + 0.2, -1.05, 1.13), P(X_GATE + 0.05, -0.1, 1.02), 42, 2.8, P(X_GATE, -0.12, 1.02)),
        (19.7, P(X_GATE + 0.16, -0.95, 1.1), P(X_GATE + 0.05, -0.1, 1.02), 42, 2.8, P(X_GATE, -0.12, 1.02)),
    ]),
    (19.7, 20.7, [
        (19.7, MON_EYE, MON_C, 50, 4.0, MON_C),
        (20.7, MON_EYE + MON_N * -0.05, MON_C, 50, 4.0, MON_C),
    ]),
    (20.7, 23.0, [
        (20.7, P(-0.35, -2.3, 1.5), P(X_A, 0.35, 1.35), 40, 2.4, P(X_A, 0.5, 1.5)),
        (23.0, P(-0.6, -2.15, 1.45), P(X_A, 0.25, 1.3), 40, 2.4, P(X_A, 0.5, 1.4)),
    ]),
    # 4. the AI agent darts in and rebuilds the -O3 block
    (23.0, 24.5, [
        (23.0, P(-0.3, -2.6, 1.35), P(-1.3, 0.0, 1.4), 28, 2.8, P(-1.2, -0.5, 1.5)),
        (24.5, P(-0.45, -2.5, 1.35), P(X_A + 0.3, 0.0, 1.3), 30, 2.8, P(X_A, -0.3, 1.4)),
    ]),
    (24.5, 28.4, [
        (24.5, P(X_B + 0.75, -2.3, 1.6), P((X_A + X_B) / 2, 0.0, 1.22), 34, 2.8, P((X_A + X_B) / 2, -0.2, 1.15)),
        (28.4, P(X_B + 0.55, -2.0, 1.52), P((X_A + X_B) / 2, 0.0, 1.2), 36, 2.8, P((X_A + X_B) / 2, -0.2, 1.15)),
    ]),
    (28.4, 30.0, [   # the Compiler's look
        (28.4, P(X_A + 0.25, -0.95, 1.72), COMP_POS + P(0, 0, 1.66), 60, 2.0, COMP_POS + P(0, -0.17, 1.66)),
        (30.0, P(X_A + 0.2, -0.88, 1.72), COMP_POS + P(0, 0, 1.66), 60, 2.0, COMP_POS + P(0, -0.17, 1.66)),
    ]),
    # 5. both blocks on the bench: equivalent
    (30.0, 32.0, [
        (30.0, P(X_B + 0.4, -2.4, 1.3), P(X_B, 0.0, 1.08), 34, 2.8, P(X_B, -0.1, 1.05)),
        (32.0, P(X_GATE - 0.2, -2.7, 1.3), P(X_GATE, 0.0, 1.12), 34, 2.8, P(X_GATE, -0.1, 1.1)),
    ]),
    (32.0, 35.8, [
        (32.0, P(X_GATE, -1.75, 1.25), P(X_GATE, -0.1, 1.12), 34, 3.2, P(X_GATE, -0.12, 1.08)),
        (35.8, P(X_GATE + 0.02, -1.6, 1.22), P(X_GATE, -0.1, 1.1), 34, 3.2, P(X_GATE, -0.12, 1.08)),
    ]),
    (35.8, 38.0, [
        (35.8, P(X_GATE - 1.0, -2.0, 1.55), P(X_GATE - 0.3, 0.4, 1.35), 36, 2.8, P(X_GATE - 0.3, 0.3, 1.4)),
        (38.0, P(X_GATE - 0.8, -1.9, 1.55), P(X_GATE - 0.2, 0.4, 1.35), 36, 2.8, P(X_GATE - 0.3, 0.3, 1.4)),
    ]),
    # 6. the theorem on the base
    (38.0, 44.0, [
        (38.0, P(X_GATE - 0.55, PLATE_Y - 1.0, PLATE_Z + 0.22), P(X_GATE - 0.2, PLATE_Y, PLATE_Z + 0.01), 45, 5.6,
         P(X_GATE - 0.2, PLATE_Y, PLATE_Z)),
        (44.0, P(X_GATE + 0.35, PLATE_Y - 0.82, PLATE_Z + 0.12), P(X_GATE + 0.15, PLATE_Y, PLATE_Z), 45, 5.6,
         P(X_GATE + 0.15, PLATE_Y, PLATE_Z)),
    ]),
    # 7-8. together: the whole line, pulling back to the end card
    (44.0, 55.0, [
        (44.0, P(-0.2, -4.0, 1.85), P(-0.6, 0.3, 1.1), 28, 4.0, P(-0.4, 0.0, 1.1)),
        (50.0, P(0.5, -6.0, 2.6), P(0.1, 0.3, 1.05), 26, 5.0, P(0.0, 0.0, 1.1)),
        (55.0, P(0.8, -7.0, 3.0), P(0.1, 0.3, 1.05), 26, 5.0, P(0.0, 0.0, 1.1)),
    ]),
]


def cam_segment(t):
    for a, b, keys in CAM:
        if a <= t < b:
            return a, b, keys
    return CAM[-1]


def camera_at(t):
    a, b, keys = cam_segment(t)
    pos, look, lens, fstop, focus = kit.spline(keys, t)
    # a little handheld drift
    pos = pos + Vector((0.004 * math.sin(t * 0.9), 0.003 * math.sin(t * 1.3 + 1), 0.004 * math.sin(t * 0.7 + 2)))
    cam.location = pos
    cam.rotation_euler = kit.look_rot(pos, look)
    cam_data.lens = lens
    cam_data.dof.aperture_fstop = fstop
    cam_data.dof.focus_distance = max(0.1, (focus - pos).length)


# ---------------------------------------------------------------- motion

def block_state(blk, t, win, x0):
    """Pose a stream block from its build window: grow, reveal, push, ride, drop."""
    a, b, p, who, key = win
    if t < a:
        blk.set(None, hidden=True)
        return None
    grow = 0.12 + 0.88 * ramp(t, a, a + (b - a) * 0.55)
    reveal = ramp(t, a + (b - a) * 0.4, b)
    x = story.belt_x(t, p, x0)
    z = Z_TOP
    if x > X_BELT1 + 0.05:
        # off the end into the crate
        dt = (x - X_BELT1 - 0.05) / V_BELT
        x = X_BELT1 + 0.05 + V_BELT * dt
        z = Z_TOP - 4.9 * dt * dt
        if z < 0.05:
            blk.set(None, hidden=True)
            return None
    rim = robots.AMBER if who == "compiler" else CYAN
    glow = 0.9 * pulse(t, a, b, 0.2) + 0.12
    blk.set(P(x, Y_SPOT, z), reveal=reveal, grow=grow, rim=rim, rim_glow=glow)
    return x


def gate_color(t):
    """The bench's state: (colour, strength)."""
    up = ramp(t, BEAT["checker_up"] + 0.6, BEAT["checker_up"] + 1.4)
    if t < BEAT["checker_up"]:
        return WHITE, 0.0
    if BEAT["reject"] <= t < 22.6:
        k = 0.75 + 0.25 * math.sin((t - BEAT["reject"]) * 9.0)
        return RED, 1.4 * k
    if BEAT["accept"] <= t < 38.6:
        return GREEN, 1.3
    if t >= 44.0:
        # a green flash as each block clears the bench
        flash = 0.0
        for x in story.gate_passes(story.BUILDS["s7"]):
            flash = max(flash, pulse(t, x, x + 0.25, 0.15))
        col = tuple(lerp(w, g, flash) for w, g in zip(WHITE, GREEN))
        return col, 0.55 + 0.8 * flash
    return WHITE, 0.55 * up


def update_streams(t):
    sname = story.visible_stream(t)
    for (s, i), blk in BLOCKS.items():
        if s != sname:
            blk.set(None, hidden=True)
            continue
        win = story.BUILDS[s][i]
        x0 = X_A if win[3] == "compiler" else X_B
        x = block_state(blk, t, win, x0)
        if x is not None and s == "s7" and abs(x - X_GATE) < 0.45:
            # quick scan as it passes; edge turns green once clear
            k = (x - (X_GATE - 0.45)) / 0.9
            blk.bar(0, k * (len(blk.lines) - 1), WHITE, 0.6)
        if x is not None and s == "s7" and x > X_GATE + 0.2:
            for r in blk.rims:
                r.color = (*GREEN, 0.5)


def update_bug(t):
    """Shot 2: the Compiler builds the -O3 block from the sheet. (The story's
    push to the bench and the rejection are not in the film.)"""
    b = BEAT
    if b["bug_build"] <= t < shot("gate_reject")[0]:
        block_state(B_BUG, t, (b["bug_build"], b["bug_built"], b["bug_push"], "compiler", "o3"), X_A)
    else:
        B_BUG.set(None, hidden=True)
    for o in CAP_PARTS:
        o.hide_render = True
    L_CAP.data.energy = 0.0
    B_REBUILD.set(None, hidden=True)


def set_fan(i, blk, line, color, alpha):
    f = FANS[i]
    f.hide_render = alpha <= 0.01
    if f.hide_render:
        return
    c = blk.face_point(line)
    lw = blk.w * blk.root.scale.x * 0.48
    v = [EMITTER - EMITTER, c - EMITTER + Vector((-lw, -0.002, 0)), c - EMITTER + Vector((lw, -0.002, 0))]
    me = f.data
    for k in range(3):
        me.vertices[k].co = v[k]
    me.update()
    f.location = EMITTER
    f.color = (*color, alpha)


def scan_sweep(t):
    """The agent's scan over the -O3 block: top to bottom and back, smoothly
    (a sawtooth snapped its head from the last line to the first)."""
    return 0.5 - 0.5 * math.cos(2 * math.pi * (t - BEAT["ai_scan"]) / 1.4)


def update_pair(t):
    b = BEAT
    if not (shot("optimize")[0] <= t < shot("lean")[0] + 1.0):
        B_O3.set(None, hidden=True)
        B_AI.set(None, hidden=True)
        eq.hide_render = True
        L_EQ.data.energy = 0.0
        return
    # positions
    if t < b["pair_in"]:
        xo, xa = X_A, X_B
    else:
        k = ramp(t, b["pair_in"], b["pair_scan"] - 0.1)
        xo, xa = lerp(X_A, O3_X, k), lerp(X_B, AI_X, k)
    merge = ramp(t, b["equiv"], b["accept"])
    xo = lerp(xo, xa, merge)
    xa += V_BELT * max(0.0, t - 36.2)
    o3_scale = 1 - merge
    B_O3.set(P(xo, Y_SPOT, Z_TOP), rim=robots.AMBER, rim_glow=0.12, hidden=o3_scale <= 0.02, scale=max(0.02, o3_scale))
    # the AI block materialises under the agent's beam
    grow = 0.05 + 0.95 * ramp(t, b["ai_build"], b["ai_build"] + 1.0)
    reveal = ramp(t, b["ai_build"] + 0.6, b["ai_done"])
    vis = t >= b["ai_build"]
    acc = ramp(t, b["accept"], b["accept"] + 0.3)
    rim = tuple(lerp(c, g, acc) for c, g in zip(CYAN, GREEN))
    B_AI.set(P(xa, Y_SPOT, Z_TOP), reveal=reveal, grow=grow, rim=rim,
             rim_glow=0.2 + 0.7 * pulse(t, b["ai_build"], b["ai_done"], 0.2) + 0.7 * acc, hidden=not vis)
    # the agent scans the -O3 block
    if b["ai_scan"] <= t < b["ai_build"]:
        u = scan_sweep(t)
        B_O3.bar(0, u * (len(B_O3.lines) - 1), CYAN, 0.6)
    # the bench scans both, line by line
    if b["pair_scan"] <= t < b["equiv"]:
        u = min(1.0, (t - b["pair_scan"]) / (b["equiv"] - b["pair_scan"] - 0.2))
        B_O3.bar(0, u * (len(B_O3.lines) - 1), WHITE, 0.55)
        B_AI.bar(0, u * (len(B_AI.lines) - 1), WHITE, 0.55)
        set_fan(0, B_O3, u * (len(B_O3.lines) - 1), WHITE, 0.07)
        set_fan(1, B_AI, u * (len(B_AI.lines) - 1), WHITE, 0.07)
    elif b["equiv"] <= t:
        for f in FANS:
            f.hide_render = True
    # ≡ between them
    ke = pulse(t, b["equiv"] - 0.9, b["equiv"] + 0.25, 0.25)
    eq.hide_render = ke <= 0.01
    eqx = EQ_X
    eq.location = P(eqx, Y_SPOT - D_BLOCK / 2 + 0.02, Z_TOP + 0.15)
    s = 0.7 + 0.2 * ke + 0.2 * pulse(t, b["equiv"], b["accept"], 0.15)
    eq.scale = (s, s, s)
    col = tuple(lerp(w, g, ramp(t, b["equiv"], b["equiv"] + 0.3)) for w, g in zip(WHITE, GREEN))
    eq.color = (*col, ke)
    L_EQ.location = eq.location + P(0, -0.12, 0.05)
    L_EQ.data.color = col
    L_EQ.data.energy = 6.0 * ke


def update_sheets(t):
    n = STAND_N
    q = n.to_track_quat("-Y", "Z")
    rest_rot = q.to_euler()
    up = (q.to_matrix() @ Vector((0, 0, 1))).normalized()
    for i, (a, b, key, s) in enumerate(SHEETS):
        if t < a - 0.6 or t > b + 0.9:
            s.hide_render = True
            continue
        s.hide_render = False
        rest = STAND + n * 0.004
        if t < a:
            # flutter down from the chute
            k = (t - (a - 0.6)) / 0.6
            e = 1 - (1 - k) ** 2
            pos = CHUTE_MOUTH.lerp(rest, e) + Vector((0.03 * math.sin(k * 9), 0.02 * math.cos(k * 7), 0))
            r = Euler((rest_rot.x * e + 0.4 * math.sin(k * 8) * (1 - e), rest_rot.y + 0.3 * (1 - e),
                           rest_rot.z + 0.6 * (1 - e)))
            s.location = pos
            s.rotation_euler = r
        elif t <= b:
            s.location = rest
            s.rotation_euler = rest_rot
        else:
            # slide off the stand and drop behind the bench
            k = (t - b) / 0.9
            s.location = rest - up * (0.3 * k) + Vector((-0.25 * k, 0.1 * k, -1.2 * k * k))
            s.rotation_euler = (rest_rot.x + 0.8 * k, rest_rot.y, rest_rot.z)


def update_sparks(t):
    """Sparks from the last strikes: ballistic, short-lived."""
    k = 0
    light = 0.0
    lpos = None
    events = []
    for st in STRIKES:
        if st - 0.02 <= t < st + 0.45:
            events.append((st, "strike"))
    dl = BEAT["dealloc"]
    if dl - 0.02 <= t < dl + 0.6 and shot_name(t) == "gate_reject":
        events.append((dl, "cap"))
    for sp in SPARKS:
        sp.hide_render = True
    for st, kind in events:
        rnd = random.Random(int(st * 1000))
        if kind == "strike":
            blk = striking_block(st)
            if blk is None:
                continue
            origin = blk.root.location + Vector((-0.05, 0.0, blk.H * blk.root.scale.z + 0.01))
            col, n, speed = (1.0, 0.55, 0.2), 9, 1.6
        else:
            origin = CAP_PARTS[0].location.copy()
            col, n, speed = GREEN, 16, 0.9
        age = t - st
        if age < 0:
            continue
        for j in range(n):
            if k >= N_SPARK:
                break
            life = rnd.uniform(0.18, 0.42)
            v = Vector((rnd.uniform(-1, 1), rnd.uniform(-1, 0.4), rnd.uniform(0.3, 1.2))).normalized() * speed * rnd.uniform(0.5, 1.2)
            if age > life:
                continue
            pos = origin + v * age + Vector((0, 0, -4.9 * age * age))
            sp = SPARKS[k]
            k += 1
            sp.hide_render = False
            sp.location = pos
            vel = v + Vector((0, 0, -9.8 * age))
            sp.rotation_euler = vel.to_track_quat("Z", "Y").to_euler()
            fade = (1 - age / life)
            sp.scale = (1, 1, 0.6 + 1.4 * min(1.0, vel.length / 1.5))
            sp.color = (*col, fade * fade)
        light = max(light, (1 - age / 0.25) if age < 0.25 else 0.0)
        lpos = origin
    L_SPARK.data.energy = 8.0 * light
    if lpos is not None:
        L_SPARK.location = lpos + Vector((0, -0.1, 0.05))


def shot_name(t):
    for n, a, b in STORY:
        if a <= t < b:
            return n
    return STORY[-1][0]


def striking_block(st):
    """The block under the hammer at strike time st."""
    for (s, i), blk in BLOCKS.items():
        a, b, p, who, key = story.BUILDS[s][i]
        if who == "compiler" and a <= st <= b and story.visible_stream(st) == s:
            return blk
    if BEAT["bug_build"] <= st <= BEAT["bug_built"]:
        return B_BUG
    if BEAT["rebuild"] <= st <= 23.4:
        return B_REBUILD
    return None


def current_build(t):
    """The Compiler's current window (a, b, push, block) or None."""
    best = None
    wins = []
    sname = story.visible_stream(t)
    if sname:
        for (s, i), blk in BLOCKS.items():
            if s == sname and story.BUILDS[s][i][3] == "compiler":
                wins.append((*story.BUILDS[s][i][:3], blk))
    wins.append((BEAT["bug_build"], BEAT["bug_built"], BEAT["bug_push"], B_BUG))
    wins.append((BEAT["rebuild"], 23.4, 99.0, B_REBUILD))
    for w in wins:
        if w[0] - 0.4 <= t <= w[2] + 0.8:
            if best is None or abs(t - w[0]) < abs(t - best[0]):
                best = w
    return best


def update_compiler(t):
    b = BEAT
    rest_r = P(X_A - 0.32, -0.02, Z_TOP + 0.05)
    rest_l = P(X_A + 0.34, -0.02, Z_TOP + 0.05)
    hr, hl = rest_r.copy(), rest_l.copy()
    look = P(X_A, Y_SPOT, Z_TOP + 0.1)
    tilt = 0.0
    w = current_build(t)
    if w is not None:
        a, e, p, blk = w
        top = Z_TOP + blk.H * blk.root.scale.z if not blk.root.hide_render else Z_TOP + 0.05
        bx = blk.root.location.x if not blk.root.hide_render else X_A
        k = pulse(t, a, e, 0.25)
        phase = ((t - a) / story.STRIKE) % 1.0
        lift = math.sin(math.pi * phase) ** 0.7 if a <= t <= e else 0.4
        strike_r = P(bx - 0.04, Y_SPOT + 0.25, top + 0.12 + 0.07 * lift)
        steady_l = P(bx + blk.w * blk.base / 2 + 0.06, Y_SPOT, Z_TOP + 0.10)
        hr = rest_r.lerp(strike_r, k)
        hl = rest_l.lerp(steady_l, k)
        tilt = 1.25 * lift * k
        # push it toward the belt with the right hand
        kp = pulse(t, p - 0.05, p + 0.55, 0.2)
        if kp > 0:
            hr = hr.lerp(P(bx - blk.w * blk.base / 2 - 0.08, Y_SPOT, Z_TOP + 0.12), kp)
        look = P(bx, Y_SPOT, top)
    # reading the sheet as it lands
    for a, e, key, s in SHEETS:
        kk = pulse(t, a - 0.3, a + 0.4, 0.2)
        if kk > 0:
            look = look.lerp(STAND, kk)
    yaw, lid, roll, needle = 0.0, 0.0, 0.0, 0.08 * math.sin(t * 1.7)
    # turn to the bench when the block is stopped
    kt = pulse(t, b["turn"], b["rebuild"] - 0.25, 0.4)
    if kt > 0:
        yaw = 0.75 * kt
        look = look.lerp(P(X_GATE, 0.0, 1.2), kt)
        needle += 0.4 * kt
    # watching the AI agent, suspicious
    if shot("optimize")[0] <= t < shot("gate_accept")[0]:
        look = agent_pos(t)
        lid = 0.48 * ramp(t, 25.3, 25.8)
        roll = 0.14 * ramp(t, 25.3, 26.0)
        needle += 0.25 * math.sin(t * 9) * ramp(t, 26.0, 26.5)
        hr, hl = rest_r, rest_l
        if t >= 28.4:
            lid = 0.48 + 0.12 * pulse(t, 29.0, 29.4, 0.15)
    if shot("gate_accept")[0] <= t < shot("together")[0]:
        look = P(X_GATE, 0.0, 1.1)
        hr, hl = rest_r, rest_l
    if t >= shot("together")[0]:
        # an occasional glance at the agent at work
        g = pulse(t, 46.6, 47.6, 0.3)
        look = look.lerp(agent_pos(t), g)
    # small idle breath
    breath = P(0, 0, 0.004 * math.sin(t * 1.4))
    COMP.pose(COMP_POS + breath, yaw, look, hr, hl, lid=lid, roll=roll, needle=needle, hammer_raise=tilt)


AGENT_KEYS_4 = [
    (BEAT["ai_in"] - 0.01, P(0.7, 0.5, 2.0)),
    (BEAT["ai_in"] + 0.35, P(-0.6, -0.5, 1.75)),
    (BEAT["ai_in"] + 0.75, P(-1.6, -0.7, 1.65)),
    (BEAT["ai_in"] + 1.1, P(X_A + 0.1, -0.5, 1.62)),
    (BEAT["ai_scan"], P(X_A, -0.45, 1.62)),
    (BEAT["ai_build"] - 0.1, P(X_A + 0.05, -0.45, 1.62)),
    (BEAT["ai_build"] + 0.4, P(X_B + 0.38, -0.5, 1.52)),
    (BEAT["ai_done"], P(X_B + 0.38, -0.5, 1.52)),
    (30.0, P(X_B + 0.3, -0.55, 1.58)),
]
AGENT_KEYS_5 = [
    (30.0, P(X_B + 0.3, -0.55, 1.58)),
    (BEAT["pair_in"] + 0.6, P(X_B + 0.6, -0.8, 1.5)),
    (BEAT["pair_scan"], P(AI_X + 0.25, -0.75, 1.55)),
    (38.5, P(AI_X + 0.45, -0.75, 1.5)),
]


def agent_pos(t):
    if t < shot("gate_accept")[0]:
        return kit.spline(AGENT_KEYS_4, t, ease=False)[0]
    if t < shot("together")[0]:
        return kit.spline(AGENT_KEYS_5, t, ease=False)[0]
    # shot 7: hovering over its build spot, with a bob
    return P(X_B + 0.2 + 0.05 * math.sin(t * 1.3), -0.5 + 0.03 * math.sin(t * 0.9), 1.48 + 0.03 * math.sin(t * 2.1))


def update_agent(t):
    b = BEAT
    hidden = t < b["ai_in"] - 0.02 or shot("lean")[0] <= t < shot("together")[0]
    if hidden:
        AGENT.pose(P(0, 0, -5), (0, -1, 0), hidden=True)
        for i in range(2):
            AGENT.beam(i, P(0, 0, 0), P(0, 0, -1), 0.1, 0.0)
        return
    pos = agent_pos(t) + P(0, 0, 0.012 * math.sin(t * 3.1))
    vel = (agent_pos(t + 0.04) - agent_pos(t - 0.04)) / 0.08
    target = None
    beam = 0.0
    if b["ai_scan"] <= t < b["ai_build"]:
        u = scan_sweep(t)
        target = B_O3.face_point(u * (len(B_O3.lines) - 1))
        beam = pulse(t, b["ai_scan"] + 0.1, b["ai_build"] - 0.15, 0.15)
    elif b["ai_build"] <= t < b["ai_done"]:
        target = B_AI.face_point()
        beam = pulse(t, b["ai_build"] + 0.15, b["ai_done"] - 0.1, 0.15)
    elif t >= shot("together")[0]:
        for (s, i), blk in BLOCKS.items():
            a, e, p, who, key = story.BUILDS[s][i]
            if s == "s7" and who == "ai" and a - 0.3 <= t <= p + 0.5:
                target = blk.face_point() if not blk.root.hide_render else P(X_B, Y_SPOT, Z_TOP + 0.1)
                beam = pulse(t, a + 0.1, e, 0.15)
    if target is None:
        if t < shot("gate_accept")[0]:
            target = B_O3.face_point() if t >= b["ai_scan"] - 0.4 else pos + vel
        else:
            target = P(X_GATE, Y_SPOT, Z_TOP + 0.15)
    facing = target - pos
    if vel.length > 1.5:
        facing = facing.lerp(vel, min(1.0, (vel.length - 1.5) / 2.0))
    bank = max(-0.7, min(0.7, -0.12 * vel.x))
    blink = pulse(t, 27.2, 27.3, 0.05) + pulse(t, 33.0, 33.1, 0.05) + pulse(t, 47.2, 47.3, 0.05)
    AGENT.pose(pos, facing, bank=bank, blink=min(1.0, blink), glow=1.0)
    apex = pos + facing.normalized() * 0.14
    AGENT.beam(0, apex, target, 0.05 if t < b["ai_build"] else 0.16, 0.10 * beam)
    AGENT.beam(1, apex, target, 0.008, 0.6 * beam)


def update_checker(t):
    b = BEAT
    col, glow = gate_color(t)
    if t < b["checker_up"]:
        CHECK.pose(CHECK_POS + P(0, 0, -2.2), (X_GATE, -1, 1), CHECK_POS, CHECK_POS, WHITE, 0.0, hidden=True)
        hatch.color = (*WHITE, 0.0)
        L_HATCH.data.energy = 0.0
        return
    rise = ramp(t, b["checker_up"], b["checker_up"] + 1.3)
    z = -1.95 * (1 - rise) ** 1.5
    look = P(X_GATE, Y_SPOT - 0.2, Z_TOP + 0.15)
    if shot("together")[0] <= t:
        # follow the nearest block on the belt
        best = None
        for (s, i), blk in BLOCKS.items():
            if s == "s7" and not blk.root.hide_render:
                x = blk.root.location.x
                if -0.3 < x < X_GATE + 1.0 and (best is None or abs(x - X_GATE) < abs(best - X_GATE)):
                    best = x
        if best is not None:
            look = P(best, Y_SPOT - 0.2, Z_TOP + 0.15)
    elif b["checker_up"] <= t < b["scan0"]:
        look = look.lerp(P(X_GATE - 1.0, Y_SPOT, Z_TOP + 0.1), ramp(t, b["checker_up"] + 1.2, b["scan0"] - 0.3))
    eye = ramp(t, b["checker_up"] + 0.9, b["checker_up"] + 1.4)
    hand_r = CHECK_POS + P(-0.30, -0.48, Z_TOP + 0.04 + z)
    hand_l = CHECK_POS + P(0.30, -0.48, Z_TOP + 0.04 + z)
    if rise >= 1:
        hand_r, hand_l = CHECK_POS + P(-0.30, -0.48, Z_TOP + 0.04), CHECK_POS + P(0.30, -0.48, Z_TOP + 0.04)
    CHECK.pose(CHECK_POS + P(0, 0, z), look, hand_r, hand_l, col, max(0.15, glow) * eye)
    hk = pulse(t, b["checker_up"] - 0.2, b["checker_up"] + 1.3, 0.3)
    hatch.color = (*WHITE, 0.8 * hk)
    L_HATCH.data.energy = 60.0 * hk


def update_gate(t):
    col, glow = gate_color(t)
    for s in STRIPS:
        s.color = (*col, glow)
    L_STATE.data.color = col
    L_STATE.data.energy = (45.0 if col != WHITE else 90.0) * glow
    L_STATE2.data.color = col
    L_STATE2.data.energy = (14.0 if col != WHITE else 6.0) * glow
    on = ramp(t, BEAT["checker_up"] + 0.2, BEAT["checker_up"] + 0.8)
    L_SCREEN.data.energy = 6.0 * on
    if not (BEAT["scan0"] <= t < 21.2 or BEAT["pair_scan"] <= t < BEAT["accept"]):
        for f in FANS:
            f.hide_render = True
    # the Lean shot: a raking light crosses the plate, the cuts warm up
    a, b_ = shot("lean")
    if a - 0.5 <= t < b_ + 0.5:
        u = ramp(t, a, b_)
        L_RAKE.location = P(X_GATE - 1.1 + 2.2 * u, PLATE_Y - 0.55, PLATE_Z + 0.32)
        L_RAKE.rotation_euler = kit.look_rot(L_RAKE.location, P(X_GATE - 0.3 + 0.6 * u, PLATE_Y, PLATE_Z))
        L_RAKE.data.energy = 40.0 * pulse(t, a, b_, 0.6)
        engr.color = (1, 1, 1, 0.35 * ramp(t, a + 0.8, a + 3.0))
    else:
        L_RAKE.data.energy = 0.0
        engr.color = (1, 1, 1, 0.0)


def update_world(t):
    BELT_MAP.inputs["Location"].default_value = (-V_BELT * t, 0, 0)
    for r in ROLLERS:
        r.rotation_euler = (math.pi / 2, V_BELT * t / 0.035, 0)
    L_GATE.data.energy = 180.0 * (0.25 + 0.75 * ramp(t, BEAT["checker_up"], BEAT["checker_up"] + 1.0))


SCREEN_DIR = os.path.join(TEX, "screen")


def set_screen(f):
    p = os.path.join(SCREEN_DIR, f"{int(f):04d}.png")
    if os.path.exists(p) and SCREEN_IMG.filepath != p:
        SCREEN_IMG.filepath = p
        SCREEN_IMG.reload()


def update(f, sub=False, ts=None):
    """Pose everything for film frame f (story time ts, if given). sub: a motion-blur sub-frame."""
    t = to_story((f - 1) / FPS) if ts is None else ts
    if not sub:
        sc.frame_set(int(f))
    camera_at(t)
    update_world(t)
    update_streams(t)
    update_bug(t)
    update_pair(t)
    update_sheets(t)
    update_sparks(t)
    update_compiler(t)
    update_agent(t)
    update_checker(t)
    update_gate(t)
    set_screen(int(round(f)))


# ---------------------------------------------------------------- name tags

ANCHOR_DIR = os.path.join(OUT, "anchors")


def tag_anchor(who):
    if who == "source":  # the top edge of the sheet on the stand
        up = (STAND_N.to_track_quat("-Y", "Z").to_matrix() @ Vector((0, 0, 1))).normalized()
        return STAND + up * (SHEET_H / 2 + 0.01)
    if who == "machine":  # the top of the block being built
        h = max(blk.H * blk.base for (sn, _), blk in BLOCKS.items() if sn == "s1")
        return P(X_A, Y_SPOT, Z_TOP + h + 0.02)
    if who == "compiler":
        return COMP.head.matrix_world @ Vector((0, 0, 0.47))
    if who == "checker":
        return CHECK.head.matrix_world @ Vector((0, 0, 0.26))
    return AGENT.root.matrix_world @ Vector((0, 0, 0.25))


def write_anchors(f):
    """Where each name tag's anchor lands on screen (pixels), for compose.py."""
    bpy.context.view_layer.update()
    ts = to_story((f - 1) / FPS)
    out = {"ts": ts, "tags": {}}
    for who, a, b, title, since in TAGS:
        if a - 0.3 <= ts <= b + 0.6:
            p = world_to_camera_view(sc, cam, tag_anchor(who))
            out["tags"][who] = [p.x * W, (1 - p.y) * H, p.z]
    os.makedirs(ANCHOR_DIR, exist_ok=True)
    with open(os.path.join(ANCHOR_DIR, f"{f:04d}.json"), "w") as fh:
        json.dump(out, fh)


# ---------------------------------------------------------------- render


def finish(blur=True, shutter=0.35):
    state = {"frame": None}

    def render(f, path):
        state["frame"] = f
        update(f)
        write_anchors(f)
        sc.render.filepath = path
        bpy.ops.render.render(write_still=True)

    if not blur:
        return render
    sc.render.use_motion_blur = True
    sc.render.motion_blur_shutter = shutter
    if hasattr(ee, "motion_blur_steps"):
        ee.motion_blur_steps = 1

    def handler(scene, depsgraph=None):
        f = scene.frame_current + scene.frame_subframe
        base = state["frame"] if state["frame"] is not None else scene.frame_current
        a, b, _ = cam_segment(to_story((base - 1) / FPS))
        t = to_story((f - 1) / FPS, near=(base - 1) / FPS)
        t = min(max(t, a), b - 1e-3)   # never sample across a cut
        update(base, sub=True, ts=t)

    bpy.app.handlers.frame_change_pre.append(handler)
    return render


render = finish(blur="--no-blur" not in argv)

frames_dir = os.path.join(OUT, "frames")
os.makedirs(frames_dir, exist_ok=True)
if arg("--save-blend"):
    update(int(arg("--frame", "1")))
    bpy.ops.wm.save_as_mainfile(filepath=os.path.abspath(arg("--save-blend")))
stills = arg("--stills")
if stills:
    sd = os.path.join(OUT, "stills")
    os.makedirs(sd, exist_ok=True)
    for s in stills.split(","):
        f = int(round(float(s) * FPS)) + 1
        render(f, os.path.join(sd, f"3d-{float(s):05.2f}.png"))
elif "--anchors" in argv:
    # only the name tags' anchors, without rendering (for compose.py)
    for f in range(1, NFRAMES + 1):
        update(f)
        write_anchors(f)
elif not arg("--save-blend"):
    a = int(arg("--from", "1"))
    b = int(arg("--to", str(NFRAMES)))
    step = int(arg("--step", "1"))
    for f in range(a, b + 1, step):
        path = os.path.join(frames_dir, f"{f:04d}.png")
        if os.path.exists(path) and "--force" not in argv:
            continue
        render(f, path)
        print(f"frame {f}/{NFRAMES}", flush=True)
