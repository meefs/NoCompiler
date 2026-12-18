#include <stdint.h>
#include "arm_nnfunctions.h"

extern void arm_dot_prod_q15(const int16_t *, const int16_t *, uint32_t, int64_t *);
extern uint16_t sqrt32(uint32_t) __asm__("_ZN6tflite11tflm_signal6Sqrt32Ej");

__asm__(".section .isr_vector, \"a\", %progbits\n"
        ".word __stack_top\n"
        ".word Reset_Handler\n"
        ".previous\n");

static unsigned test_archives(void) {
    const cmsis_nn_context context = {0};
    const cmsis_nn_pool_params params = {
        .stride = {.w = 2, .h = 2}, .activation = {.min = -128, .max = 127},
    };
    const cmsis_nn_dims input_dims = {.n = 1, .h = 2, .w = 2, .c = 17};
    const cmsis_nn_dims filter_dims = {.h = 2, .w = 2};
    const cmsis_nn_dims output_dims = {.n = 1, .h = 1, .w = 1, .c = 17};
    int8_t input[68], output[17];
    int16_t left[33], right[33];

    for (unsigned trial = 0; trial < 64; ++trial) {
        for (unsigned i = 0; i < sizeof(input); ++i) {
            input[i] = (int8_t)((i * i + (trial + 11) * i + trial * 3) % 255 - 127);
        }
        if (arm_max_pool_s8(&context, &params, &input_dims, input, &filter_dims,
                           &output_dims, output) != ARM_CMSIS_NN_SUCCESS) {
            return 1;
        }
        for (unsigned channel = 0; channel < 17; ++channel) {
            int8_t largest = input[channel];
            for (unsigned pixel = 1; pixel < 4; ++pixel) {
                int8_t value = input[pixel * 17 + channel];
                if (value > largest) {
                    largest = value;
                }
            }
            if (output[channel] != largest) {
                return 2;
            }
        }

        int64_t expected = 0, observed = 0;
        for (unsigned i = 0; i < 33; ++i) {
            left[i] = (int16_t)(73 * i * i + trial * 17);
            right[i] = (int16_t)(113 * i - trial * 557);
            expected += (int32_t)left[i] * right[i];
        }
        arm_dot_prod_q15(left, right, 33, &observed);
        if (observed != expected) {
            return 3;
        }

        const uint32_t number = trial * UINT32_C(68174081);
        const uint32_t root = sqrt32(number);
        if ((root && root * (root - 1) >= number) ||
            (root < UINT16_MAX && root * (root + 1) < number)) {
            return 4;
        }
    }
    return 0;
}

__attribute__((noreturn)) void Reset_Handler(void) {
    const unsigned block[] = {0x20026, test_archives()};
    register unsigned operation __asm__("r0") = 0x20;
    register const unsigned *argument __asm__("r1") = block;
    __asm__ volatile("bkpt #0xab" : : "r"(operation), "r"(argument) : "memory");
    for (;;) {
        __asm__ volatile("wfi");
    }
}
