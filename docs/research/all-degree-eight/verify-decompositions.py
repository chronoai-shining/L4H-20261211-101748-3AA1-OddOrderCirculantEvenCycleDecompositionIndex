from itertools import combinations
from math import gcd, lcm

PARTITIONS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def method(order, jumps, jump_orders):
    result = 2
    for i, j, k, ell in PARTITIONS:
        first = lcm(jump_orders[jumps[i]], jump_orders[jumps[j]])
        second = lcm(jump_orders[jumps[k]], jump_orders[jumps[ell]])
        if first < second:
            first, second, i, j = second, first, k, ell
        if second >= 17:
            return 0
        first_gcd, second_gcd = order // first, order // second
        left, right = jumps[i], jumps[j]
        if gcd(right, second_gcd) == second_gcd:
            left, right = right, left
        if (
            second >= 7
            and second_gcd >= 2 * first_gcd + 1
            and left % second_gcd == 0
            and gcd(right, second_gcd) == 1
        ):
            result = 1
    return result


if __name__ == "__main__":
    print("order both-component-orders-at-least-17 refined-packing residual")
    for order in (77, 105, 117, 135, 165):
        steps = range(1, (order + 1) // 2)
        jump_orders = {step: order // gcd(step, order) for step in steps}
        counts = [0, 0, 0]
        for jumps in combinations(steps, 4):
            if gcd(order, *jumps) != 1:
                continue
            counts[method(order, jumps, jump_orders)] += 1
        assert counts[2] == 0
        print(order, *counts)
