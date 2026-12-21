from itertools import combinations
from math import gcd

PARTITIONS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def packing_method(order, jumps, pair_gcd, primes):
    method = 3
    for i, j, k, l in PARTITIONS:
        first, second = pair_gcd[jumps[i]][jumps[j]], pair_gcd[jumps[k]][jumps[l]]
        if first > second:
            first, second, i, j = second, first, k, l
        if first == 1 and order // second >= 7:
            return 0
        if order // second >= 17:
            method = min(method, 1)
        elif (
            second in primes
            and second >= 2 * first + 1
            and order // second >= 9
            and (jumps[i] % second == 0) != (jumps[j] % second == 0)
        ):
            method = min(method, 2)
    return method


def counts(primes):
    order = primes[0] * primes[1] * primes[2]
    steps = range(1, (order + 1) // 2)
    pair_gcd = [[0] * len(range(steps.stop)) for _ in range(steps.stop)]
    for left, right in combinations(steps, 2):
        pair_gcd[left][right] = gcd(order, left, right)
    result = [0, 0, 0, 0]
    for jumps in combinations(steps, 4):
        if gcd(pair_gcd[jumps[0]][jumps[1]], pair_gcd[jumps[2]][jumps[3]]) != 1:
            continue
        result[packing_method(order, jumps, pair_gcd, primes)] += 1
    return order, result


if __name__ == "__main__":
    print("order earlier-criterion disconnected-packing two-vertices residual")
    for factors in ((3, 5, 7), (3, 5, 11), (3, 5, 13), (3, 7, 11)):
        order, result = counts(factors)
        print(order, *result)
