"""Enumerate unordered base-18 counterexamples with at most seven digits per prime."""

from math import isqrt


def primes_in_interval(lower, upper):
    """Sieve the inclusive interval. In this search the lower endpoint is at least 4."""
    keep = bytearray([1]) * (upper - lower + 1)
    for divisor in range(2, isqrt(upper) + 1):
        first = max(divisor**2, ((lower + divisor - 1) // divisor) * divisor)
        if first <= upper:
            keep[first - lower :: divisor] = bytes((upper - first) // divisor + 1)
    return [lower + i for i, flag in enumerate(keep) if flag]


def digits18(value):
    digits = []
    while value:
        value, digit = divmod(value, 18)
        digits.append(digit)
    return digits


def counterexamples(length):
    # The smallest allowed numeral is 44...4. An even-length product would
    # be divisible by 19, forcing one prime to be 19, written 11 in base 18.
    lower = 4 * (18**length - 1) // 17
    largest_product = 18 ** (2 * length - 1) - 1
    primes = [
        p for p in primes_in_interval(lower, largest_product // lower)
        if min(digits18(p)) >= 4
    ]
    hits = []
    pairs = 0
    leading_place = 18 ** (2 * length - 2)
    for i, p in enumerate(primes):
        for j in range(i, len(primes)):
            q = primes[j]
            product = p * q
            if product > largest_product:
                break
            pairs += 1
            if product % 18 == product // leading_place:
                digits = digits18(product)
                if digits == digits[::-1]:
                    hits.append((product, p, q))
    return len(primes), pairs, sorted(hits)


if __name__ == "__main__":
    print("length  primes  eligible_pairs  palindromic_products")
    for length in range(1, 8):
        prime_count, pairs, hits = counterexamples(length)
        print(length, prime_count, pairs, hits)
