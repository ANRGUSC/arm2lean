/* Control (small): stepping stones across a pond, at most three; the number of
   the first stone at least `need` wide, or 255.  Stone: [width, next]. */
unsigned garden_first_wide(const unsigned char *stones, unsigned n,
                           unsigned start, unsigned need)
{
    unsigned k = start;
    (void)n;
    while (k != 255u) {
        if (stones[2u * k] >= need)
            return k;
        k = stones[2u * k + 1u];
    }
    return 255u;
}
