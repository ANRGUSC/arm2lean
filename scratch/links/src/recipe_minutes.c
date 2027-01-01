/* Family recipe chain: add up the minutes of all the steps, on top of the
   minutes `already` spent (modulo 2^32).  The "none" number is 100, in the
   middle of the range.  Step: [minutes lo, minutes hi, next]. */
unsigned recipe_minutes(const unsigned char *steps, unsigned n,
                        unsigned first, unsigned already)
{
    unsigned k = first;
    (void)n;
    while (k != 100u) {
        const unsigned char *s = steps + 3u * k;
        already += s[0] | ((unsigned)s[1] << 8);
        k = s[2];
    }
    return already;
}
