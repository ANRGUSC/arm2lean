/* Relay race: follow the legs in running order; number of the first leg run
   in fewer than `limit` seconds, or 255.  Leg: [bib, seconds, next]. */
unsigned relay_first_fast(const unsigned char *legs, unsigned n,
                          unsigned start, unsigned limit)
{
    unsigned k = start;
    (void)n;
    while (k != 255u) {
        const unsigned char *leg = legs + 3u * k;
        if (leg[1] < limit)
            return k;
        k = leg[2];
    }
    return 255u;
}
