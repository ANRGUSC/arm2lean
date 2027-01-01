/* Ferry schedule: each pier has a chain of sailings in order of time; the boat
   of the first sailing at exactly `minute`, or 256.  The walk gives up at the
   first later sailing, which is right only because the chain is ordered.
   Sailing: [time lo, time hi, boat, next lo, next hi].  Pier: [first lo, first hi]. */
unsigned ferry_boat_at(const unsigned char *sailings, unsigned n,
                       const unsigned char *piers, unsigned pier,
                       unsigned minute)
{
    unsigned k = piers[2u * pier] | ((unsigned)piers[2u * pier + 1u] << 8);
    (void)n;
    while (k != 0u) {
        const unsigned char *s = sailings + 5u * k;
        unsigned t = s[0] | ((unsigned)s[1] << 8);
        if (t >= minute)
            return t == minute ? s[2] : 256u;
        k = s[3] | ((unsigned)s[4] << 8);
    }
    return 256u;
}
