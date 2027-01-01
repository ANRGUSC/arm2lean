/* Treasure hunt: a signpost says 0 "further on", 1 "dig here", or anything else
   "you have passed it"; the depth to dig at the dig-here post, or 256.  The
   post's own sign picks the link.
   Post: [sign, depth, back, onward].  Trail: [first post]. */
unsigned treasure_dig(const unsigned char *posts, unsigned n,
                      const unsigned char *trails, unsigned trail)
{
    unsigned k = trails[trail];
    (void)n;
    while (k != 0u) {
        const unsigned char *p = posts + 4u * k;
        if (p[0] == 1u)
            return p[1];
        k = p[0] == 0u ? p[3] : p[2];
    }
    return 256u;
}
