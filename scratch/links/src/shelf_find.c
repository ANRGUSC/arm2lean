/* Library shelf: a book card points to a card for the books to its left and one
   for those to its right; the card with call number `call`, or 255.
   Card: [call lo, call hi, left, right]. */
unsigned shelf_find(const unsigned char *cards, unsigned n,
                    unsigned root, unsigned call)
{
    unsigned k = root;
    (void)n;
    while (k != 255u) {
        const unsigned char *c = cards + 4u * k;
        unsigned v = c[0] | ((unsigned)c[1] << 8);
        if (v == call)
            return k;
        k = call < v ? c[2] : c[3];
    }
    return 255u;
}
