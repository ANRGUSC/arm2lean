/* Control (recursive precondition not needed): badge number of singer `i`, from
   the voice field and the year.  The chain from `first` is never followed.
   Singer: [voice, row, next]. */
unsigned choir_badge(const unsigned char *singers, unsigned n,
                     unsigned first, unsigned i, unsigned year)
{
    (void)n;
    (void)first;
    return (year << 8) + singers[3u * i];
}
