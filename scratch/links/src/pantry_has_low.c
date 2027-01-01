/* Control (no links): is any jar in the pantry filled below `level`?
   Jar: [spice, fill, shelf]. */
unsigned pantry_has_low(const unsigned char *jars, unsigned n, unsigned level)
{
    unsigned i;
    for (i = 0; i < n; i++)
        if (jars[3u * i + 1u] < level)
            return 1u;
    return 0u;
}
