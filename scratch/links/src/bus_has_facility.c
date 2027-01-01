/* Bus line: copy the stops into a static table whose links are pointers, then
   ride the line; 1 if some stop has a facility in `mask`, else 0.
   Stop: [zone, facilities, minutes, next].  Line: [first stop]. */
struct stop {
    const struct stop *next;
    unsigned char zone;
    unsigned char facilities;
    unsigned char minutes;
};

static struct stop table[240];

unsigned bus_has_facility(const unsigned char *stops, unsigned n,
                          const unsigned char *lines, unsigned line,
                          unsigned mask)
{
    unsigned i, first;
    const struct stop *s;

    for (i = 0; i < n; i++) {
        unsigned next = stops[4u * i + 3u];
        table[i].zone = stops[4u * i];
        table[i].facilities = stops[4u * i + 1u];
        table[i].minutes = stops[4u * i + 2u];
        table[i].next = next < n ? &table[next] : 0;
    }
    first = lines[line];
    for (s = first < n ? &table[first] : 0; s != 0; s = s->next)
        if (s->facilities & mask)
            return 1u;
    return 0u;
}
