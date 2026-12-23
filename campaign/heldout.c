/* Independent scalar test cases. All arguments and results are uint32_t.
   Arithmetic wraps. No memory inputs, external calls or undefined shifts. */
typedef unsigned U;
_Static_assert(sizeof(U) == 4, "32-bit words required");
#define FN(name) U name(U x, U y, U z)

/* Pixels and packed fields */
FN(rgb565)       { return ((x & 248) << 8) | ((y & 252) << 3) | ((z & 255) >> 3); }
FN(opaque)       { return x | 0xff000000u; }
FN(realpha)      { return (x & 0xffffff) | (y << 24); }
FN(contrast)     { return (x & 255) >= 128 ? 255 : 0; }
FN(gray8)        { return (x & 255) * 0x10101u; }
FN(luma)         { return (2*(x & 255) + 5*(y & 255) + (z & 255)) >> 3; }
FN(rgb_delta)    { U a=x&255,b=y&255; return a >= b ? a-b : b-a; }
FN(alpha_blend)  { return ((x & 255) + (y & 255) + 1) / 2; }
FN(negative_rgb) { return x ^ 0xffffff; }
FN(xy_tile)      { return ((y & 1023) << 10) + (x & 1023); }

/* Unsigned counters and timers */
FN(sat_inc)      { return x == ~0u ? x : x+1; }
FN(sat_dec)      { return x ? x-1 : 0; }
FN(heartbeat)    { return ((x-y) >> 10) & 1; }
FN(prescaler)    { return (x >> 8) + !!(x & 255); }
FN(tick_gate)    { return x-y >= z ? x : y; }
FN(bcd_value)    { return ((x>>4)&15)*10 + (x&15); }
FN(divisor)      { return 1u << (x & 15); }
FN(pulse_len)    { return (y-x) & 65535; }
FN(tick_phase)   { return (x+y) % 128; }
FN(next_epoch)   { return (x | 1023) + 1; }

/* Control decisions */
FN(zone)         { return x < 20 ? 0 : x < 100 ? 1 : 2; }
FN(thermostat)   { return x > 90 ? 0 : x < 70 ? 1 : (y & 1); }
FN(trip)         { return x > y && x > z; }
FN(valid_range)  { return x >= y && x <= z; }
FN(polarity)     { return (x ^ y) >> 31; }
FN(half_gain)    { return (x >> 1) + y; }
FN(priority)     { return x ? x : y ? y : z; }
FN(distance)     { return x < y ? y-x : x-y; }
FN(deadband)     { return (x-100u <= 10) ? 105 : x; }
FN(panic_stop)   { return (x & y) ? 0 : z; }

/* Set operations */
FN(lowest)       { return x & -x; }
FN(drop_lowest)  { return x & (x-1); }
FN(is_single)    { return x && !(x & (x-1)); }
FN(write_mask)   { return (x & ~z) | (y & z); }
FN(common)       { return (x & y) | (x & z) | (y & z); }
FN(new_events)   { return y & ~x; }
FN(conflict)     { return (x & y & z) != 0; }
FN(mark)         { return x | (1u << (y & 31)); }
FN(test_bit)     { return (x >> (y & 31)) & 1; }
FN(gray_code)    { return x ^ (x >> 1); }

/* Coordinates and storage layout */
FN(linear)       { return 320*y + x; }
FN(align64)      { return (x + 63) & ~63u; }
FN(page_offset)  { return (x & 4095) + y; }
FN(checkerboard) { return ((x >> 3) ^ (y >> 3)) & 1; }
FN(mirror)       { return 639 - x; }
FN(padding)      { return -x & 15; }
FN(fits)         { return x < 640 && y < 480; }
FN(centroid)     { return (x & y) + ((x ^ y) >> 1); }
FN(translate)    { return x + (y << 16) + z; }
FN(scale_grid)   { return ((x & 1023) << 2) + (y & 3); }
