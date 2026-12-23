//@ arm2lean sum: result == sum(x0, w1)
unsigned sum(const unsigned *a, unsigned n) {
  unsigned total = 0;
  for (unsigned i=0; i<n; ++i) total += a[i];
  return total;
}
