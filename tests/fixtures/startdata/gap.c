/* See startdata.c for the build. one_more (gap.c): the one initialised byte is followed by three bytes that belong to no
   section, before `total` in the zero-filled section. The importer joins the two reached objects into one range, which
   then holds bytes that are not start data. */
unsigned char mark = 5;
unsigned total;
unsigned one_more(void) { unsigned r = mark + total; total = r; mark = 1; return r; }
