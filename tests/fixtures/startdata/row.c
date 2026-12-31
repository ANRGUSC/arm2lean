/* See startdata.c for the build. add_pace (row.c): for the test of the row driver, bench/prove.py, whose sample files hold
   one record per call and so need a function with a parameter. `pace` is initialised and `idle` shares its section although
   no code names it, as in startdata.c. */
unsigned pace = 5;
unsigned idle[2] = {7, 7};
unsigned add_pace(unsigned x) { unsigned r = x + pace; pace = 1; return r; }
