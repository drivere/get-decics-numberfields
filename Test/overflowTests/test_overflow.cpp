// test_overflow.cpp -- polynomials for which an int64 step of polDiscTest_cpu overflows.
//
// polDiscTest_cpu runs the derivative and the first two sub-resultant iterations of the discriminant in int64 before it
// switches to GMP.  Each case below is a monic decic, given leading coefficient first, together with the verdict of the
// definition: the polynomial passes iff its discriminant is not 0 and |disc| with the factors 2 and 5 removed is a perfect
// square.  The expected values were computed with PARI (see below) and are not derived from polDiscTest_cpu.
//
// What the cases are:
//
//   no overflow (the int64 steps fit; the verdict of any version is right)
//     small-pass, small-fail   a tiny polynomial that passes, one that does not
//     fits-deg7-62bit          2nd iteration for degR==7, largest value 2^62 (the stage Eric's commit bb30b52 skips)
//     fits-deg8-63bit          2nd iteration for degR==8, largest value just under 2^63 (the last value that fits)
//   overflow (the exact value does not fit in an int64; "just over" means the largest value has 64 bits)
//     ovf-deg7-stage2          2nd iteration for degR==7 overflows, derivative and 1st iteration fit (largest value 2^64)
//     ovf-deg8-stage2          2nd iteration for degR==8 overflows, derivative and 1st iteration fit (largest value 2^64)
//     ovf-stage1               the 1st iteration (R = d*A - S*B) overflows
//     ovf-wrap                 as above, and the wrapped numbers are those of a polynomial that passes (see below)
//
// The five cases that pass and are large are products of five quadratics x^2 + b*x + b^2/2 (b even, distinct, non-zero),
// with x -> k*x applied (b -> k*b).  disc(x^2 + b*x + b^2/2) = -b^2, so |disc| of the product is a square (a product of
// squares times the squared resultants of the factors): the polynomial passes for every set of primes.  A sum of the b's of
// 0 makes the coefficients of x^9 and x^8 zero, which is what gives degR == 7 (trace 0 and the second coefficient 0).
//   fits-deg7-62bit  b = ( 2, 6,-8, 12,-12) k=1       ovf-deg7-stage2  b = (2, 8,-10, 12,-12) k=1
//   fits-deg8-63bit  b = ( 2,-2, 6, 10, 12) k=4       ovf-deg8-stage2  b = (2,-2,  8, 10, 12) k=4
//   ovf-stage1       b = ( 8,10,-10, 12,-12) k=8
// ovf-wrap is g + 2^62 at the constant term, where g = x^10 + x^9 - 3x^8 - 2x^7 + x^6 - x^5 - x^3 + 3x^2 + 2x - 2 passes and
// the derivative of g has content 1 (so B9 = 10, even).  The stock code sees the constant term only through B9^2*a0, and
// 4 | B9^2 makes 2^62 vanish modulo 2^64: it computes the discriminant of g and passes a polynomial that does not pass.
//
// Check an expected value with PARI/GP:
//    f = Pol([...]);  D = abs(poldisc(f));  D /= 2^valuation(D,2);  D /= 5^valuation(D,5);  issquare(D)
//
// Exit status 0 if every case gets its expected verdict, 1 otherwise.  Each case is run alone and in one batch (all cases in
// the table, then in reverse order), and the answers must agree.

#include <cstdio>
#include <cstring>

extern "C" int polDiscTest_cpu(long long *polBuf, int numPolys, char *polGoodFlag, char *polyMask, int numP, int *pSet);

struct Case {
  const char *name;
  long long c[11];   // leading coefficient first
  int expect;        // 1: passes, 0: does not
};

static const Case cases[] = {
  { "small-pass",       {1, 1, -3, -2, 1, -1, 0, -1, 3, 2, -2},                                                                        1 },
  { "small-fail",       {1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1},                                                                             0 },
  { "fits-deg7-62bit",  {1, 0, 0, 48, 5860, 1248, 1152, 248832, 3504384, 6469632, 5971968},                                            1 },
  { "fits-deg8-63bit",  {1, 112, 6272, 202752, 4065280, 46563328, 271843328, 207618048, 4161798144, 47563407360, 271790899200LL},      1 },
  { "ovf-deg7-stage2",  {1, 0, 0, 80, 6948, 3360, 3200, 414720, 9144576, 17418240, 16588800},                                          1 },
  { "ovf-deg8-stage2",  {1, 120, 7200, 253440, 5608448, 72867840, 479232000, 259522560, 5742002176, 74490839040, 483183820800LL},      1 },
  { "ovf-stage1",       {1, 64, 2048, 0, 31473664, 2014314496, 64458063872LL, 0, 217432719360000LL, 13915694039040000LL, 445302209249280000LL}, 1 },
  { "ovf-wrap",         {1, 1, -3, -2, 1, -1, 0, -1, 3, 2, 4611686018427387902LL},                                                     0 },
};
static const int N = (int)(sizeof(cases) / sizeof(cases[0]));

int main()
{
  int pSet[2] = {2, 5};
  int bad = 0;

  // Each case alone.
  char alone[N];
  for (int i = 0; i < N; i++) {
    long long buf[11];
    memcpy(buf, cases[i].c, sizeof buf);
    char flag = 99;
    polDiscTest_cpu(buf, 1, &flag, NULL, 2, pSet);
    alone[i] = flag;
  }

  // All cases in one buffer, in table order and in reverse order.
  long long buf[11 * N], rbuf[11 * N];
  char flags[N], rflags[N];
  for (int i = 0; i < N; i++) {
    memcpy(buf + 11 * i, cases[i].c, 11 * sizeof(long long));
    memcpy(rbuf + 11 * i, cases[N - 1 - i].c, 11 * sizeof(long long));
  }
  memset(flags, 99, sizeof flags);  memset(rflags, 99, sizeof rflags);
  polDiscTest_cpu(buf, N, flags, NULL, 2, pSet);
  polDiscTest_cpu(rbuf, N, rflags, NULL, 2, pSet);

  printf("%-18s %-8s %-8s %-8s %-8s\n", "case", "expected", "alone", "batch", "reversed");
  for (int i = 0; i < N; i++) {
    int a = alone[i], b = flags[i], r = rflags[N - 1 - i];
    bool ok = (a == cases[i].expect && b == cases[i].expect && r == cases[i].expect);
    if (!ok) bad++;
    printf("%-18s %-8d %-8d %-8d %-8d  %s\n", cases[i].name, cases[i].expect, a, b, r, ok ? "ok" : "WRONG");
  }
  printf("%s: %d of %d cases wrong\n", bad ? "FAIL" : "PASS", bad, N);
  return bad ? 1 : 0;
}
