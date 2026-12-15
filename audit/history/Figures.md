# Diagrams in the two revisions

> This report covers the 14 December edition, Chapters 1–104. See [the integration notes](../Integration.md) for the present edition.

The first upload supplies 47 inline diagrams in papers reached by its build script. The second supplies 37. Their union has 48, all present in the chapters. Both builds use the same 54 separate figure files. The earlier combined draft and the current manuscript retain those 102 diagrams. The new parity picture, four part drawings and two part tables are additional.

I followed the build roots and nested inputs, compared each TikZ environment after normalizing whitespace, and inspected the differences in files bearing the same name. The inventory counts environments, so one entry may contain several panels. I typeset the 59 inherited figure files and 54 inline chapter and opener pictures on two proof sheets during revision. Two of the six opening drawings were subsequently set as tables. Both compiled without overfull boxes or undefined commands. I inspected the rendered sheets and enlarged the revised diagrams. The PDF streams use grey for the strokes and fills. The opening parity cube and the piecewise linear price curves were checked separately in the new layout.

## Differences between uploads

- The second budget picture keeps every point from the first. Where the first used open circles it prints the remaining deficit.
- The Smith block picture uses i and j in place of a and b and preserves all nine entries and five multiplicities.
- The tour picture replaces the particular chain of 13 vertices by the chain of length k. Every internal arc has weight one.
- The Toeplitz witness displays the same product. Both zero coordinates now correspond to lighter columns.
- In the inline moments example, the second rendering boxes the row indexed by 13 and retains the distinction between columns 24 and 23.
- The six-edge swap from the earlier reading guide now appears explicitly in the section on the minimum rank of an undetectable change. Its four line generators and four plane normals preserve the information in the original table. The examples of the bit cycle and the two four-cycles are also in the text.

## Separate figure files

The original callers coincide in the two uploads. The last column records changes against the earlier combined draft. Five files outside the original builds remain available in monochrome.

| Picture | Original caller | Current chapter source | Treatment |
|---|---|---|---|
| budgets19 | triples19 | triples19 | Separated the numerical entries from the boundary of the feasible region. |
| chain | app-a | app-a | The degree of the composite sits inside the curved arrow, away from the map on distributions. |
| chains20 | orders20 | orders20 | Solid arrows follow the chain from the first generator. Dashes distinguish the two arrows feeding into the shorter chain. |
| characteristic | app-r | app-n | Retained. |
| clause17 | sections17 | sections17 | Increased the contrast of the chosen rows and the pointer to the first true literal. |
| collision | app-a | app-a | Retained. |
| colours13 | lawspaper | series-37 | Retained. |
| conic | app-c | app-c | Retained. |
| conics | app-d | app-c | Each of the two middle points now has its own projective coordinates, including the sign of the last coordinate. |
| contracts18 | context18 | context18 | Retained. |
| correction | app-b | app-a | Restriction arrows from the two lifts meet at the common truncation. Guides align the loss of N digits with its endpoints. |
| cycle20 | coordinate20 | coordinate20 | Retained. |
| deployment | app-j | app-i | Retained. |
| derivation19 | guide18 | guide18 | A gap at the crossing distinguishes it from the joint premise marked by the black dot. |
| digits | app-b | app-a | Retained. |
| digits18 | depth18 | depth18 | Retained. |
| dimensions | app-f | app-e | Outlined the bars and distinguished the three blocks of degrees by grey value as well as by braces. |
| directions | app-j | app-i | Retained. |
| directions17 | reading17 | Source only | Converted to greyscale. |
| drops10 | rank9 | series-19 | Retained. |
| evaluation | app-g | app-g | Retained. |
| fibres | app-j | app-i | A gap at the crossing prevents confusion with the actual collision in the special fibre. |
| fields | app-j | app-i | Retained. |
| frameops10 | frame15 | series-15 | Shortened both arrows to leave the projected points visible. |
| grid | app-s | app-n | Stopped the two diagonal lines at their marked origins to keep the labels clear. |
| hermitian | app-d | app-c | The reverse incidence arrow records the ten lines in each maximal plane. The edge count is 280 × 4 = 112 × 10. |
| ideal | app-t | app-t | Retained. |
| idealperiod | app-t | app-t | Retained. |
| joint | app-d | app-c | Retained. |
| jump17 | reading17 | Source only | Converted to greyscale. |
| lines | app-i | app-i | Retained. |
| loop17 | sections17 | sections17 | Retained. |
| median18 | geometry18 | geometry18 | Retained. |
| nerve17 | reading17 | Source only | Converted to greyscale. |
| orders | app-q | app-n | Retained. |
| pairs | app-k | app-i | Retained. |
| pairs21 | pairs21 | orders20 | Retained. |
| palettes17 | sections17 | sections17 | Retained. |
| paths19 | growth18 | growth18 | Retained. |
| posets | app-r | app-n | Retained. |
| probpath13 | random13 | series-39 | Retained. |
| rankbound | app-p | app-n | Separate braces identify the image vectors and unpaired kernel vectors. The arrows enter the kernel without cutting a frame. |
| rectangle10 | graphsigns | series-11 | Retained. |
| replicas23 | blockarc23 | arc22 | Retained. |
| scalar | app-o | app-n | Retained. |
| shear | app-a | app-a | Retained. |
| slices23 | diagonals23 | diversity23 | Retained. |
| smithblocks | principal | series-1 | Retained. |
| square18 | Unused | Source only | Converted to greyscale. |
| steiner | app-p | app-n | Retained. |
| storage19 | state18 | state18 | Retained. |
| tails | app-c | app-c | Retained. |
| thirdline13 | graphsigns | series-11 | Retained. |
| three18 | Unused | Source only | Converted to greyscale. |
| tour23 | tourmatrix23 | tour23 | Retained. |
| tower | app-l | app-i | Retained. |
| wheel20 | descent20 | factors16 | Retained. |
| wire10 | local10 | series-25 | Retained. |
| witness23 | oneway23 | oneway23 | Darkened the unused columns for print. The shaded column still introduces each new diagonal. |

## Inline diagrams

Each number is the position of the drawing within its source file. A dash marks a source absent from that upload’s build.

| Upload 1 | Upload 2 | Current chapter |
|---|---|---|
| app-e #1 | app-e #1 | app-e #1 |
| arboreal23 #1 | — | arboreal23 #1 |
| arc22 #1 | arc22 #1 | arc22 #1 |
| connectivity23 #1 | — | connectivity23 #1 |
| connectivity23 #2 | — | connectivity23 #2 |
| cutcounts #1 | — | cutcounts #1 |
| cutcounts #2 | — | cutcounts #2 |
| equations22 #1 | equations22 #1 | equations22 #1 |
| factors16 #1 | factors16 #1 | factors16 #1 |
| feedback23 #1 | — | feedback23 #1 |
| flags16 #1 | flags16 #1 | flags16 #1 |
| full16 #1 | full16 #1 | full16 #1 |
| gap22 #1 | gap22 #1 | gap22 #1 |
| graphs21 #1 | graphs21 #1 | graphs21 #1 |
| guide18 #1 | guide18 #1 | guide18 #1 |
| interleavings21 #1 | interleavings21 #1 | interleavings21 #1 |
| interleavings21 #2 | interleavings21 #2 | interleavings21 #2 |
| moments16 #1 | moments16 #1 | moments16 #1 |
| monodromy21 #1 | monodromy21 #1 | monodromy21 #1 |
| normtrees23 #1 | — | norm23 #1 |
| orders16 #1 | orders16 #1 | orders16 #1 |
| orders16 #2 | orders16 #2 | orders16 #2 |
| packing16 #1 | packing16 #1 | packing16 #1 |
| packing16 #2 | packing16 #2 | packing16 #2 |
| packing16 #3 | packing16 #3 | packing16 #3 |
| parallel22 #1 | parallel22 #1 | parallel22 #1 |
| places16 #1 | places16 #1 | places16 #1 |
| planes23 #1 | planes23 #1 | planes23 #1 |
| prism23 #1 | — | prism23 #1 |
| regular23 #1 | regular23 #1 | regular23 #1 |
| repair16 #1 | repair16 #1 | repair16 #1 |
| repair16 #2 | repair16 #2 | repair16 #2 |
| repetitions14 #1 | repetitions14 #1 | repetitions14 #1 |
| reuse23 #1 | reuse23 #1 | reuse23 #1 |
| rotations23 #1 | — | rotations23 #1 |
| positions #1 | positions #1 | series-11 #1 |
| — | ten11 #1 | series-27 #1 |
| rows12 #1 | rows12 #1 | series-29 #1 |
| slopes16 #1 | slopes16 #1 | slopes16 #1 |
| spread16 #1 | spread16 #1 | spread16 #1 |
| spread16 #2 | spread16 #2 | spread16 #2 |
| tensor18 #1 | tensor18 #1 | tensor18 #1 |
| tensors23 #1 | — | tensors23 #1 |
| tr23 #1 | tr23 #1 | tr23 #1 |
| typical21 #1 | typical21 #1 | typical21 #1 |
| walk22 #1 | walk22 #1 | walk22 #1 |
| weightedcounts #1 | — | weightedcounts #1 |
| words16 #1 | words16 #1 | words16 #1 |

## Drawings outside the build scripts

Both uploads contain six further inline pictures in older guides. One duplicates the four-node drawing in guide18. The rest are represented by their mathematical content.

| Guide or review file | Drawing | Location of the mathematics |
|---|---|---|
| guide14 | Shared source | guide18, same drawing |
| questions, first | Parity around a bit cycle | full16, opening example |
| questions, second | Two four-cycles, six possible first steps | bases16, first steps in the absolute order |
| reading15, first | Projection before and after merging | series-11, inclusion of the projected filtration and length of the quotient |
| reading15, second | Four labels and six dimensions | swaps16, the four-label case of matching rank tables under deletion |
| reading16 | The effect of one swap | swaps16, explicit planes, normals and line generators |
| reading17 | The two address coordinates, the costs of repair and inversion, and the factor bound | The three original diagram files remain in the source. The main arguments appear in the sections on stable choices, common optimal bases and factor analysis. |
| Upload 2, review/24/Proof-map | Three independent kernels versus three coplanar kernels | diversity23, example of identical projection ranks with different distances |

The two remaining unused files, square18 and three18, have no callers in either source tree. The first is a naturality square and the second lists the four readings of a binary parity check. The new introductory parity picture includes that table. No diagram from either paper build is missing.
