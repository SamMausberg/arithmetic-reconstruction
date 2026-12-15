# Comparison with the two submissions

> This report covers the 14 December edition, Chapters 1–104. See [the integration notes](../Integration.md) for the present edition.

The comparison found no outstanding omission of a theorem, distinct proof or important example. There were omissions in the previous combined text. The subject reviews below identify the restorations. The numerical checks establish coverage of the sources and the accuracy of addresses. Equivalence after rewriting, especially of unnumbered arguments, still calls for mathematical judgment.

## What was compared

| Material | First ZIP | Second ZIP |
|---|---:|---:|
| Pages in the full manuscript | 1,002 | 923 |
| Top-level PDFs including standalone printings | 96 | 83 |
| Other files, preserved byte for byte | 1,994 | 2,007 |
| Explicit LaTeX labels including figure inputs | 2,215 | 2,097 |
| Statement, example, definition and proof environments | 1,912 | 1,788 |
| Entries in the original bibliographies | 1,026 | 970 |
| Lean modules | 161 | 156 |

The two full PDFs both carry the filename *Arithmetic-reconstruction.pdf*. Of 83 common top-level filenames, 81 yield different extracted text and two are identical files. A text difference may arise from running heads or changed numbering. [Original-PDFs.csv](Original-PDFs.csv) gives page counts and SHA-256 hashes of files and extracted text, with whitespace removed from the text using PyMuPDF 1.26.6. There are 13 additional files in the first set. The second set contains substantial revisions of shared chapters and eight Lean module names absent from the first. The full manuscript, standalone reprints and overlapping subsets in one submission are not independent contributions.

The underlying TeX files in both archives provided a more reliable comparison than the PDF names. The [source snapshots](Source-history.zip) preserve every file except the old top-level PDF printings. Files with identical paths and contents are stored once. The source archive was read back and compared with both original ZIPs. The hashes of the original ZIPs are inside its README.

## What the indices check

The [source check](../../tools/audit_sources.py) reconstructs the occurrences directly from the two preserved source trees, then compares them with [Labels](Labels.csv), [Origins](Origins.csv) and [bibliography](bibliography.csv). It checks all statement and proof digests against the original passages and the [current chapters](../Results.csv). For the two shared labels in the separate wheel and wire drawings, each attachment now has its own row. The [PDF check](../../tools/verify.py) looks up the actual destination of each label, verifies the printed citation numbers and checks the page references in the contents.

All 3,700 source passages retain their reviewed result destinations. The 1,916 current entries retain their previous chapter, kind, number, label set and PDF destination name. The text within 57 of those environments changed. This count excludes paragraph revisions and restorations outside the environments. A group of source passages may share a destination. Conversely, the introduction and the common projection lemma contain deductions without a separate antecedent of their own.

The [figure review](Figures.md) covers the 102 diagrams used in the source papers. The [chapter map](Chapter-origins.csv) distinguishes papers printed once in this edition from their alternate old printings. For a detailed account of proof choices see [Mathematical changes](Mathematical-changes.md). The Lean comparison (`lean/Comparison.md` in [the earlier edition](Arithmetic-reconstruction-revised.zip)) checks the old declaration inventories, including six files whose imports changed. The formal checks cover only the encoded statements.

## Bibliography and prior work

The key map includes separately credited internal passages and old citations now pointing directly to chapters. All 601 public entries have a linked source. Four further entries identify three supplied notes and one computation. The two notes with the same title are the initial proposal and its correction. The manuscript keeps the counterexamples and marks the withdrawn claims.

[The register](../Citation-checks.csv) gives one row per entry. For 483 entries the normalized title was found in a record or the beginning of a document. For 15 it was located in the page or document text. For 103 there is an individual source comparison, including scans, proceedings, DOI records and versions whose titles changed. Normalization ignores capitalization, spaces, punctuation and TeX formatting. An arXiv identifier can establish the identity of a work across revisions. Checking a specific version or the validity of a cited inference requires more. Those distinctions are recorded for selected passages in the [novelty audit](Novelty-audit.pdf). A public preprint may be unrefereed, and an available record may later move.

Repeated discoveries are kept with their attribution. In particular Chapter 51 distinguishes an earlier eleven-label theorem, a public ten-label calculation marked unverified and the derivation in this manuscript. The review does not establish priority. Its five “Open” assessments concern incomplete comparisons with the literature.

## Reviews of the arguments

The following notes describe the separate reviews. The heading counts in [Headings.csv](Headings.csv) compare normalized titles of headings on their own source lines. This counts 479 changed headings across all 104 chapters. The final [verification log](../Verification.txt) supersedes preliminary build notes.

### Chapters 1–25

I expanded both source trees for these chapters, including mathematical inputs (36 distinct source names), and compared the abstracts and normalized prose against the merged chapters independently of labels. I examined substantial gaps (14 or more retained tokens), the weaker matches in the old ledger and selected short algebraic steps. The non-Euclidean rigidity chapter came from the first tree alone. I checked all 319 section and subsection headings, changing 154. All original merged environment boundaries and labels remain in order. Added references resolve to existing labels.

The changes make the shared quotient count explicit. At the triple storage bound every compatible pair has a constant number of extensions, so tightness fixes the overlap on each input. I corrected an undefined size symbol, spelled out the cover hypothesis for skipping readers, restored the support quotient needed by the tensor basis algorithm and gave the exact odd-size ratio including the binary correction. I made the equality conditions in the convex interval estimate explicit. The channel lower bound now shows the intermediate denominator before replacing it by a uniform constant.

I retained the direct distance proof with two disjoint bases beside the stronger codimension estimate. The tetrahedron swap and the two permutations with identical first steps are back. The internal-gap count and the sharper argument using outside gaps now show exactly where the linear improvement for critical tournaments comes from. The distinction between one-stage and sequential proof prices now has explicit costs.

The general limit for adaptive storage of tensor powers remains a question. The rigidity and tournament chapters delimit what their bounds resolve. The comparison is an editorial and mathematical review of the indicated sources, not an independent verification of every theorem. 

### Chapters 26–52

I compared the 27 chapters with the sources behind 1,395 entries of the previous origins table. The 118 source paths include 45 with different text in the two attachments. To check the material outside the table I used six-word matches to identify passages for close reading, including abstracts, introductions, conditional versions and unnumbered arguments. A low match can also result from moving a proof or changing its notation.

* Chapter 26 now gives the ceiling calculation for recovering the rank from one truncation, and identifies successive differences with coordinate counts. Several chapter openings restore definitions and hypotheses carried over from earlier sections in the unsplit paper.
* Chapter 30 retains the argument with rank tails and colength from the first attachment alongside the stronger result. Chapter 34 specifies the local factor in the three-projection test. Chapter 37 supplies the symmetric-matrix calculation in characteristic two. Chapter 38 identifies which rank inequalities must be equalities.
* Chapter 44 expands the spanning-forest count. Chapter 51 retains both the cycle argument for failure of semialgebraicity and the description of the projected cone. It spells out the equality intervals and distinguishes the example from the question of minimality.
* An ordered comparison with the previous chapters found the same labels, environments and heading levels. No original cross-reference targets were dropped. A draft compilation of this part using the book's prior cross-references finished without errors or overfull boxes. The final small wording change separates the Witt ring from the rank at precision zero.

These checks concern preservation and selected arguments. They cannot certify that every unnumbered sentence has an equivalent elsewhere. 

### Review of Chapters 53–80

I compared the chapter texts against the 28 corresponding roots in attachment 1 and the 21 present in attachment 2. I expanded the included prose files, checked the two versions of the abstracts separately and used runs of missing five-token sequences to locate changes independently of result numbers. This comparison can miss short edits. I checked the changed passages against the arguments around them. It is not an independent proof of every result.

All 553 labels and 216 proof environments remain in order relative to the earlier manuscript. The only added environment is a matrix display. Each of the 28 chapters received a prose or mathematical edit.

#### Proofs and examples

- Chapter 53 now explains why the eight-variable polynomial test for three factors misses the ninth variable needed with positive noise. The ideal assertion is up to radical.
- Chapters 54–62 clarify the diagonal constraints, the two tableau counts, the real rank interval, the signs in the rigidity equations and the cubic coefficient of the octagon example.
- Chapters 63–72 spell out the disjoint squares, the scope of the projective plane bounds, the exact half-rank maximum, the polynomial-degree threshold and the sharp ordinary and alternating term counts in least degree. In Chapter 70 the basis argument now gives both inequalities on its indices.
- Chapter 75 restores the shorter filtration proof for the unsquared sum of block ranks. Chapter 79 retains the shorter rank bound, the fixed projection from attachment 1 and the stronger variable projection argument. I checked idempotence, rank two and the six-row determinant of the fixed example by arithmetic over the four-element field.

#### Scope

Chapter 57 gives an open set obstructing stabilization for positive even m and p with n equal to their product. Chapters 58 and 59 identify the random graph threshold and connectivity conjectures they prove. The ten-vertex example in Chapter 62 disproves both proposed 3-core implications and leaves the planar classification open. Chapter 66 concerns one equation, without a small-circuit conclusion. Chapter 67 separates generic complex coefficients from the binary conjecture. Chapter 71 leaves the exact count in unrestricted degree open. Chapter 79 rules out the universal positive constant in the proposed solution-count bound.

I did not independently verify the cited spectral estimates used in the later chapters or the claimed external value of the matrix multiplication exponent. The numerical specializations in Chapter 67 are conditional. The symbolic inequalities do not need that value. 

### Review of Chapters 81–104

I compared the two source trees with the merged chapters, including abstracts, displayed examples, subsidiary inputs and passages outside theorem environments. A normalized phrase comparison across 50 source files flagged rewrites for inspection. The previous origin ledger maps 714 source spans to 389 spans in this part of the book, including 190 proof environments. I revisited the eleven rows marked for review, including the completion and witness arguments, the two constructions of certificates, the power bound in the toric proof, the entropy arguments and the grouping of Boolean points.

The labels and the order of the environments agree with the files at the start of this review. All newly cited labels exist.

- **81–88.** Specialization at zero prices loses the first-order directions of coincident roots but preserves their multiplicities. The text says explicitly why these count assignments even in positive characteristic. I separated arbitrary enumeration from efficient recovery in the one-way-function equivalence, made the restriction on extra equations in an ideal proof explicit and distinguished the formal cut polynomial from its values over an extension. Both balanced encodings of tours remain. The integer formula answers Szeider’s division question. The chapter explains the overlapping consequence of Uezato and Sonoda’s later identity.
- **89–97.** A spread bound concerns the random support. Different tests on that support may be incompatible. The matching, lifting, weighted and binary cases now use this convention together. I restored the bound in terms of the number of actual inputs and checked the exceptional-row corollary and its use of the earlier placement argument. The direct disjoint-test proof, both certificate constructions and the shared proofs of the layer basis and interval argument remain. The sunflower result answers the stated question for exact independence. The range of perturbed marginals is separate.
- **98–101.** I distinguished equality in the entropy bound from equality in Cauchy–Schwarz. Unequal power-of-two block sizes give the first, while the second requires equal reading counts. I separated the first failure of flatness from the first failure of representation by points. In Chapter 101 a second construction using Hamming balls was absent from the chapter. It now follows the stronger Gray-code proof. It requires more coordinates but reads all the indicators from one block alone. I also made the four-bit case explicit.
- **102–104.** The exact moment formula below four concerns a single shift working for every pair of budgets. Finite exceptional sets for asymmetric shifts are possible. The counterexample above four requires a shift. In the simplicial theorem, equality at a chosen face holds precisely when every other face in its component has maximum degree. The proof follows where the norm estimate can be strict, retaining the root’s actual degree. This resolves the arboreal conjecture. Jin’s counterexample already rules out the unrestricted statement. In the rotation argument Haar conjugation is essential.

This review checks the passages and implications described here. It does not independently certify every source proof. In particular the recent Hamiltonian circuit lower bounds, fixed-width counting estimates and spectral rigidity estimates enter as external inputs. No implication for unrestricted Boolean circuit lower bounds is inferred. The stronger equality criterion and the alternative Hamming-ball construction are paper arguments.

