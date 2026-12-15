# Deobfuscating Levent Alpöge's Release Post (With Pointers Into the Lean Corpus)

**Prepared by:**
Michael Devine
mike@circumjovial.com
https://circumjovial.com

---

## Original Post

> *"Sleep in saturday, wake up in shock, ok, get green light, gotta get to Drew, programmatic replacement ensures externalizability asap, like a model run on it will just understand no problem, send. Some oai people knew i was supposed to fly cross country saturday but i skipped*
>
> *The problem with e.g. a timestamp i’d gotten when we decided to hold on thanksgiving was there was weird garbage in there (it was a fun exercise to prepare a zkp but that would have irritated people)*
>
> *As an aside i hadn’t said anything then because of the relevance but i obviously felt at the time the euclidean geometry paper they independently posted was yet another example of great taste by oai people. Actually i was personally too dismissive of the matmul exponent problem since it’s not really what one fights in e.g. a blackwell, clearly it was pointing towards something very beautiful!*
>
> *I don’t understand this incredible anger btw. Do any models have difficulty with the math? I’m confused"*

---

## Line-by-Line Translation

### 1. Why the Lean dump was obfuscated and shipped over the weekend

> *"Sleep in saturday, wake up in shock, ok, get green light, gotta get to Drew, programmatic replacement ensures externalizability asap, like a model run on it will just understand no problem, send. Some oai people knew i was supposed to fly cross country saturday but i skipped"*

- **The Saturday scramble:** Something broke or forced their timeline Saturday morning while he was sleeping in (he skipped a cross-country flight that folks at OpenAI knew he was scheduled to take). He got executive/legal sign-off (*"get green light"*) to publish the Lean 4 proofs immediately and sent the tarballs to **Drew Sutherland** at MIT (https://math.mit.edu/~drew/alpoge-anon-claude/index.html) for independent kernel verification and hosting.
- **Why `MXXXXX.lean` and `wXXXXXX` exist (*"programmatic replacement ensures externalizability asap"*):** Inside an AI lab's internal proving workspace, an automated proof tree of `100,481` files (`14.6M` lines) inevitably accumulates internal strings—harness identifiers, run tags, codenames, or scratch scaffolding—that legal/security review cannot clear without weeks of auditing. Instead of manually scrubbing `100,481` files, they ran a **deterministic global identifier and filename hasher** over everything except Mathlib and `src/Statements/*.lean` (and zeroed archive timestamps to `1970-01-01`) so the release was provably free of internal text and externalizable immediately.
- ***"like a model run on it will just understand no problem"*:** Because Lean's type signatures, Mathlib calls, tactic structure, and `rfl` bridge lemmas remain intact, any frontier model (or AST-guided deobfuscator, such as this repository) can recover the mathematical meaning straight from the syntax tree.

---

### 2. The unusable Thanksgiving timestamp and the Zero-Knowledge Proof

> *"The problem with e.g. a timestamp i’d gotten when we decided to hold on thanksgiving was there was weird garbage in there (it was a fun exercise to prepare a zkp but that would have irritated people)"*

- **Held back since Thanksgiving:** A major batch of these proofs was already in hand around **Thanksgiving**, when they chose to hold off announcing. To establish priority, he had generated a cryptographic hash/timestamp of the archive back then—**except** that pre-scrubbed Thanksgiving archive still contained raw internal artifacts (*"weird garbage in there"*), meaning he could not publicly release the raw Thanksgiving tarball to let third parties verify its SHA-256 pre-image.
- **The ZKP idea:** As an exercise, he built or sketched a **Zero-Knowledge Proof** demonstrating *"I know a pre-image matching my Thanksgiving commitment hash whose scrubbed/normalized Lean source equals this exact public proof"* without exposing the raw files—before realizing that publishing a ZKP of a secret proof would infuriate the mathematical community even more (*"that would have irritated people"*).

---

### 3. The mathematical bombshell: Euclidean placed tensor costs and Strassen's $\omega$

> *"As an aside i hadn’t said anything then because of the relevance but i obviously felt at the time the euclidean geometry paper they independently posted was yet another example of great taste by oai people. Actually i was personally too dismissive of the matmul exponent problem since it’s not really what one fights in e.g. a blackwell, clearly it was pointing towards something very beautiful!"*

Deobfuscating the shared core across all 15 projects (`1,844` modules shared identically between `extended-riemann-artin-dedekind-zeros` and all 14 Diophantine projects) reveals why this paragraph is the mathematical key to the entire release:

1. ***"the euclidean geometry paper they independently posted ... by oai people"*:** OpenAI's independent paper studying **Euclidean placed multi-site tensor costs**—placing legs of a multi-site tensor at geometric points in Euclidean/Hilbert space and measuring entanglement/communication cost using Euclidean distances and Strassen's asymptotic tensor spectrum.
2. ***"i hadn't said anything then because of the relevance"*:** He kept quiet when OpenAI posted that paper because **Euclidean placed tensor-cost theory is the master engine driving all 41 proved theorems in this corpus**—from `ExtendedRiemannHypothesis` and `ArtinHolomorphy` to effective `abc`, `EffectiveRoth`, `EffectiveSubspace`, `VojtaConjecture`, `BombieriLang`, `SkolemProblem`, and `ZilberPink`. Commenting publicly at the time would have given away their core mechanism while the proofs were still under wraps. You can inspect that exact engine directly in this repository:
   - **Strassen Tensor Spectrum & Multiplicative Characters** (upstream `Q/M15940.lean`, `Q/M19235.lean`): [`TensorRestricts.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Foundations/TensorSpectrum/TensorRestricts.lean) and [`ConePart2.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Foundations/TensorSpectrum/ConePart2.lean) formalize multi-site tensors, restriction preorders, Kronecker products, and ultrafilter extraction of multiplicative Strassen characters.
   - **Emergent Shared-Bit Site Metric & Symmetric-Power 6-Point Inequality** (upstream `Q/M29380.lean`, `Q/M04940.lean`): [`AbelianHeightsLePart2.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Foundations/TensorSpectrum/AbelianHeightsLePart2.lean) and [`SubsetEqualIndicatorPart2.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Foundations/TensorSpectrum/SubsetEqualIndicatorPart2.lean).
   - **Euclidean Plane ($\mathbb{R}^2$) Placed Tensor Costs, Cauchy–Crofton Perimeter & Minimal Liouville Functional** (upstream `P/M64375.lean`, `P/M82827.lean`, `P/M98293.lean`): [`PlacedTensorLiouvilleTensorLiouville120Part2.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Proofs/TensorLiouville/PlacedTensorLiouvilleTensorLiouville120Part2.lean), [`PlacedTensorLiouvilleEuclideanPlaneR2.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Proofs/TensorLiouville/PlacedTensorLiouvilleEuclideanPlaneR2.lean), and [`PlacedTensorLiouvilleAbsSumExistsPart4.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Proofs/CoreArithmetic/PlacedTensorLiouvilleAbsSumExistsPart4.lean).
   - **4-Plaquette Diagonal-Crossing Lower Bound (`P/M91195.lean`, present in all 15 projects):** [`PlaquetteModelsFourPlaquetteInapproximablePart2.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Proofs/CoreArithmetic/PlaquetteModelsFourPlaquetteInapproximablePart2.lean), which proves that crossing linkages cannot be approximated at sub-perimeter cost by 4-site square-plaquette networks (via small-bias $\mathbb{F}_2^{a^2}$ Walsh–Hadamard expanders and bitonic sorting networks), establishing non-degeneracy of the minimal Euclidean Liouville functional.
3. ***"too dismissive of the matmul exponent problem since it's not really what one fights in e.g. a blackwell, clearly it was pointing towards something very beautiful!"*:** On real AI accelerators like NVIDIA **Blackwell** GPUs, matrix-multiplication performance is dominated by HBM/SRAM memory-bandwidth hierarchy, interconnect topology, and low-precision Tensor Core tiling—not asymptotic Strassen $O(N^\omega)$ ($\omega < 3$) bilinear rank. Having dismissed the theoretical matmul-exponent literature from a hardware/systems angle, he is acknowledging that Strassen's asymptotic spectrum turned out to unlock deep arithmetic geometry and analytic number theory.

---

### 4. Confusion over the community backlash

> *"I don’t understand this incredible anger btw. Do any models have difficulty with the math? I’m confused"*

- **Two worlds colliding:** Many mathematicians reacted angrily to seeing 41 famous conjectures dropped as `100,481` hashed `w733118.v810778` Lean files without an accompanying human exposition paper. From an AI-lab perspective, programmatic hashing was simply the fastest legal path to getting kernel-checkable proofs into public hands, under the assumption that researchers would immediately point frontier models at the Lean dependency DAG to read, query, and translate the proofs.
