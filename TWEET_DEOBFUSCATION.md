# Deobfuscating Levent Alpöge's Release Post (With Pointers Into the Lean Corpus)

**Prepared by:**
Michael Devine | mike@circumjovial.com | https://circumjovial.com

---

## Original Post

> *"Sleep in saturday, wake up in shock, ok, get green light, gotta get to Drew, programmatic replacement ensures externalizability asap, like a model run on it will just understand no problem, send. Some oai people knew i was supposed to fly cross country saturday but i skipped*
>
> *The problem with e.g. a timestamp i'd gotten when we decided to hold on thanksgiving was there was weird garbage in there (it was a fun exercise to prepare a zkp but that would have irritated people)*
>
> *As an aside i hadn't said anything then because of the relevance but i obviously felt at the time the euclidean geometry paper they independently posted was yet another example of great taste by oai people. Actually i was personally too dismissive of the matmul exponent problem since it's not really what one fights in e.g. a blackwell, clearly it was pointing towards something very beautiful!*
>
> *I don't understand this incredible anger btw. Do any models have difficulty with the math? I'm confused"*

---

## Where to find the tensor geometry

The links below open the extended Riemann, Artin and Dedekind project. The [module map](metadata/module_path_map.json) identifies each original source file. Suggested names in the [scoped table](metadata/scoped_display_names.tsv) apply within the indicated module and can differ from the identifier in Lean.

1. **Strassen Tensor Restriction & Multiplicative Cone Witnesses** (upstream `Q/M15940.lean`, `Q/M19235.lean`):
   - [`Foundations/TensorRestriction.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Foundations/TensorRestriction.lean)
   - [`Foundations/ConeMultiplicativeWitness.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Foundations/ConeMultiplicativeWitness.lean)
2. **Three-Site & Subset Equality Indicators and Six-Site Metric Inequality** (upstream `Q/M29380.lean`, `Q/M04940.lean`):
   - [`Foundations/TripleEqualityIndicatorVariant2.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Foundations/TripleEqualityIndicatorVariant2.lean) (scoped reading `Q.M29380:w317477 -> tripleEqualityIndicator`)
   - [`Foundations/SubsetEqualityIndicatorVariant2.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Foundations/SubsetEqualityIndicatorVariant2.lean) (scoped readings `subsetEqualityIndicator` and `subsetLogPrice`)
3. **Placed Tensor Costs, Euclidean Plane ($\mathbb{R}^2$) Flat Costs, Cauchy-Crofton Support Integral & Minimal Liouville Bundle** (upstream `P/M64375.lean`, `P/M82827.lean`, `P/M98293.lean`):
   - [`Proofs/PlacedTensorCostsVariant2.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Proofs/PlacedTensorCostsVariant2.lean)
   - [`Proofs/FlatCostsAndLiouville.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Proofs/FlatCostsAndLiouville.lean)
   - [`Proofs/CoprimeModularApproximationVariant2.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Proofs/CoprimeModularApproximationVariant2.lean)
4. **Four-Plaquette Diagonal-Crossing Inapproximability** (upstream `P/M91195.lean`, present in all 15 projects):
   - [`Proofs/FourPlaquetteInapproximability.lean`](Arithmetic/extended-riemann-artin-dedekind-zeros/src/Proofs/FourPlaquetteInapproximability.lean) (`four_plaquette_inapproximable`)
