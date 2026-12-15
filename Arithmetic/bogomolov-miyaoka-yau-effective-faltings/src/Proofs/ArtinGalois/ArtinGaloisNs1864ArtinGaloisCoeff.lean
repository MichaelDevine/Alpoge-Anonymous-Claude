import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1864
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module

section General
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem artin_galois_prop_of_coeff_lem_16 {B : Type} [CommRing B] [Algebra B L] {x : L} {p : L[X]} (m : p.Monic)
    (e : p.eval x = 0) (c : ∀ n, p.coeff n ∈ Set.range (algebraMap B L)) : IsIntegral B x := by
  have : Nontrivial B := (algebraMap B L).domain_nontrivial
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap B L) p).2 c) m
  exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem artin_galois_prop_lem_312 {A B : Type} [CommRing A] [Algebra A L] [CommRing B] [Algebra B L]
    (h : ∀ a, algebraMap A L a ∈ Set.range (algebraMap B L)) {x : L} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, m, e⟩ := hx
  exact artin_galois_prop_of_coeff_lem_16 (m.map (algebraMap A L)) (by rwa [eval_map]) fun n => by rw [coeff_map]; exact h _

theorem artin_galois_mem_lem_480 {C : Subring L} {U : ValuationSubring L} (h : C ≤ U.toSubring) {x : L} (hx : IsIntegral C x) :
    x ∈ U := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (artin_galois_prop_lem_312 (B := U) (fun a => ⟨⟨a.1, h a.2⟩, rfl⟩) hx)
  exact y.2

theorem artin_galois_iff_of_coeff_lem {R : Subring K} {p : K[X]} (c : ∀ n, p.coeff n ∈ R) : aeval f p ∈ gen R {f} := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (core_arithmetic_iff_lem_466 (c i)) (Subring.pow_mem _ (witt_subspace_mem_lem_370 (Set.mem_singleton f)) _)

theorem artin_galois_iff_lem_286 [Algebra K[X] L] (e : ∀ q, algebraMap K[X] L q = aeval f q) {x : L} :
    x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f ↔ IsIntegral K[X] x := by
  have : gen (⊤ : Subring K) {f} ≤ (algebraMap K[X] L).range :=
    ideal_eventually_lem.2 ⟨fun a _ => ⟨C a, by rw [e, aeval_C]⟩, fun a ha => ⟨X, by rw [e, aeval_X]; exact ha.symm⟩⟩
  exact ⟨artin_galois_prop_lem_312 fun a => this a.2,
    artin_galois_prop_lem_312 fun q => ⟨⟨_, artin_galois_iff_of_coeff_lem (p := q) fun _ => trivial⟩, (e q).symm⟩⟩

theorem artin_galois_mem_lem_534 {x : L} (hx : x ∈ tendsto_eq_lem_112 W.toSubring f) : x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f :=
  artin_galois_prop_lem_312 (fun a => ⟨⟨a.1, matrix_linear_eq_lem_1564 le_top subset_rfl a.2⟩, rfl⟩) (core_arithmetic_iff_lem_894.1 hx)

theorem coeff_exists_lem_52 {x : L} (hx : x ∈ tendsto_eq_lem_112 W.toSubring f) : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V := fun V hV =>
  artin_galois_mem_lem_480 (ideal_eventually_lem.2 ⟨fun a ha => (V.above a).2 ha, Set.singleton_subset_iff.2 hV.1⟩) (core_arithmetic_iff_lem_894.1 hx)

theorem coeff_exists_lem_66 (W : ValuationSubring K) {p : K[X]} (hp : p ≠ 0) :
    ∃ c : K, (∀ i, (C c * p).coeff i ∈ W) ∧ ∃ i, (C c * p).coeff i = 1 := by
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => W.valuation (p.coeff i)) (by simpa using hp)
  have ideal_zmod_eventually_lem : p.coeff j ≠ 0 := mem_support_iff.1 hj
  refine ⟨(p.coeff j)⁻¹, fun i => ?_, j, by simp [ideal_zmod_eventually_lem]⟩
  by_cases hi : i ∈ p.support
  · rw [← W.valuation_le_one_iff, coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm i hi) zero_le
  · rw [coeff_C_mul, notMem_support_iff.1 hi, mul_zero]; exact W.zero_mem

variable (W f) in
structure PolynomialRingsNs106 (R : ValuationSubring K⟮f⟯) : Prop where
  ex : ∃ V ∈ tot_deg_sum_prod_exists_lem W f, WittSubspaceWeightNs2 R V.V
  int : ∀ x, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) → IsIntegral R x

end General

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} {f : L}

theorem core_arithmetic_eq_lem_22472 (h : CoreArithmeticStruct314) (hW : ∀ q : ℚ, (q : K) ∈ W) (f : L) : tot_deg_sum_prod_exists_lem W f⁻¹ = tot_deg_sum_prod_exists_lem W f := by
  have : ∀ x : L, tot_deg_sum_prod_exists_lem W x ⊆ tot_deg_sum_prod_exists_lem W x⁻¹ := fun x V hV => by
    have b := ((h.basic K L W hW).2.2.1 V).2.2.1
    have t := (b x).1 hV
    have x0 : V.zmodZmodDef x ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
    refine (b _).2 ?_
    rw [V.core_arithmetic_ne_zero_lem_542 (V.val_iff_lem_198.1 x0)]
    exact fun c => t (IsAlgebraic.inv_iff.1 c)
  exact (by simpa using this f⁻¹ : tot_deg_sum_prod_exists_lem W f⁻¹ ⊆ tot_deg_sum_prod_exists_lem W f).antisymm (this f)

theorem norm_sum_le_of_compact_lem (f : L) : ∀ x, x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f ↔ ∀ Q : CoreArithmeticNs226 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 := fun x => by
  refine ⟨fun hx Q hQ => artin_galois_mem_lem_480 (U := Q.1.valuationSubring)
    (ideal_eventually_lem.2 ⟨fun a _ => ?_, Set.singleton_subset_iff.2 hQ⟩) (core_arithmetic_iff_lem_894.1 hx), fun hx => ?_⟩
  · change Q.1 _ ≤ 1
    rcases eq_or_ne a 0 with rfl | a0
    · simp
    · exact (Q.2.2 a a0).le
  · have := iInf_valuationSubring_superset (s := algebraMap K L '' (⊤ : Subring K) ∪ {f})
    refine this.le (Subring.mem_iInf.2 fun O => ?_)
    rcases eq_or_ne O.1 ⊤ with e | e
    · rw [e]; trivial
    · obtain ⟨P, hP⟩ := coeff_exists_of_nat_deg_lem_2 (k := K) O.1 e fun a => O.2 (.inl ⟨a, trivial, rfl⟩)
      exact (hP x).2 (hx P ((hP f).1 (O.2 (.inr rfl))))

theorem val_eq_of_coeff_lem_8 (h : CoreArithmeticStruct314) (hW : ∀ q : ℚ, (q : K) ∈ W) {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f) (p : K[X])
    (c : ∀ n, p.coeff n ∈ W) {i : ℕ} (hi : p.coeff i = 1) : V.V.valuation (aeval f p) = 1 := by
  obtain ⟨-, b, -, b'⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, b'⟩ := b' f hV
  refine ((V.V.valuation_le_one_iff _).2 ((b' p).2 c)).antisymm ?_
  obtain ⟨a, ha⟩ := b (aeval f p)
  have p0 : aeval f p ≠ 0 := fun e => t ⟨p, fun z => by simp [z] at hi, e⟩
  have v0 : V.V.valuation (aeval f p) ≠ 0 := by simpa using p0
  have h1 : aeval f (C a⁻¹ * p) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ v0]
  have h2 := (V.V.valuation_le_one_iff _).2 ((V.above _).2 ((b' _).1 h1 i))
  rw [coeff_C_mul, hi, mul_one, map_inv₀, map_inv₀, ← ha] at h2
  exact (inv_le_one₀ (zero_lt_iff.2 v0)).1 h2

variable {R : ValuationSubring K⟮f⟯}

theorem coeff_mem_lem_112 (h : CoreArithmeticStruct314) (hW : ∀ q : ℚ, (q : K) ∈ W) (g : PolynomialRingsNs106 W f R) {p : K[X]} {a : K⟮f⟯}
    (ha : a ∈ R) (e : algebraMap K⟮f⟯ L a = aeval f p) : ∀ n, p.coeff n ∈ W := by
  obtain ⟨V, hV, hR⟩ := g.ex
  exact ((((h.basic K L W hW).2.2.1 V).2.2.2 f hV).2 p).1 (e ▸ (hR a).2 ha)

theorem convex_measure_eq_of_norm_lem_20 (h : CoreArithmeticStruct314) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : PolynomialRingsNs106 W f R) :
    ∀ x, x ∈ tendsto_eq_lem_112 W.toSubring f ↔ x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V := fun x => by
  refine ⟨fun hx => ⟨artin_galois_mem_lem_534 hx, coeff_exists_lem_52 hx⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨_, _, _, _, e⟩ := artin_galois_exists_lem_874 hf
  have core_arithmetic_le_lem_4728 := (artin_galois_iff_lem_286 e).1 h1
  have core_arithmetic_le_lem_2850 := g.int x h2
  have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' K⟮f⟯ core_arithmetic_le_lem_4728
  have e2 := minpoly.isIntegrallyClosed_eq_field_fractions' K⟮f⟯ core_arithmetic_le_lem_2850
  refine artin_galois_prop_of_coeff_lem_16 ((minpoly.monic (core_arithmetic_le_lem_4728.tower_top (A := K⟮f⟯))).map (algebraMap K⟮f⟯ L))
    (by rw [eval_map_algebraMap, minpoly.aeval]) fun n => ?_
  have c1 : algebraMap K⟮f⟯ L ((minpoly K⟮f⟯ x).coeff n) = aeval f ((minpoly K[X] x).coeff n) := by
    rw [e1, coeff_map, ← IsScalarTower.algebraMap_apply, e]
  have c2 : (minpoly K⟮f⟯ x).coeff n ∈ R := by rw [e2, coeff_map]; exact ((minpoly R x).coeff n).2
  rw [coeff_map, c1]
  exact ⟨⟨_, artin_galois_iff_of_coeff_lem (R := W.toSubring) (coeff_mem_lem_112 h hW g c2 c1)⟩, rfl⟩

theorem convex_measure_eq_of_norm_lem_6 (h : CoreArithmeticStruct314) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : PolynomialRingsNs106 W f R) :
    ∀ x ∈ tendsto_eq_lem_112 W.toSubring f, ∃ p, IsMatrixLinearEqPred782 f x p ∧ ∀ n, p.coeff n ∈ W := fun x hx => by
  obtain ⟨_, _, _, _, e⟩ := artin_galois_exists_lem_874 hf
  have := separable_exists_lem_6 hf
  have core_arithmetic_le_lem_4728 := Algebra.isIntegral_trace (L := K⟮f⟯) ((artin_galois_iff_lem_286 e).1 (artin_galois_mem_lem_534 hx))
  have core_arithmetic_le_lem_2850 := Algebra.isIntegral_trace (L := K⟮f⟯) (g.int x (coeff_exists_lem_52 hx))
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1 core_arithmetic_le_lem_4728
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 core_arithmetic_le_lem_2850
  have c : algebraMap K⟮f⟯ L (Algebra.trace K⟮f⟯ L x) = aeval f p := by
    rw [← hp, ← IsScalarTower.algebraMap_apply, e]
  exact ⟨p, c, coeff_mem_lem_112 h hW g (ha ▸ a.2) c⟩

theorem val_mem_lem_60 (h : CoreArithmeticStruct314) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : PolynomialRingsNs106 W f R) :
    ∀ x, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation (aeval f p) = 1) ∧
      aeval f p * x ∈ tendsto_eq_lem_112 W.toSubring f := fun x hx => by
  obtain ⟨_, _, _, _, e⟩ := artin_galois_exists_lem_874 hf
  have := separable_exists_lem_6 hf
  obtain ⟨q, q0, hq⟩ := ((IsFractionRing.isAlgebraic_iff K[X] K⟮f⟯ L).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  obtain ⟨c, hc, i, hi⟩ := coeff_exists_lem_66 W q0
  have v := fun V (hV : V ∈ tot_deg_sum_prod_exists_lem W f) => val_eq_of_coeff_lem_8 h hW hV _ hc hi
  refine ⟨C c * q, v, (convex_measure_eq_of_norm_lem_20 h hW hf g _).2 ⟨(artin_galois_iff_lem_286 e).2 ?_, fun V hV =>
    mul_mem ((V.V.valuation_le_one_iff _).1 (v V hV).le) (hx V hV)⟩⟩
  rw [← e, ← Algebra.smul_def, mul_smul]
  exact hq.smul _

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1864
