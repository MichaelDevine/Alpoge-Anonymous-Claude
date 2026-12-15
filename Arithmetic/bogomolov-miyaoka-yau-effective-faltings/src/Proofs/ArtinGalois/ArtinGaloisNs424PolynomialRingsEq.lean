import Proofs.ArtinGalois.ArtinGaloisNs424CoeffLt6
import Proofs.ArtinGalois.ArtinGaloisNs424ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs424ArtinGaloisExists

noncomputable section

open Polynomial

namespace Arithmetic2.WittSubspaceNs904.ArtinGaloisNs424

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem polynomial_rings_eq_lem_116 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : primeDef_174 k (x * y) = primeDef_174 k x + primeDef_174 k y := by
  simp only [primeDef_174, Derivation.leibniz, smul_add, smul_smul]
  rw [add_comm]
  congr 2 <;> field_simp

theorem abs_sum_prod_ne_zero_lem_2 {x : L} (hx : x ≠ 0) (e : ℕ) : primeDef_174 k (x ^ e) = (e : L) • primeDef_174 k x := by
  rcases e with _ | e
  · simp [primeDef_174]
  simp only [primeDef_174, Derivation.leibniz_pow, smul_smul, ← Nat.cast_smul_eq_nsmul L]
  congr 1
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

theorem artin_galois_eq_lem_80 {O : ValuationSubring L} {l : L → ℚ} (hl : IsValNeZeroPred O l) {x : L} (hx : x ≠ 0) (e : ℕ) :
    l (x ^ e) = e * l x := by
  induction e with
  | zero => simpa using hl.2 1 (by simp)
  | succ e ih =>
    rw [pow_succ, hl.1 _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem artin_galois_mem_lem_26 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : c ∈ O)
    {v : Ω[L⁄k] × L} (core_arithmetic_eq_lem_15176 : v ∈ IsSubmoduleValAbsLtPred k O l E) : c • v ∈ IsSubmoduleValAbsLtPred k O l E :=
  Submodule.smul_mem _ (⟨c, hc⟩ : O) core_arithmetic_eq_lem_15176

theorem artin_galois_mem_lem_68 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} :
    ((0 : Ω[L⁄k]), (0 : L)) ∈ IsSubmoduleValAbsLtPred k O l E :=
  (IsSubmoduleValAbsLtPred k O l E).zero_mem

theorem val_ne_zero_lem {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L) q]; exact hk _

theorem artin_galois_mem_of_val_lem_18 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ IsSubmoduleValAbsLtPred k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem artin_galois_mem_lem_1134 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {a : L} (ha : a ∈ E) (ha0 : a ≠ 0) :
    (primeDef_174 k a, (l a : L)) ∈ IsSubmoduleValAbsLtPred k O l E :=
  Submodule.subset_span (Or.inl ⟨a, ⟨ha, ha0⟩, rfl⟩)

theorem artin_galois_eq_lem_5434 {l : L → ℚ} {a : L} (ha0 : a ≠ 0) :
    a • (primeDef_174 k a, (l a : L)) = (KaehlerDifferential.D k L a, a * (l a : L)) := by
  ext
  · simp [primeDef_174, smul_smul, mul_inv_cancel₀ ha0]
  · simp

theorem artin_galois_mem_lem_792 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    (hl : IsValNeZeroPred O l) {a : L} (ha : a ∈ E) (h_mem_hyp_1278 : a ∈ O) :
    (KaehlerDifferential.D k L a, (0 : L)) ∈ IsSubmoduleValAbsLtPred k O l E := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [map_zero]; exact artin_galois_mem_lem_68
  have h1 := artin_galois_mem_lem_26 h_mem_hyp_1278 (artin_galois_mem_lem_1134 (k := k) (l := l) (O := O) ha ha0)
  rw [artin_galois_eq_lem_5434 ha0] at h1
  have h2 : ((0 : Ω[L⁄k]), a * (l a : L)) ∈ IsSubmoduleValAbsLtPred k O l E := by
    rcases (O.valuation_le_one_iff a).2 h_mem_hyp_1278 |>.lt_or_eq with hlt | heq
    · apply artin_galois_mem_of_val_lem_18
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (val_ne_zero_lem hk _))).trans_lt hlt
    · rw [hl.2 a heq, Rat.cast_zero, mul_zero]; exact artin_galois_mem_lem_68
  have := Submodule.sub_mem _ h1 h2
  simpa using this

theorem artin_galois_mem_of_val_lem_12 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {μ : L} (hμ : O.valuation μ < 1) {ω : Ω[L⁄k]} (hω : ω ∈ submodule_eq_lem_8 k O E) :
    (μ • ω, (0 : L)) ∈ IsSubmoduleValAbsLtPred k O l E := by
  have h_mem_hyp_4008 : μ ∈ O := (O.valuation_le_one_iff _).1 hμ.le
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    by_cases ha0 : a = 0
    · subst ha0; simp only [primeDef_174, map_zero, smul_zero]; exact artin_galois_mem_lem_68
    have h1 := artin_galois_mem_lem_26 h_mem_hyp_4008 (artin_galois_mem_lem_1134 (k := k) (l := l) (O := O) ha ha0)
    have h2 : ((0 : Ω[L⁄k]), μ * (l a : L)) ∈ IsSubmoduleValAbsLtPred k O l E := by
      apply artin_galois_mem_of_val_lem_18
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (val_ne_zero_lem hk _))).trans_lt hμ
    have := Submodule.sub_mem _ h1 h2
    convert this using 1
    ext <;> simp
  | zero => simp only [smul_zero]; exact artin_galois_mem_lem_68
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    convert this using 1
    ext <;> simp [smul_add]
  | smul r x _ hx =>
    have := Submodule.smul_mem _ r hx
    convert this using 1
    ext
    · simp only [Prod.smul_fst]
      rw [smul_comm]
    · simp

theorem deriv_coeff_nat_deg_mem_lem_4 {E : IntermediateField k L} (Q : E[X]) (x : L) :
    KaehlerDifferential.D k L (aeval x Q) = aeval x (derivative Q) • KaehlerDifferential.D k L x +
      ∑ i ∈ Finset.range (Q.natDegree + 1), x ^ i • KaehlerDifferential.D k L (Q.coeff i : L) := by
  set P := Q.map (algebraMap E L)
  have h1 : aeval x Q = P.eval x := by rw [aeval_def, eval₂_eq_eval_map]
  have h2 : aeval x (derivative Q) = (derivative P).eval x := by
    rw [aeval_def, eval₂_eq_eval_map, derivative_map]
  have hn : P.natDegree = Q.natDegree := natDegree_map _
  have hc : ∀ i, P.coeff i = (Q.coeff i : L) := fun i => coeff_map _ _
  rw [h1, h2, eval_eq_sum_range, derivative_eval, sum_over_range _ (by simp), hn]
  simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, hc, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul]

theorem artin_galois_prop_lem_1482 {E : IntermediateField k L} {x : L} (hx : IsAlgebraic E x) (Q : E[X]) :
    IsAlgebraic E (aeval x Q) := by
  rw [isAlgebraic_iff_isIntegral] at hx ⊢
  have : Algebra.adjoin E {x} ≤ integralClosure E L :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
  exact this (aeval_mem_adjoin_singleton E x)

theorem polynomial_rings_eq_zero_of_val_lem [CharZero k] [IsAlgClosed L] (alg : ArtinGaloisStruct396) {O : ValuationSubring L} {l : L → ℚ}
    {E : IntermediateField k L} (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : IsValNeZeroPred O l) {ε : L}
    (hε : O.valuation ε = 1) (h_step_hyp_29292 : IsAlgebraic E ε) : (primeDef_174 k ε, (0 : L)) ∈ IsSubmoduleValAbsLtPred k O l E := by
  obtain ⟨Q, h_step_hyp_61046, h_eq_hyp_5318, h_step_hyp_19510⟩ := deriv_coeff_val_lt_lem hk hε (coeff_val_lt_lem_6 hε h_step_hyp_29292)
  have h_mem_hyp_1602 : ε ∈ O := (O.valuation_le_one_iff _).1 hε.le
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have h_mem_hyp_592 : (KaehlerDifferential.D k L (aeval ε Q), (0 : L)) ∈ IsSubmoduleValAbsLtPred k O l E := by
    by_cases hμ0 : aeval ε Q = 0
    · rw [hμ0, map_zero]; exact artin_galois_mem_lem_68
    have h_step_hyp_7594 : primeDef_174 k (aeval ε Q) ∈ submodule_eq_lem_8 k O E := alg k L O E _ hk (artin_galois_prop_lem_1482 h_step_hyp_29292 Q)
    have := artin_galois_mem_of_val_lem_12 (l := l) hk h_eq_hyp_5318 h_step_hyp_7594
    convert this using 2
    simp [primeDef_174, smul_smul, mul_inv_cancel₀ hμ0]
  have hsum : (∑ i ∈ Finset.range (Q.natDegree + 1),
      ε ^ i • (KaehlerDifferential.D k L (Q.coeff i : L), (0 : L))) ∈ IsSubmoduleValAbsLtPred k O l E :=
    Submodule.sum_mem _ fun i _ => artin_galois_mem_lem_26 (pow_mem h_mem_hyp_1602 i) (artin_galois_mem_lem_792 hk hl (Q.coeff i).2 (h_step_hyp_61046 i))
  have h_eq_hyp_1326 : (aeval ε (derivative Q) • KaehlerDifferential.D k L ε, (0 : L)) ∈ IsSubmoduleValAbsLtPred k O l E := by
    have := Submodule.sub_mem _ h_mem_hyp_592 hsum
    convert this using 1
    rw [deriv_coeff_nat_deg_mem_lem_4]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hu0 : aeval ε (derivative Q) ≠ 0 := by intro h; rw [h, map_zero] at h_step_hyp_19510; exact zero_ne_one h_step_hyp_19510
  have hunit : (aeval ε (derivative Q) * ε)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_mul, h_step_hyp_19510, hε]; simp
  have := artin_galois_mem_lem_26 hunit h_eq_hyp_1326
  convert this using 1
  ext
  · simp only [primeDef_174, Prod.smul_fst, smul_smul]
    congr 1
    field_simp
  · simp

end Arithmetic2.WittSubspaceNs904.ArtinGaloisNs424

namespace Arithmetic2.WittSubspaceNs904

open ArtinGaloisNs424 in
theorem artin_galois_eq_lem_10062 : IsCoreArithmeticEqPred2254 := by
  intro alg k L _ _ _ _ _ O l E y hk hl hy h_submodule_mem_hyp_62
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨e, he, a, h_mem_hyp_4078, ha0, core_arithmetic_eq_lem_15176⟩ := val_exists_lem_38 (O := O) hy h_submodule_mem_hyp_62
  have h_step_hyp_28484 : y ^ e ≠ 0 := pow_ne_zero _ hy
  set ε := y ^ e / a with h_step_hyp_16728
  have hε0 : ε ≠ 0 := div_ne_zero h_step_hyp_28484 ha0
  have hε : O.valuation ε = 1 := by
    rw [h_step_hyp_16728, map_div₀, core_arithmetic_eq_lem_15176, div_self]
    exact (Valuation.ne_zero_iff _).2 ha0
  have h_step_hyp_32282 : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, h_mem_hyp_4078⟩ : E)
  have h_step_hyp_29292 : IsAlgebraic E ε := by
    rw [isAlgebraic_iff_isIntegral] at h_submodule_mem_hyp_62 h_step_hyp_32282 ⊢
    rw [h_step_hyp_16728, div_eq_mul_inv]
    exact (h_submodule_mem_hyp_62.pow e).mul h_step_hyp_32282.inv
  have h1 := polynomial_rings_eq_zero_of_val_lem alg hk hl hε h_step_hyp_29292
  have h2 : (primeDef_174 k a, (l a : L)) ∈ IsSubmoduleValAbsLtPred k O l E := artin_galois_mem_lem_1134 h_mem_hyp_4078 ha0
  have h_step_hyp_28666 : y ^ e = a * ε := by rw [h_step_hyp_16728, mul_div_cancel₀ _ ha0]
  have h_step_hyp_51200 : l ε = 0 := hl.2 ε hε
  have h_mem_hyp_3708 : (e : L) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have key : (primeDef_174 k y, (l y : L)) = (e : L)⁻¹ • ((primeDef_174 k a, (l a : L)) + (primeDef_174 k ε, (0 : L))) := by
    have hd : primeDef_174 k a + primeDef_174 k ε = (e : L) • primeDef_174 k y := by
      rw [← polynomial_rings_eq_lem_116 ha0 hε0, ← h_step_hyp_28666, abs_sum_prod_ne_zero_lem_2 hy]
    have hl' : (l a : L) = (e : L) * (l y : L) := by
      have := artin_galois_eq_lem_80 hl hy e
      rw [h_step_hyp_28666, hl.1 _ _ ha0 hε0, h_step_hyp_51200, add_zero] at this
      rw [this]; push_cast; ring
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, hd, smul_smul, inv_mul_cancel₀ h_mem_hyp_3708, one_smul]
    · simp only [Prod.smul_snd, Prod.snd_add, add_zero, hl', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h_mem_hyp_3708,
        one_mul]
  rw [key]
  refine artin_galois_mem_lem_26 ?_ (Submodule.add_mem _ h2 h1)
  have : (e : L)⁻¹ = algebraMap k L (e : k)⁻¹ := by simp
  rw [this]; exact hk _

end Arithmetic2.WittSubspaceNs904
