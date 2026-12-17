import Proofs.IntermediateField.IntermediateFieldValuationPolyLt
import Proofs.IntermediateField.IntermediateFieldPolyAlgHomMem
import Proofs.IntermediateField.IntermediateFieldValuationPolyNeZero

noncomputable section

open Polynomial

namespace aux_sym_5167.AuxNs5216.AuxNs1151

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem aux_eq_lem_310 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_7139 k (x * y) = aux_sym_7139 k x + aux_sym_7139 k y := by
  simp only [aux_sym_7139, Derivation.leibniz, smul_add, smul_smul]
  rw [add_comm]
  congr 2 <;> field_simp

theorem aux_eq_lem_6416 {x : L} (hx : x ≠ 0) (e : ℕ) : aux_sym_7139 k (x ^ e) = (e : L) • aux_sym_7139 k x := by
  rcases e with _ | e
  · simp [aux_sym_7139]
  simp only [aux_sym_7139, Derivation.leibniz_pow, smul_smul, ← Nat.cast_smul_eq_nsmul L]
  congr 1
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

theorem aux_eq_lem_167 {O : ValuationSubring L} {l : L → ℚ} (hl : auxDef_725 O l) {x : L} (hx : x ≠ 0) (e : ℕ) :
    l (x ^ e) = e * l x := by
  induction e with
  | zero => simpa using hl.2 1 (by simp)
  | succ e ih =>
    rw [pow_succ, hl.1 _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem aux_lem_590 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : c ∈ O)
    {v : Ω[L⁄k] × L} (aux_sym_6589 : v ∈ submoduleDef_122 k O l E) : c • v ∈ submoduleDef_122 k O l E :=
  Submodule.smul_mem _ (⟨c, hc⟩ : O) aux_sym_6589

theorem aux_mem_lem_98 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} :
    ((0 : Ω[L⁄k]), (0 : L)) ∈ submoduleDef_122 k O l E :=
  (submoduleDef_122 k O l E).zero_mem

theorem aux_lem_304 {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L) q]; exact hk _

theorem aux_mem_lem_1074 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ submoduleDef_122 k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem aux_mem_lem_2232 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {a : L} (ha : a ∈ E) (ha0 : a ≠ 0) :
    (aux_sym_7139 k a, (l a : L)) ∈ submoduleDef_122 k O l E :=
  Submodule.subset_span (Or.inl ⟨a, ⟨ha, ha0⟩, rfl⟩)

theorem kaehler_eq_lem_9 {l : L → ℚ} {a : L} (ha0 : a ≠ 0) :
    a • (aux_sym_7139 k a, (l a : L)) = (KaehlerDifferential.D k L a, a * (l a : L)) := by
  ext
  · simp [aux_sym_7139, smul_smul, mul_inv_cancel₀ ha0]
  · simp

theorem aux_lem_18731 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    (hl : auxDef_725 O l) {a : L} (ha : a ∈ E) (h_step_15612 : a ∈ O) :
    (KaehlerDifferential.D k L a, (0 : L)) ∈ submoduleDef_122 k O l E := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [map_zero]; exact aux_mem_lem_98
  have h1 := aux_lem_590 h_step_15612 (aux_mem_lem_2232 (k := k) (l := l) (O := O) ha ha0)
  rw [kaehler_eq_lem_9 ha0] at h1
  have h2 : ((0 : Ω[L⁄k]), a * (l a : L)) ∈ submoduleDef_122 k O l E := by
    rcases (O.valuation_le_one_iff a).2 h_step_15612 |>.lt_or_eq with hlt | heq
    · apply aux_mem_lem_1074
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (aux_lem_304 hk _))).trans_lt hlt
    · rw [hl.2 a heq, Rat.cast_zero, mul_zero]; exact aux_mem_lem_98
  have := Submodule.sub_mem _ h1 h2
  simpa using this

theorem mem_of_alg_hom_lem_17 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {μ : L} (hμ : O.valuation μ < 1) {ω : Ω[L⁄k]} (hω : ω ∈ aux_decl_422 k O E) :
    (μ • ω, (0 : L)) ∈ submoduleDef_122 k O l E := by
  have h_step_51519 : μ ∈ O := (O.valuation_le_one_iff _).1 hμ.le
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    by_cases ha0 : a = 0
    · subst ha0; simp only [aux_sym_7139, map_zero, smul_zero]; exact aux_mem_lem_98
    have h1 := aux_lem_590 h_step_51519 (aux_mem_lem_2232 (k := k) (l := l) (O := O) ha ha0)
    have h2 : ((0 : Ω[L⁄k]), μ * (l a : L)) ∈ submoduleDef_122 k O l E := by
      apply aux_mem_lem_1074
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (aux_lem_304 hk _))).trans_lt hμ
    have := Submodule.sub_mem _ h1 h2
    convert this using 1
    ext <;> simp
  | zero => simp only [smul_zero]; exact aux_mem_lem_98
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

theorem aeval_sum_lem_14 {E : IntermediateField k L} (Q : E[X]) (x : L) :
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

theorem aeval_lem_34 {E : IntermediateField k L} {x : L} (hx : IsAlgebraic E x) (Q : E[X]) :
    IsAlgebraic E (aeval x Q) := by
  rw [isAlgebraic_iff_isIntegral] at hx ⊢
  have : Algebra.adjoin E {x} ≤ integralClosure E L :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
  exact this (aeval_mem_adjoin_singleton E x)

theorem aux_lem_22324 [CharZero k] [IsAlgClosed L] (alg : auxDef_8498) {O : ValuationSubring L} {l : L → ℚ}
    {E : IntermediateField k L} (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : auxDef_725 O l) {ε : L}
    (hε : O.valuation ε = 1) (h_step_25871 : IsAlgebraic E ε) : (aux_sym_7139 k ε, (0 : L)) ∈ submoduleDef_122 k O l E := by
  obtain ⟨Q, h_step_54020, h_step_30683, h_step_17269⟩ := poly_coeff_lt_of_intermediate_field_lem hk hε (poly_coeff_lt_of_intermediate_field_lem_3 hε h_step_25871)
  have h_step_20031 : ε ∈ O := (O.valuation_le_one_iff _).1 hε.le
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have h_step_7406 : (KaehlerDifferential.D k L (aeval ε Q), (0 : L)) ∈ submoduleDef_122 k O l E := by
    by_cases hμ0 : aeval ε Q = 0
    · rw [hμ0, map_zero]; exact aux_mem_lem_98
    have h_step_6662 : aux_sym_7139 k (aeval ε Q) ∈ aux_decl_422 k O E := alg k L O E _ hk (aeval_lem_34 h_step_25871 Q)
    have := mem_of_alg_hom_lem_17 (l := l) hk h_step_30683 h_step_6662
    convert this using 2
    simp [aux_sym_7139, smul_smul, mul_inv_cancel₀ hμ0]
  have hsum : (∑ i ∈ Finset.range (Q.natDegree + 1),
      ε ^ i • (KaehlerDifferential.D k L (Q.coeff i : L), (0 : L))) ∈ submoduleDef_122 k O l E :=
    Submodule.sum_mem _ fun i _ => aux_lem_590 (pow_mem h_step_20031 i) (aux_lem_18731 hk hl (Q.coeff i).2 (h_step_54020 i))
  have h_step_7688 : (aeval ε (derivative Q) • KaehlerDifferential.D k L ε, (0 : L)) ∈ submoduleDef_122 k O l E := by
    have := Submodule.sub_mem _ h_step_7406 hsum
    convert this using 1
    rw [aeval_sum_lem_14]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hu0 : aeval ε (derivative Q) ≠ 0 := by intro h; rw [h, map_zero] at h_step_17269; exact zero_ne_one h_step_17269
  have hunit : (aeval ε (derivative Q) * ε)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_mul, h_step_17269, hε]; simp
  have := aux_lem_590 hunit h_step_7688
  convert this using 1
  ext
  · simp only [aux_sym_7139, Prod.smul_fst, smul_smul]
    congr 1
    field_simp
  · simp

end aux_sym_5167.AuxNs5216.AuxNs1151

namespace aux_sym_5167.AuxNs5216

open AuxNs1151 in
theorem aux_lem_31830 : auxDef_10653 := by
  intro alg k L _ _ _ _ _ O l E y hk hl hy h_step_40408
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨e, he, a, h_step_52434, ha0, aux_sym_6589⟩ := aux_ne_zero_lem_240 (O := O) hy h_step_40408
  have h_step_25185 : y ^ e ≠ 0 := pow_ne_zero _ hy
  set ε := y ^ e / a with h_step_14735
  have hε0 : ε ≠ 0 := div_ne_zero h_step_25185 ha0
  have hε : O.valuation ε = 1 := by
    rw [h_step_14735, map_div₀, aux_sym_6589, div_self]
    exact (Valuation.ne_zero_iff _).2 ha0
  have h_step_28464 : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, h_step_52434⟩ : E)
  have h_step_25871 : IsAlgebraic E ε := by
    rw [isAlgebraic_iff_isIntegral] at h_step_40408 h_step_28464 ⊢
    rw [h_step_14735, div_eq_mul_inv]
    exact (h_step_40408.pow e).mul h_step_28464.inv
  have h1 := aux_lem_22324 alg hk hl hε h_step_25871
  have h2 : (aux_sym_7139 k a, (l a : L)) ∈ submoduleDef_122 k O l E := aux_mem_lem_2232 h_step_52434 ha0
  have h_step_25332 : y ^ e = a * ε := by rw [h_step_14735, mul_div_cancel₀ _ ha0]
  have h_step_45344 : l ε = 0 := hl.2 ε hε
  have h_step_47537 : (e : L) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have key : (aux_sym_7139 k y, (l y : L)) = (e : L)⁻¹ • ((aux_sym_7139 k a, (l a : L)) + (aux_sym_7139 k ε, (0 : L))) := by
    have hd : aux_sym_7139 k a + aux_sym_7139 k ε = (e : L) • aux_sym_7139 k y := by
      rw [← aux_eq_lem_310 ha0 hε0, ← h_step_25332, aux_eq_lem_6416 hy]
    have hl' : (l a : L) = (e : L) * (l y : L) := by
      have := aux_eq_lem_167 hl hy e
      rw [h_step_25332, hl.1 _ _ ha0 hε0, h_step_45344, add_zero] at this
      rw [this]; push_cast; ring
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, hd, smul_smul, inv_mul_cancel₀ h_step_47537, one_smul]
    · simp only [Prod.smul_snd, Prod.snd_add, add_zero, hl', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h_step_47537,
        one_mul]
  rw [key]
  refine aux_lem_590 ?_ (Submodule.add_mem _ h2 h1)
  have : (e : L)⁻¹ = algebraMap k L (e : k)⁻¹ := by simp
  rw [this]; exact hk _

end aux_sym_5167.AuxNs5216
