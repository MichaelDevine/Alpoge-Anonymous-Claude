module
public import Proofs.Polynomial.PolySubmodulePrime
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq20
public import Proofs.Valuation.ValuationDerivationPoly3

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial aux_sym_5167.aux_sym_3096.AuxNs2295
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K]
  [CharP K p] [CommRing A] [Algebra (AuxNs2295 p k) A] {σ : AuxNs38} {x : σ.AuxInd2 → AuxNs2295 p k}
  {M : AuxNs5611 p k K A} {z : A}
  {β : AuxNs4401 σ} {y : β.CoeffInd → AuxNs2295 p k}

open AuxNs38 AuxNs4401

namespace AuxNs38.AuxNs5488

omit [IsAlgClosed k] [aux_sym_6047 k K] [CharP K p] in
theorem aeval_eq_lem_56 (M : AuxNs5611 p k K A) (y : β.CoeffInd → AuxNs2295 p k) :
    M.red (aeval M.coord (polyCoeffSumDef_2 y)) = aeval M.aux_sym_363 (polyCoeffSumDef_2 (auxDef_5373 y)) := by
  rw [M.aeval_eq_lem_59, ← eq_of_ring_hom_lem_428]

omit [Fact p.Prime] [IsAlgClosed k] [aux_sym_6047 k K] [CharP K p] in
private theorem aeval_le_lem {P : aux_sym_360 k K} {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (alg_hom_le_lem_19 P a) (pow_le_one' ht n)

variable (h : AuxNs5488 x M z) (hy : AuxNs364 y x)
include h

omit [CharP K p] in
private theorem exp_lem_54 {c : σ.Γ} {P : aux_sym_360 k K} (hc : (h.aux_sym_7565 c).aux_sym_8606 P) (s : σ.aux_sym_4509) :
    P.1 (σ.auxDef_284 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) s) =
      P.1 (M.red (aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c s))) *
        WithZero.exp (((σ.wt s : ℤ) • aux_sym_10661 k M.aux_sym_363) P) := by
  rw [h.aux_sym_7173.value c s, h.aux_sym_7173.toAuxStruct20.aux_lem_30649.exp_of_poly_lem ((h.aux_iff_lem_1631 c P).1 hc),
    M.aux_eq_lem_15389, h.aux_lem_3608, h.aux_lem_4860, aux_eq_lem_16564]

omit [CharP K p] in
private theorem aux_iff_lem_38 {c : σ.Γ} {P : aux_sym_360 k K} (hc : (h.aux_sym_7565 c).aux_sym_8606 P) (s : σ.aux_sym_4509) :
    P.1 (M.red (aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c s))) = 1 ↔
      AuxNs2323 ((σ.wt s : ℤ) • aux_sym_10661 k M.aux_sym_363)
        (σ.auxDef_284 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) s) P := by
  rw [AuxNs2323, h.exp_lem_54 hc s]
  constructor
  · intro e
    rw [e, one_mul]
  · intro e
    exact (mul_eq_right₀ WithZero.exp_ne_zero).1 e

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] h in
private theorem aux_lem_5972 (c : σ.Γ) (j : Fin 3) :
    σ.auxDef_284 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) (σ.s c j) =
      σ.auxDef_6814 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) c j := by
  change σ.polyDef_167 _ _ _ (σ.wt (σ.s c j)) _ = σ.polyDef_167 _ _ _ 4 _
  rw [σ.aux_sym_8720]

omit [CharP K p] in
private theorem aux_iff_lem_1549 {c : σ.Γ} {P : aux_sym_360 k K} (hc : (h.aux_sym_7565 c).aux_sym_8606 P) (j : Fin 3) :
    P.1 (M.red (aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (σ.s σ.aux_decl_918 j)))) = 1 ↔
      AuxNs2323 (((4 : ℕ) : ℤ) • aux_sym_10661 k M.aux_sym_363)
        (σ.auxDef_6814 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) σ.aux_decl_918 j)
        P := by
  rw [h.aux_iff_lem_38 hc, σ.aux_sym_8720, aux_lem_5972]

theorem aux_sym_4821 {P : aux_sym_360 k K} (hP : P.1 M.aux_sym_363 ≤ 1) : M.coord ∈ M.valuationSubalgebraDef (auxDef_2959 x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.aux_sym_3478 P
  have hA := h.aux_sym_7173.toAuxStruct20
  have hex := ((hA.aux_sym_7565 σ.aux_decl_918).toAuxStruct170.aux_iff_lem_1540 P).1
    (by rw [← aux_sym_10431, hA.fld_1807]; exact hP)
  have hmul := h.aux_lem_8924 c σ.aux_decl_918
  rw [h.aux_eq_lem_11855.1] at hmul
  exact AuxNs5611.aux_mem_lem_1121 (hc.aux_mem_lem_2049 _) ((h.aux_iff_lem_1549 hc 0).2 hex)
    (hc.aux_mem_lem_2049 _) hmul

include hy

omit [CharP K p] in
theorem aux_lem_14109 : β.AuxNs4128 M.aux_sym_363
    (σ.auxDef_284 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)))
    (polyCoeffSumDef_2 (auxDef_5373 y)) (auxDef_7728 (auxDef_5373 y)) :=
  (hy.map wittRingHomCoeffDef).aux_lem_14109 h.aux_sym_7173

theorem alg_hom_aeval_lem_9 (i : Fin β.r) {P : aux_sym_360 k K}
    (hP : P.1 (M.red (aeval M.coord (polyCoeffSumDef_2 y)) - algebraMap k K (wittRingHomCoeffDef (auxDef_7728 y i))) < 1) :
    M.AuxNs4408 (auxDef_2959 x M.coord z) P
      (aeval M.coord (polyCoeffSumDef_2 y) - algebraMap (AuxNs2295 p k) A (auxDef_7728 y i)) := by
  rw [aeval_eq_lem_56] at hP
  obtain ⟨e, -, -, h_step_39883, h_step_41004, htop, hbot⟩ := (h.aux_lem_14109 hy).aux_sym_9253 P i hP
  obtain ⟨c, hc⟩ := h.aux_sym_3478 P
  obtain ⟨κ, hκ, aux_sym_6589⟩ := h.aux_lem_6728 c
  have hfac : (aeval M.coord (polyCoeffSumDef_2 y) - algebraMap (AuxNs2295 p k) A (auxDef_7728 y i)) *
      aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (β.bot i e)) =
      aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (β.top i e)) *
        aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c β.eta) ^ (e.val + 1) := by
    obtain ⟨q, hq⟩ := hy.identities.factor i e
    have e0 := congrArg (aevalAeval M.coord z) hq
    rw [map_sub, map_mul (aevalAeval M.coord z) (polyDef_45 x), h.aeval_eq_zero, zero_mul, sub_eq_zero] at e0
    simp only [map_mul, map_pow, aux_sym_6589, aevalAeval_C, map_sub, aeval_C, β.aux_sym_10379] at e0
    refine (hκ.pow (σ.wt (β.bot i e))).mul_right_cancel ?_
    rw [β.aux_sym_10379]
    linear_combination e0
  have hw := h.exp_lem_54 hc β.eta
  have h_step_1054 : M.red (aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c β.eta)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hw
    exact h_step_39883 ((Valuation.zero_iff _).1 hw)
  have aux_sym_1266 : P.aux_sym_61 (M.red (aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c β.eta))) ≤ 1 := by
    rw [P.aux_eq_lem_12141 h_step_39883, P.aux_eq_lem_12141 h_step_1054, ← WithZero.exp_add] at hw
    have := WithZero.exp_injective hw
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  exact AuxNs5611.aux_lem_17231 hfac (hc.aux_mem_lem_2049 _) ((h.aux_iff_lem_38 hc _).2 hbot)
    (hc.aux_mem_lem_2049 _) ((h.aux_iff_lem_38 hc _).2 htop) (hc.aux_mem_lem_2049 _) h_step_1054 aux_sym_1266

omit hy in
theorem aeval_lem_37 (y : β.CoeffInd → AuxNs2295 p k) {P : aux_sym_360 k K} (hP : 1 < P.1 M.aux_sym_363) :
    M.AuxNs4408 (auxDef_2959 x M.coord z) P (aeval M.coord (polyCoeffSumDef_2 y)) := by
  have hA := h.aux_sym_7173.toAuxStruct20
  obtain ⟨c, hc⟩ := h.aux_sym_3478 P
  have hmul : M.coord * aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (σ.s σ.aux_decl_918 0)) =
      aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (σ.s σ.aux_decl_918 1)) := by
    have hm := h.aux_lem_8924 c σ.aux_decl_918
    rwa [h.aux_eq_lem_11855.1] at hm
  have hex := ((hA.aux_sym_7565 σ.aux_decl_918).toAuxStruct170.free P).resolve_left fun e => (not_le.2 hP) (by
    rw [← hA.fld_1807]
    exact ((hA.aux_sym_7565 σ.aux_decl_918).toAuxStruct170.aux_iff_lem_1540 P).2 e)
  have h1 := (h.aux_iff_lem_1549 hc 1).2 hex
  have hN1 : IsUnit (aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (σ.s σ.aux_decl_918 1))) :=
    M.fld_2841 _ fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  have huw : M.coord * (aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (σ.s σ.aux_decl_918 0)) *
      Ring.inverse (aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (σ.s σ.aux_decl_918 1)))) = 1 := by
    rw [← mul_assoc, hmul, Ring.mul_inverse_cancel _ hN1]
  have hw := AuxNs5611.aux_mem_lem_1121 (hc.aux_mem_lem_2049 _) h1 (hc.aux_mem_lem_2049 _)
    (u := aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (σ.s σ.aux_decl_918 0)) *
      Ring.inverse (aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (σ.s σ.aux_decl_918 1))))
    (by rw [mul_assoc, Ring.inverse_mul_cancel _ hN1, mul_one])
  have hrw := eq_inv_of_mul_eq_one_right (by rw [← map_mul, huw, map_one] : M.red M.coord * M.red _ = 1)
  have h_step_12211 : M.aux_sym_363 ≠ 0 := fun e => by simp [e] at hP
  refine AuxNs5611.aeval_of_poly_lem_3 huw hw ?_ (AuxNs5611.aux_lem_14738 hw ?_ ?_) (poly_lem_52 y)
  · rw [hrw, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hP
  · rw [hrw]
    exact inv_ne_zero h_step_12211
  · rw [hrw, ← zpow_neg_one, P.aux_eq_lem_11419]
    have := hA.aux_sym_6812 P
    linarith

theorem aeval_sum_eq_lem_15 (hk : AuxNs2901 k (σ.auxDef_1669 * β.d)) (F : AuxNs6282 M (auxDef_2959 x M.coord z))
    {f : K} (hf : f ∈ submoduleDef_147 k M.aux_sym_363 (p + 1)) :
    F.auxDef_5138 f = ∑ i, sumDef_32 k (aeval M.aux_sym_363 (polyCoeffSumDef_2 (auxDef_5373 y)))
      (algHomDef_64 (aeval M.aux_sym_363 (polyCoeffSumDef_2 (auxDef_5373 y))) (wittRingHomCoeffDef (auxDef_7728 y i))
        (f / aux_sym_1376 k M.aux_sym_363 (aeval M.aux_sym_363 (polyCoeffSumDef_2 (auxDef_5373 y))) ^ (p + 1) *
          algHomDef_181 (auxDef_7728 y i) (aeval M.aux_sym_363 (polyCoeffSumDef_2 (auxDef_5373 y))))) := by
  have hB := h.aux_lem_14109 hy
  have aux_sym_6653 := β.d_pos
  have hn := σ.aux_le_lem_2594
  have hξ : ∀ P : aux_sym_360 k K, P.1 (M.red (aeval M.coord (polyCoeffSumDef_2 y))) ≤ 1 → P.1 M.aux_sym_363 ≤ 1 := by
    intro P ht
    by_contra hP
    have h1 := (hB.infinity P hP).2
    rw [aeval_eq_lem_56] at ht
    have := (P.aux_lem_29087 _).2 ht
    omega
  rw [← aeval_eq_lem_56 M y]
  refine F.sum_eq_of_alg_hom_lem_6 h.aux_sym_4098 h.aux_lem_23916 (by rw [aeval_eq_lem_56]; exact hB.aux_sym_4098)
    hB.injective (fun i P hP => ⟨h.alg_hom_aeval_lem_9 hy i hP, ?_⟩)
    (fun P hP => ⟨h.aeval_lem_37 y (lt_of_not_ge fun c => (not_le.2 hP) ?_), ?_⟩)
    (fun P h1 hP => ⟨?_, ?_⟩) hf
  · rw [aeval_eq_lem_56] at hP ⊢
    obtain ⟨e, he, -⟩ := hB.aux_sym_9253 P i hP
    have := hk (e.val + 1) (Nat.succ_pos _) (by have := e.isLt; omega)
    have aux_sym_7719 : P.aux_sym_61 (aeval M.aux_sym_363 (polyCoeffSumDef_2 (auxDef_5373 y)) - algebraMap k K (wittRingHomCoeffDef (y (.value i)))) =
        e.val + 1 := he
    rw [aux_sym_7719]
    exact_mod_cast this
  · rw [aeval_eq_lem_56]
    exact aeval_le_lem c _
  · have hP' : ¬P.1 M.aux_sym_363 ≤ 1 := fun c => (not_le.2 hP) (by rw [aeval_eq_lem_56]; exact aeval_le_lem c _)
    rw [aeval_eq_lem_56, (hB.infinity P hP').2]
    have := hk β.d aux_sym_6653 (Nat.le_mul_of_pos_left _ (by omega))
    push_cast
    exact neg_ne_zero.2 this
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (h.aux_sym_4821 (hξ P hP))) (aeval_mem_adjoin_singleton _ _)
  · have hs : auxDef_12956 k (M.red (aeval M.coord (polyCoeffSumDef_2 y))) := by rw [aeval_eq_lem_56]; exact hB.aux_sym_4098
    rw [aux_eq_lem_946 hs P, aeval_eq_lem_56]
    refine hB.aux_sym_6812 P (hξ P hP) fun i => ?_
    have := (h1 i).ge
    rw [aeval_eq_lem_56] at this
    exact not_lt.2 this

end AuxNs38.AuxNs5488

end aux_sym_5167.aux_sym_3096
