import Proofs.General.AuxLemmas772

noncomputable section

open Set Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {E : Type}

private def mvpolyComplexFinsetDef_15 (Δ : MvPolynomial (Fin 1) ℂ) (F : Finset ℂ) : MvPolynomial (Fin 1) ℂ :=
  Δ * ∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b)

private def complexFinsetDef_8 (C : aux_sym_2191 E 1) (F : Finset ℂ) : aux_sym_2191 E 1 :=
  ⟨{x ∈ C.Ω | C.p x 0 ∉ (F : Set ℂ)}, C.p, mvpolyComplexFinsetDef_15 C.Δ F⟩

private theorem mvpoly_eval_eq_of_complex_lem_9 (Δ : MvPolynomial (Fin 1) ℂ) (F : Finset ℂ) (s : AuxStruct22 1) :
    MvPolynomial.eval s (mvpolyComplexFinsetDef_15 Δ F) = MvPolynomial.eval s Δ * ∏ b ∈ F, (s 0 - b) := by
  simp [mvpolyComplexFinsetDef_15, map_prod]

private theorem mvpoly_complex_iff_of_finset_lem_2 {Δ : MvPolynomial (Fin 1) ℂ} {F : Finset ℂ} {s : AuxStruct22 1} :
    MvPolynomial.eval s (mvpolyComplexFinsetDef_15 Δ F) ≠ 0 ↔ MvPolynomial.eval s Δ ≠ 0 ∧ s 0 ∉ (F : Set ℂ) := by
  rw [mvpoly_eval_eq_of_complex_lem_9, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp [sub_eq_zero]

private theorem mvpoly_complex_ne_zero_lem_24 (b : ℂ) :
    (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => b + 1) h
  simp at this

private theorem mvpoly_complex_le_lem_23 (b : ℂ) :
    1 ≤ (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) ℂ).totalDegree := by
  by_contra h
  have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp (not_le.mp h))
  have h1 := congrArg (MvPolynomial.eval fun _ => b) h0
  have h2 := congrArg (MvPolynomial.eval fun _ => b + 1) h0
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self] at h1 h2
  rw [← h1] at h2
  simp at h2

private theorem mvpoly_complex_ne_zero_of_finset_lem_3 (F : Finset ℂ) :
    F.card ≤ (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ).totalDegree ∧
      (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert b F hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb,
      MvPolynomial.totalDegree_mul_of_isDomain (mvpoly_complex_ne_zero_lem_24 b) ih.2]
    exact ⟨by have := mvpoly_complex_le_lem_23 b; omega, mul_ne_zero (mvpoly_complex_ne_zero_lem_24 b) ih.2⟩

private def complexFinsetDef_19 (C : aux_sym_2191 E 1) (F : Finset ℂ) [TopologicalSpace E] :
    (complexFinsetDef_8 C F).Ω ≃ₜ (C.Ω.domRestrict C.p ⁻¹' {ξ : AuxStruct22 1 | ξ 0 ∉ (F : Set ℂ)}) where
  toFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  invFun y := ⟨y.1.1, y.1.2, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem eq_of_complex_finset_lem_6 (C : aux_sym_2191 E 1) (F : Finset ℂ) {s : AuxStruct22 1} (hs : s 0 ∉ (F : Set ℂ)) :
    (complexFinsetDef_8 C F).aux_sym_124 s = C.aux_sym_124 s := by
  ext x
  simp only [aux_sym_2191.aux_sym_124, complexFinsetDef_8, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, -⟩, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨hx, hs⟩, rfl⟩

private theorem iff_of_complex_finset_lem (C : aux_sym_2191 E 1) (F : Finset ℂ) (φ : E → ℝ) (δ : ℝ) :
    (complexFinsetDef_8 C F).auxDef_8461 φ δ ↔ C.auxDef_8461 φ δ := by
  constructor
  · rintro ⟨a, c, h⟩
    let v : AuxStruct22 1 → ℝ := fun s => |∑ᶠ x ∈ C.aux_sym_124 s, φ x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + aux_sym_1914 s)|
    have aux_sym_6589 : 0 ≤ ∑ b ∈ F, v fun _ => b := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨a, |c| + ∑ b ∈ F, v fun _ => b, fun s hs hsa => ?_⟩
    by_cases hsF : s 0 ∈ (F : Set ℂ)
    · have hs' : s = fun _ => s 0 := funext fun i => by rw [Subsingleton.elim i 0]
      have : v s ≤ ∑ b ∈ F, v fun _ => b := by
        rw [hs']
        exact Finset.single_le_sum (f := fun b => v fun _ => b) (fun _ _ => abs_nonneg _) hsF
      have hc := abs_nonneg c
      exact (le_add_of_nonneg_left hc).trans' this
    · have := h s (mvpoly_complex_iff_of_finset_lem_2.mpr ⟨hs, hsF⟩) hsa
      rw [eq_of_complex_finset_lem_6 C F hsF] at this
      linarith [le_abs_self c]
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, fun s hs hsa => ?_⟩
    obtain ⟨hs1, aux_sym_4074⟩ := mvpoly_complex_iff_of_finset_lem_2.mp hs
    rw [eq_of_complex_finset_lem_6 C F aux_sym_4074]
    exact h s hs1 hsa

variable [TopologicalSpace E]

private theorem of_complex_finset_lem_7 {C : aux_sym_2191 E 1} (hC : C.mvpolyEvalDef_9) (F : Finset ℂ) :
    (complexFinsetDef_8 C F).mvpolyEvalDef_9 := by
  obtain ⟨hΔ, aux_sym_398, hcov, hfin⟩ := hC
  refine ⟨mul_ne_zero hΔ (mvpoly_complex_ne_zero_of_finset_lem_3 F).2, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hxF⟩
    exact mvpoly_complex_iff_of_finset_lem_2.mpr ⟨aux_sym_398 x hx, hxF⟩
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := mvpoly_complex_iff_of_finset_lem_2.mp hξ
    have hW : IsOpen {ξ : AuxStruct22 1 | ξ 0 ∉ (F : Set ℂ)} :=
      (F.finite_toSet.isClosed.preimage (continuous_apply (0 : Fin 1) :
        Continuous fun ξ : AuxStruct22 1 => ξ 0)).isOpen_compl
    exact ((((hcov ξ h1).restrictPreimage _ h2).subtypeVal_comp _ hW).comp_homeomorph
      (complexFinsetDef_19 C F)).to_isEvenlyCovered_preimage
  · intro ξ
    exact (hfin ξ).subset fun x hx => ⟨hx.1.1, hx.2⟩

private theorem norm_le_of_complex_lem_161 (t b : ℂ) : ‖t - b‖ ≤ (1 + ‖b‖) * (1 + ‖t‖ ^ 2) := by
  have h1 := norm_sub_le t b
  have h2 : ‖t‖ ≤ 1 + ‖t‖ ^ 2 := by nlinarith [sq_nonneg (‖t‖ - 1), norm_nonneg t]
  nlinarith [norm_nonneg b, norm_nonneg t, sq_nonneg ‖t‖]

private theorem of_complex_finset_lem_6 {C : aux_sym_2191 E 1} (hΔ : C.Δ ≠ 0) (F : Finset ℂ) {f : E → ℂ}
    (hf : C.AuxNs3221 f) : (complexFinsetDef_8 C F).AuxNs3221 f := by
  obtain ⟨aux_sym_5811, a, K, hK⟩ := hf
  refine ⟨fun O σ hσ => aux_sym_5811 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1.1, (hσ.2.2 ξ hξ).2⟩⟩, a,
    K * (∏ b ∈ F, (1 + ‖b‖)) ^ a, fun x hx => ?_⟩
  have hN : aux_sym_1914 (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [aux_sym_1914]
  have hP : 0 ≤ ∏ b ∈ F, (1 + ‖b‖) := Finset.prod_nonneg fun b _ => by positivity
  have aux_sym_8200 : ∏ b ∈ F, ‖C.p x 0 - b‖ ≤ (∏ b ∈ F, (1 + ‖b‖)) * (1 + aux_sym_1914 (C.p x)) ^ F.card := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hN ▸ norm_le_of_complex_lem_161 _ _
  have aux_sym_8921 : a * (C.Δ.totalDegree + 1) + a * F.card ≤ a * ((complexFinsetDef_8 C F).Δ.totalDegree + 1) := by
    have : (complexFinsetDef_8 C F).Δ.totalDegree = C.Δ.totalDegree +
        (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ).totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hΔ (mvpoly_complex_ne_zero_of_finset_lem_3 F).2
    rw [← mul_add, this]
    exact Nat.mul_le_mul_left a (by have := (mvpoly_complex_ne_zero_of_finset_lem_3 F).1; omega)
  have h1 := hK x hx.1
  have hpos : 0 < 1 + aux_sym_1914 (C.p x) := by rw [hN]; positivity
  have hK0 : 0 ≤ K := by
    have := (mul_nonneg (pow_nonneg (norm_nonneg _) a) (norm_nonneg (f x))).trans h1
    exact nonneg_of_mul_nonneg_left this (pow_pos hpos _)
  calc ‖MvPolynomial.eval ((complexFinsetDef_8 C F).p x) (complexFinsetDef_8 C F).Δ‖ ^ a * ‖f x‖
      = (‖MvPolynomial.eval (C.p x) C.Δ‖ ^ a * ‖f x‖) * (∏ b ∈ F, ‖C.p x 0 - b‖) ^ a := by
        change ‖MvPolynomial.eval (C.p x) (mvpolyComplexFinsetDef_15 C.Δ F)‖ ^ a * ‖f x‖ = _
        rw [mvpoly_eval_eq_of_complex_lem_9, norm_mul, norm_prod, mul_pow]
        ring
    _ ≤ (K * (1 + aux_sym_1914 (C.p x)) ^ (a * (C.Δ.totalDegree + 1))) *
          ((∏ b ∈ F, (1 + ‖b‖)) * (1 + aux_sym_1914 (C.p x)) ^ F.card) ^ a :=
        mul_le_mul h1 (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) aux_sym_8200 a)
          (pow_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) a) (mul_nonneg hK0 (pow_nonneg hpos.le _))
    _ = K * (∏ b ∈ F, (1 + ‖b‖)) ^ a * (1 + aux_sym_1914 (C.p x)) ^ (a * (C.Δ.totalDegree + 1) + a * F.card) := by
        rw [mul_pow, ← pow_mul, pow_add]
        ring
    _ ≤ K * (∏ b ∈ F, (1 + ‖b‖)) ^ a * (1 + aux_sym_1914 (C.p x)) ^ (a * ((complexFinsetDef_8 C F).Δ.totalDegree + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
          (le_add_of_nonneg_right (by rw [hN]; positivity)) aux_sym_8921) (mul_nonneg hK0 (pow_nonneg hP a))

private theorem of_complex_finset_lem_8 {C : aux_sym_2191 E 1} (hΔ : C.Δ ≠ 0) (F : Finset ℂ) {φ : E → ℝ}
    (hφ : C.AuxNs627 φ) : (complexFinsetDef_8 C F).AuxNs627 φ :=
  Submodule.span_mono (fun _ hB => by
    obtain ⟨r, W, hW, hpos⟩ := hB
    exact ⟨r, W, fun i => of_complex_finset_lem_6 hΔ F (hW i), fun x hx => hpos x hx.1⟩) hφ

theorem AuxNs2999 : auxDef_11999 := by
  intro _ X _ C B hC hB
  obtain ⟨F, rfl⟩ := hB.exists_finset_coe
  exact ⟨mvpolyComplexFinsetDef_15 C.Δ F, of_complex_finset_lem_7 hC F, fun f hf => of_complex_finset_lem_6 hC.1 F hf,
    fun φ hφ => ⟨of_complex_finset_lem_8 hC.1 F hφ, congrArg sSup (Set.ext fun δ => iff_of_complex_finset_lem C F φ δ)⟩⟩

end aux_sym_5167.aux_sym_7962.Order
