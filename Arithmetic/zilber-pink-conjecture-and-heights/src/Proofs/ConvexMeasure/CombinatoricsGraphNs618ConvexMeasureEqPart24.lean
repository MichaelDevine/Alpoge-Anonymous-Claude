module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPolyLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights.ConvexMeasureNs320
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.Heights
open MatrixLinearNs370

section MatrixLinearNs1134
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem convex_measure_eq_lem_4042 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (e : Γ ≃ Δ) : MatrixLinearNs1134 fun ω => e (E ω) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e

theorem witt_subspace_eq_of_zmod_lem_30 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) : MatrixLinearNs1134 fun ω (_ : Unit) => E ω :=
  convex_measure_eq_lem_4042 h (Equiv.funUnique Unit Γ).symm

theorem prime_integral_eq_lem {E : Fin 2 → towerBound → Γ} : (MatrixLinearNs1134 fun ω α => E α ω) ↔ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E 0) (E 1)) := by
  refine ⟨fun h => convex_measure_eq_lem_4042 h (piFinTwoEquiv fun _ => Γ), fun h => ?_⟩
  convert convex_measure_eq_lem_4042 h (piFinTwoEquiv fun _ => Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl

theorem convex_measure_eq_lem_792 [AddCommGroup Γ] {A B : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) B) :=
  convex_measure_eq_lem_4042 h ((Equiv.prodComm _ _).trans
    ((Equiv.prodShear (Equiv.refl Γ) Equiv.addRight).trans (Equiv.prodComm _ _)))

theorem card_le_lem_1070 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (A : Finset Γ) :
    card_abs_prod_le_lem (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  classical
  refine (CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h fun x : Γ => x ∈ A).trans_le ?_
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  gcongr
  exact fun x hx => by simpa using hx

theorem log_card_le_lem_28 [AddCommGroup Γ] {Z : towerBound → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_3884 hI]
  exact ComplexAnalyticNs196.log_card_sum_le_lem_20 _

end MatrixLinearNs1134

theorem convex_measure_le_lem_3616 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := CombinatoricsGraphNs104.convex_measure_le_lem_3616 A

theorem convex_measure_iff_lem_124 {A A' : towerBound → Prop} (h : ∀ ω, A ω → A' ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem A' :=
  measureReal_mono fun ω => h ω

theorem log_le_lem_774 {S : towerBound → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  let C : towerBound → Fin 2 := fun ω => ⟨S ω / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω)⟩
  have hR : Loc fun ω => S ω % q := h.convex_measure_eq_lem_7476 fun _ _ e => by simp only [e]
  have hC : Loc C := h.convex_measure_eq_lem_7476 fun _ _ e => by simp only [C, e]
  have h₁ : H S ≤ H (mvpoly_poly_eq_lem_28 (fun ω => S ω % q) C) := log_card_sum_le_lem_82 (hR.mvpoly_poly_eq_lem_28 hC) fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, C, Prod.mk.injEq, Fin.mk.injEq] at e
    rw [← Nat.div_add_mod (S ω) q, e.1, e.2, Nat.div_add_mod]
  have h₂ := convex_measure_le_lem_106 hR hC
  have h₃ : H C ≤ Real.log 2 := by simpa using log_card_le_lem_28 hC
  linarith

theorem log_card_zmod_le_lem_10 {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b := by
  have hε0 : 0 ≤ ε := h0.trans h
  have hh := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨hε0, by linarith⟩ h
  linarith [mul_le_mul h hab ha hε0]

theorem zmod_lt_lem_14 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : towerBound) : IsMvpolyPolyLtPred22 q l ω < q :=
  (ω (val_iff_lem_8 q l)).2.trans_eq (Nat.sub_add_cancel hq)

def zmodDef_378 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def matrixLinearDef {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : towerBound) : Fin q := ⟨IsMvpolyPolyLtPred22 q l ω, zmod_lt_lem_14 hq l ω⟩
theorem convex_measure_eq_lem_3526 {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (matrixLinearDef hq l₁) (matrixLinearDef hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have hc := prime_integral_eq_lem.1 (convex_measure_eq_lem_5760 hq ⟨![l₁, l₂], by simp [hl]⟩)
  convert convex_measure_eq_lem_4042 hc ((zmodDef_378 q).prodCongr (zmodDef_378 q)) using 1
  funext ω
  exact Prod.ext (Fin.ext (ZMod.val_cast_of_lt (zmod_lt_lem_14 hq l₁ ω)).symm)
    (Fin.ext (ZMod.val_cast_of_lt (zmod_lt_lem_14 hq l₂ ω)).symm)

def convexMeasureDef_256 {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem deriv_exists_of_mvpoly_poly_lem_14 {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : towerBound → Γ}
    {X : towerBound → Fin q} {Z : towerBound → Δ} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Z)) (hi : Indep E (mvpoly_poly_eq_lem_28 X Z)) :
    ∃ Y : towerBound → Fin M, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y Z) ∧ Indep E (mvpoly_poly_eq_lem_28 Y Z) ∧
      card_abs_prod_le_lem (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have hX := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu
  have tail : card_abs_prod_le_lem (fun ω => M ≤ (X ω : ℕ)) ≤ (q - M : ℕ) / q := by
    classical
    refine (card_le_lem_1070 hX (Finset.univ.filter fun x : Fin q => M ≤ (x : ℕ))).trans_eq' (by simp)
      |>.trans ?_
    rw [Fintype.card_fin]
    gcongr
    refine (Finset.card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn).trans
      (Nat.card_Ico M q).le
    simp_all
  have off : ∀ Y : towerBound → Fin M, (∀ ω, (X ω : ℕ) < M → (X ω : ℕ) = Y ω) →
      card_abs_prod_le_lem (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := fun Y hY =>
    (convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem => not_lt.1 fun lt => coeff_ne_zero_of_val_lem (hY ω lt)).trans tail
  obtain rfl | hM2 : M = 1 ∨ 2 ≤ M := by omega
  · refine ⟨fun _ => 0, convex_measure_eq_lem_4042 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hu) (Equiv.uniqueProd _ (Fin 1)).symm,
      hi.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 E) fun ω ω' e => ?_, off _ fun ω lt => by simp; omega⟩
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
    simp [mvpoly_poly_eq_lem_28, e.2]
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨I, hE, hXZ⟩ := CombinatoricsGraphNs104.convex_measure_prop_lem_604 hi.1 hi.2.1
  let k := I.sup Prod.snd + 1
  let U : towerBound → Fin M := fun ω => zmodDef_378 M (artinGaloisDef_50 M k ω)
  have hU : MatrixLinearNs1134 U := convex_measure_eq_lem_4042 (convex_measure_eq_lem_4042
    (convex_measure_eq_lem_5760 hM2 ⟨fun _ : Fin 1 => k, fun _ _ _ => Subsingleton.elim _ _⟩)
    (Equiv.funUnique (Fin 1) (ZMod M))) (zmodDef_378 M)
  have matrix_linear_eq_lem_1834 : DependsOn U ({val_iff_lem_8 M k} : Finset CombinatoricsGraphNs16) := fun ω ω' e => by
    simp only [U, artinGaloisDef_50, e (val_iff_lem_8 M k) (by simp)]
  have lin_indep_submodule_disjoint_exists_lem : Disjoint I {val_iff_lem_8 M k} := Finset.disjoint_singleton_right.2 fun hn => by
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) hn)
  let W := mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Z) U
  have hW : MatrixLinearNs1134 W := convex_measure_iff_lem_102.2 ⟨hu, hU, convex_measure_prop_of_disjoint_lem_2 hXZ matrix_linear_eq_lem_1834 lin_indep_submodule_disjoint_exists_lem⟩
  have h_step_hyp_36184 : Indep E W :=
    ((convex_measure_prop_of_disjoint_lem_2 matrix_linear_eq_lem_1834 (CombinatoricsGraphNs104.convex_measure_prop_lem_520 hE hXZ) lin_indep_submodule_disjoint_exists_lem.symm).convex_measure_eq_lem_18 hi).2.mono
      (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 E) fun ω ω' e => by
        simp only [W, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
        tauto
  let K : (Fin q × Δ) × Fin M ≃ (Fin M × Δ) × Fin q :=
    { toFun := fun w => (((convexMeasureDef_256 h (w.1.1, w.2)).1, w.1.2), (convexMeasureDef_256 h (w.1.1, w.2)).2)
      invFun := fun w =>
        ((((convexMeasureDef_256 h).symm (w.1.1, w.2)).1, w.1.2), ((convexMeasureDef_256 h).symm (w.1.1, w.2)).2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  refine ⟨fun ω => (convexMeasureDef_256 h (X ω, U ω)).1, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (convex_measure_eq_lem_4042 hW K),
    h_step_hyp_36184.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 E) fun ω ω' e => ?_,
    off _ fun ω lt => by simp [convexMeasureDef_256, lt]⟩
  simp only [W, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
  simp only [mvpoly_poly_eq_lem_28, e]

theorem abelian_heights_exists_lem_34 {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q)
    {E : towerBound → Γ} (hi : Indep E (mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂))) :
    ∃ Y : towerBound → ℕ, (∀ ω, Y ω < q) ∧ MatrixLinearNs1134 (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (mvpoly_poly_eq_lem_28 (fun ω => Y ω / N) (IsMvpolyPolyLtPred22 q l₂)) ∧
      Indep E (mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)) ∧
      card_abs_prod_le_lem (fun ω => IsMvpolyPolyLtPred22 q l₁ ω ≠ Y ω) ≤ N / q := by
  have val_fld_4070 := NeZero.pos N
  have hM : 0 < q / N * N := Nat.mul_pos (Nat.div_pos hN val_fld_4070) val_fld_4070
  have hi' : Indep E (mvpoly_poly_eq_lem_28 (matrixLinearDef hq l₁) (matrixLinearDef hq l₂)) :=
    hi.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 E) fun ω ω' e => by
      simp_all [mvpoly_poly_eq_lem_28, matrixLinearDef, IsMvpolyPolyLtPred22]
  obtain ⟨Y, hu, h_step_hyp_43178, hpr⟩ := deriv_exists_of_mvpoly_poly_lem_14 hM (Nat.div_mul_le_self q N) (convex_measure_eq_lem_3526 hq hl) hi'
  let F := fun ω => finProdFinEquiv.symm (Y ω)
  have hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (F ω).2) (mvpoly_poly_eq_lem_28 (fun ω => (F ω).1) (matrixLinearDef hq l₂))) :=
    convex_measure_eq_lem_4042 hu
      (((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))
  obtain ⟨hm, -, hind⟩ := convex_measure_iff_lem_102.1 hT
  have key : ∀ ω, ((Y ω : ℕ) : ZMod N) = (zmodDef_378 N).symm (F ω).2 := fun ω => by
    simp [zmodDef_378, F, finProdFinEquiv, ZMod.natCast_mod]
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), ?_, ?_, ?_, ?_⟩
  · simpa only [key] using convex_measure_eq_lem_4042 hm (zmodDef_378 N).symm
  · refine hind.mono (fun ω ω' e => by simp only [key, e]) fun ω ω' e => ?_
    simp_all [mvpoly_poly_eq_lem_28, matrixLinearDef, IsMvpolyPolyLtPred22, F, finProdFinEquiv, Fin.ext_iff]
  · refine h_step_hyp_43178.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 E) fun ω ω' e => ?_
    simp_all [mvpoly_poly_eq_lem_28, matrixLinearDef, IsMvpolyPolyLtPred22]
  · refine hpr.trans ?_
    have h₁ := Nat.div_add_mod q N
    have h₂ := Nat.mod_lt q val_fld_4070
    rw [mul_comm] at h₁
    gcongr
    omega

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights.ConvexMeasureNs320
