module

public import Proofs.ConvexMeasure.HeightsMvpolyPolyLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs320
open MatrixLinearNs370

section MatrixLinearNs1134
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem convex_measure_eq_lem_4042 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (e : Γ ≃ Δ) : MatrixLinearNs1134 fun ω => e (E ω) := h.comp (convex_measure_eq_lem_4216 e)
theorem witt_subspace_eq_of_zmod_lem_30 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) : MatrixLinearNs1134 fun ω (_ : Unit) => E ω :=
  convex_measure_eq_lem_4042 h (Equiv.funUnique Unit Γ).symm
theorem prime_integral_eq_lem {E : Fin 2 → towerBound → Γ} : (MatrixLinearNs1134 fun ω α => E α ω) ↔ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E 0) (E 1)) := by
  refine ⟨fun h => convex_measure_eq_lem_4042 h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert convex_measure_eq_lem_4042 h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem convex_measure_eq_lem_792 [AddCommGroup Γ] {A B : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨h₁, h₂⟩ := hi.wittSubspaceDef_454 hA fun b => Equiv.addRight b
  exact convex_measure_iff_lem_102.2 ⟨h₁, hB, h₂⟩
theorem card_le_lem_1070 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (A : Finset Γ) :
    card_abs_prod_le_lem (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, CoreArithmeticInjNs2.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [card_abs_prod_le_lem, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
theorem log_card_le_lem_28 [AddCommGroup Γ] {Z : towerBound → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := sum_eq_zero_of_submodule_card_lem Γ h
  have hS : MatrixLinearNs1134 fun ω => E ω + Z ω := (hi.wittSubspaceDef_454 hE fun z => Equiv.addRight z).1
  have h₁ : H (mvpoly_poly_eq_lem_28 E Z) ≤ H (mvpoly_poly_eq_lem_28 E fun ω => E ω + Z ω) := log_card_sum_le_lem_82 (hE.1.mvpoly_poly_eq_lem_28 hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := convex_measure_le_lem_106 hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end MatrixLinearNs1134

theorem convex_measure_le_lem_3616 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := measureReal_nonneg
theorem convex_measure_iff_lem_124 {A A' : towerBound → Prop} (h : ∀ ω, A ω → A' ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem A' := measureReal_mono h

theorem log_le_lem_774 {S : towerBound → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have h_step_hyp_36582 : Loc fun ω => S ω % q := h.comp (· % q)
  have convex_measure_eq_lem_6678 : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (mvpoly_poly_eq_lem_28 (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    log_card_sum_le_lem_82 (h_step_hyp_36582.mvpoly_poly_eq_lem_28 convex_measure_eq_lem_6678) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := convex_measure_le_lem_106 h_step_hyp_36582 convex_measure_eq_lem_6678
  have h₃ := log_card_le_lem_28 convex_measure_eq_lem_6678
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith

theorem log_card_zmod_le_lem_10 {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))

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
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zmodDef_378 q (artinGaloisDef_50 q l ω) = matrixLinearDef hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (zmod_lt_lem_14 hq l ω))
  have := convex_measure_eq_lem_4042 (prime_integral_eq_lem.1 (convex_measure_eq_lem_5760 hq ⟨_, inj⟩)) ((zmodDef_378 q).prodCongr (zmodDef_378 q))
  simpa [he] using this

def convexMeasureDef_256 {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem deriv_exists_of_mvpoly_poly_lem_14 {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : towerBound → Γ} {X : towerBound → Fin q}
    {Z : towerBound → Δ} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Z)) (hi : Indep E (mvpoly_poly_eq_lem_28 X Z)) :
    ∃ Y : towerBound → Fin M, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y Z) ∧ Indep E (mvpoly_poly_eq_lem_28 Y Z) ∧ card_abs_prod_le_lem (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, h_step_hyp_61630⟩ := sum_eq_zero_of_submodule_card_lem (Fin M) (hi.1.mvpoly_poly_eq_lem_28 hu.1)
  have h₁ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 X Z)) :=
    convex_measure_iff_lem_102.2 ⟨hU, hu, h_step_hyp_61630.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (convexMeasureDef_256 h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (convexMeasureDef_256 h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (convex_measure_iff_lem_102 (E' := fun ω => (convexMeasureDef_256 h (X ω, U ω)).2).1 (convex_measure_eq_lem_4042 h₁ e)).1
  · refine (h_step_hyp_61630.convex_measure_eq_lem_18 hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (convex_measure_iff_lem_102.1 hu).1
    refine (convex_measure_iff_lem_124 fun ω hω => ?_).trans ((card_le_lem_1070 hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [convexMeasureDef_256, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn

theorem abelian_heights_exists_lem_34 {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : towerBound → Γ}
    (hi : Indep E (mvpoly_poly_eq_lem_28 (IsMvpolyPolyLtPred22 q l₁) (IsMvpolyPolyLtPred22 q l₂))) : ∃ Y : towerBound → ℕ, (∀ ω, Y ω < q) ∧ MatrixLinearNs1134 (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (mvpoly_poly_eq_lem_28 (fun ω => Y ω / N) (IsMvpolyPolyLtPred22 q l₂)) ∧ Indep E (mvpoly_poly_eq_lem_28 Y (IsMvpolyPolyLtPred22 q l₂)) ∧
      card_abs_prod_le_lem (fun ω => IsMvpolyPolyLtPred22 q l₁ ω ≠ Y ω) ≤ N / q := by
  have val_fld_4070 := NeZero.pos N
  obtain ⟨Y, hu, hY, sum_ne_zero_of_abs_lem⟩ := deriv_exists_of_mvpoly_poly_lem_14 (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN val_fld_4070) val_fld_4070)
    (Nat.div_mul_le_self q N) (convex_measure_eq_lem_3526 hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, matrixLinearDef, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((zmodDef_378 N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (zmodDef_378 N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (convex_measure_iff_lem_102 (E := fun ω => (zmodDef_378 N).symm (Y ω).modNat)
    (E' := mvpoly_poly_eq_lem_28 (fun ω => (Y ω).divNat) (matrixLinearDef hq l₂))).1 (convex_measure_eq_lem_4042 hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, sum_ne_zero_of_abs_lem.trans ?_⟩
  · simpa only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, matrixLinearDef, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, matrixLinearDef, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) val_fld_4070
    omega

end PlacedTensorLiouville.Heights.ConvexMeasureNs320
