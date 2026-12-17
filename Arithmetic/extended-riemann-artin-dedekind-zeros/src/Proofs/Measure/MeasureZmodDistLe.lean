module

public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureZmodDist11
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureZmodPrimeLe66
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7
import Proofs.Measure.MeasureFilterDistLe15
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureZmodDistLe30
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureFilterDist21

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

private theorem aux_le_lem_2741 (τ h : ℝ) : 0 ≤ aux_sym_406 τ h := Real.sqrt_nonneg _

private theorem aux_le_lem_8837 {τ h h' : ℝ} (hτ : 0 ≤ τ) (hh : h ≤ h') : aux_sym_406 τ h ≤ aux_sym_406 τ h' := by
  unfold aux_sym_406
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hh hτ]

theorem aux_lem_4921 {y : AuxStruct302 w Γ} {S Λ Λ' e e' : ℝ} (h : AuxNs462 y S Λ e) (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    AuxNs462 y S Λ' e' := by
  intro X X' hX hX' τ h0 h1 hτ
  have := h X X' hX hX' τ h0 h1 hτ
  have hk := aux_le_lem_2741 τ S
  nlinarith [mul_le_mul_of_nonneg_right hΛ hk]

theorem aux_lem_29905 {f : Γ' → Γ} (hf : AuxNs234 f) {y : AuxStruct302 w Γ} {S Λ e : ℝ} (h : AuxNs462 y S Λ e) :
    AuxNs462 (aux_sym_254 f hf y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  refine h _ _ (aux_lem_24513 hf X hX) (aux_lem_24513 hf X' hX') τ h0 h1 ?_
  refine le_trans (AuxNs325.aux_le_lem_3747 fun o ho => ?_) hτ
  intro hc
  exact ho (by rw [hc])

theorem aux_lem_25556 {y y' : AuxStruct302 w Γ} {S Λ Λ' e e' : ℝ} (h : AuxNs462 y S Λ e) (h' : AuxNs462 y' S Λ' e') :
    AuxNs462 (add y y') S (Λ + Λ') (e + e') := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  have b := h' X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ y'.Y X) (y.Y X' ⊞₂ y'.Y X') ≤ _
  refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
  linarith

theorem of_nnreal_lem_76 (c : ℝ≥0) {y : AuxStruct302 w Γ} {S Λ e : ℝ} (h : AuxNs462 y S Λ e) :
    AuxNs462 (y.smul c) S (c * Λ) (c * e) := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (c • y.Y X) (c • y.Y X') ≤ _
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  have hc : (0 : ℝ) ≤ c := c.2
  nlinarith [mul_le_mul_of_nonneg_left a hc]

theorem of_log_nnreal_lem_14 (ρ : ℝ≥0) (φ : Γ → Θ) {y : AuxStruct302 w Γ} {S Λ e : ℝ} (hS : Real.log (Fintype.card Θ) ≤ S)
    (h : AuxNs462 y S Λ e) : AuxNs462 (nnreal_aux ρ φ y) S (Λ + 2 * ρ) e := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o))
    (y.Y X' ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X' o)) ≤ _
  have hp : (aux_sym_297 fun o => φ (X o) ≠ φ (X' o)) ≤ τ := by
    refine le_trans (AuxNs325.aux_le_lem_3747 fun o ho => ?_) hτ
    intro hc
    exact ho (by rw [hc])
  have hN : ∀ Z : aux_sym_1797 → Θ, (Set.range Z).ncard ≤ Fintype.card Θ := fun Z => by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have b : dist (aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) (aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X' o)) ≤
      2 * aux_sym_406 τ (Real.log (Fintype.card Θ)) := dist_log_le_lem_18 w.A.toAuxStruct53 (Loc.comp hX.1 φ) (Loc.comp hX'.1 φ) (hN _) (hN _) h0 h1 hp
  have hk := aux_le_lem_8837 (h := Real.log (Fintype.card Θ)) h0 hS
  refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  have c := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) hρ
  nlinarith

theorem of_nnreal_lem_354 (θ : ℝ≥0) {y : AuxStruct302 w Γ} {S Λ e : ℝ} (h : AuxNs462 y S Λ e) : AuxNs462 (aux_sym_1960 θ y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  exact (dist_le_of_nnreal_lem_42 ((y.fix X hX).aux_lem_32935 hX.1) ((y.fix X' hX').aux_lem_32935 hX'.1) θ).trans
    (h X X' hX hX' τ h0 h1 hτ)

private theorem aux_lem_22965 {Γ₁ Γ₂ : Type} {Z₁ : aux_sym_1797 → Γ₁} {Z₂ : aux_sym_1797 → Γ₂} {u : w.A.M.F}
    (h : aux_sym_34 (aux_sym_352 Z₁ Z₂) u) : aux_sym_34 (aux_sym_352 Z₂ Z₁) u :=
  h.mono fun o o' he => by
    simp only [aux_sym_352, Prod.mk.injEq] at he ⊢
    exact ⟨he.2, he.1⟩

theorem aux_lem_30519 [Nonempty Φ] {y : AuxStruct302 w (Γ × Φ)} {S Λ e : ℝ} (h : AuxNs462 y S Λ e) : AuxNs462 (push y) S Λ e := by
  intro X X' hX hX' τ h_step_31128 hτ1 hpr
  obtain ⟨U, hU, hind⟩ := aux_lem_9289 Φ (hX.1.aux_sym_352 hX'.1)
  have hiX : Indep X U := (hind.mono (aux_sym_1069.aux_lem_22342 U) (aux_sym_1069.aux_sym_10186 X X')).symm
  have h_step_50427 : Indep X' U := (hind.mono (aux_sym_1069.aux_lem_22342 U) (aux_sym_1069.aux_sym_2975 X X')).symm
  have h_step_36681 : AuxNs2909 (aux_sym_352 X U) := aux_sym_3104.2 ⟨hX, hU, hiX⟩
  have h_step_8256 : AuxNs2909 (aux_sym_352 X' U) := aux_sym_3104.2 ⟨hX', hU, h_step_50427⟩
  show dist ((push y).Y X) ((push y).Y X') ≤ e + Λ * aux_sym_406 τ S
  rw [aux_eq_lem_14559 y X U h_step_36681, aux_eq_lem_14559 y X' U h_step_8256]
  have hf : aux_sym_34 (aux_sym_352 U X) (y.Y (aux_sym_352 X U)) := aux_lem_22965 (y.fix _ h_step_36681)
  have hf' : aux_sym_34 (aux_sym_352 U X') (y.Y (aux_sym_352 X' U)) := aux_lem_22965 (y.fix _ h_step_8256)
  rw [← AuxNs5947.aux_eq_lem_8637 (W := w.A.toAuxStruct53) hind (aux_sym_1069.aux_sym_10186 X X') hf,
    ← AuxNs5947.aux_eq_lem_8637 (W := w.A.toAuxStruct53) hind (aux_sym_1069.aux_sym_2975 X X') hf']
  refine (AuxNs5947.dist_le_lem_83 _ _ _).trans (h _ _ h_step_36681 h_step_8256 τ h_step_31128 hτ1 ?_)
  refine le_trans (AuxNs325.aux_le_lem_3747 fun o ho => ?_) hpr
  intro hx
  apply ho
  simp only [aux_sym_352, hx]

private theorem dist_le_of_nnreal_lem_79 {u u' : w.A.M.F} (t : ℝ≥0) (R : ℕ) :
    dist (aux_sym_10033.aux_decl_664 R (t • u)) (aux_sym_10033.aux_decl_664 R (t • u')) ≤ t * dist u u' + 2 := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have r1 : dist ((t • u).aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • u)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • u).aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have r2 : dist ((t • u').aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • u')) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • u').aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • u) (t • u')
  simp only [NNReal.coe_one, one_mul] at c
  rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem] at c
  have h4 := dist_triangle4 (aux_sym_10033.aux_decl_664 R (t • u)) ((t • u).aux_decl_133 (R : ℝ≥0)) ((t • u').aux_decl_133 (R : ℝ≥0))
    (aux_sym_10033.aux_decl_664 R (t • u'))
  linarith [dist_comm (aux_sym_10033.aux_decl_664 R (t • u)) ((t • u).aux_decl_133 (R : ℝ≥0))]

theorem of_nnreal_lem_179 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z : Fin k → AuxStruct302 w Γ} {S Λ e : ℝ} (h : ∀ v, AuxNs462 (z v) S Λ e) :
    AuxNs462 (aux_sym_5632 hν pt t R z) S Λ (e + 2 / t) := by
  intro X X' hX hX' τ h_step_31128 hτ1 hpr
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := aux_sym_2202.1
    rw [e1, e2] at hg
    norm_num at hg
  set E := e + Λ * aux_sym_406 τ S with hE
  have hip : ∀ v, dist (aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) (aux_sym_10033.aux_decl_664 R (t • (z v).Y X')) ≤ t * E + 2 := by
    intro v
    have h1 := dist_le_of_nnreal_lem_79 (u := (z v).Y X) (u' := (z v).Y X') t R
    have h2 : (t : ℝ) * dist ((z v).Y X) ((z v).Y X') ≤ t * E :=
      mul_le_mul_of_nonneg_left (h v X X' hX hX' τ h_step_31128 hτ1 hpr) t.2
    linarith
  have h_step_23817 := aux_sym_4249.aux_sym_10033.dist_sum_le_lem_20 (nnrealDef_29 hν t R z X) (nnrealDef_29 hν t R z X') rfl _ aux_sym_2439
  have hsum : ∑ v, dist ((nnrealDef_29 hν t R z X).z v) ((nnrealDef_29 hν t R z X').z v) ≤ k * (t * E + 2) := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  show dist (nnrealDef_80 hν pt t R z X) (nnrealDef_80 hν pt t R z X') ≤ e + 2 / t + Λ * aux_sym_406 τ S
  unfold nnrealDef_80
  rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
  have hc := aux_sym_6440.dist_le_lem_184 hm ((nnrealDef_29 hν t R z X).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((nnrealDef_29 hν t R z X').aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have aux_sym_7550 : (0 : ℝ) ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  calc ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * dist ((nnrealDef_29 hν t R z X).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728
        ((nnrealDef_29 hν t R z X').aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728
      ≤ ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * (k * (t * E + 2)) :=
        mul_le_mul_of_nonneg_left (hc.trans (h_step_23817.trans hsum)) aux_sym_7550
    _ = e + 2 / t + Λ * aux_sym_406 τ S := by
        rw [hE]
        push_cast
        field_simp
        ring

end One

section AuxNs1836

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem of_zmod_log_lem_12 (ρ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) : AuxNs462 (aux_decl_105 ρ q' y) S (2 * ρ) 0 := by
  intro X X' hX hX' τ h_step_31128 hτ1 hpr
  obtain ⟨A₁, hA, hind⟩ := aux_lem_9289 (∀ α, ZMod (q α)) (hX.1.aux_sym_352 hX'.1)
  let c : (∀ α, ZMod (q' α)) → ∀ α, ZMod (q α) := fun x α => ((x α).val : ZMod (q α))
  let B : aux_sym_1797 → ∀ α, ZMod (q α) := fun o => A₁ o + c (X o)
  have hB : AuxNs2909 B ∧ Indep B (aux_sym_352 X X') :=
    Indep.aux_sym_4519 hA hind fun p => Equiv.addRight (c p.1)
  let A₂ : aux_sym_1797 → ∀ α, ZMod (q α) := fun o => B o - c (X' o)
  have hA₂ : AuxNs2909 A₂ ∧ Indep A₂ (aux_sym_352 X X') :=
    Indep.aux_sym_4519 hB.1 hB.2 fun p => Equiv.subRight (c p.2)
  have h_step_27813 : AuxNs2909 (aux_sym_352 X A₁) :=
    aux_sym_3104.2 ⟨hX, hA, (hind.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 X X')).symm⟩
  have h_step_6595 : AuxNs2909 (aux_sym_352 X' A₂) :=
    aux_sym_3104.2 ⟨hX', hA₂.1,
      (hA₂.2.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_2975 X X')).symm⟩
  show dist ((push (zmodNnrealDef_24 ρ q' y)).Y X) ((push (zmodNnrealDef_24 ρ q' y)).Y X') ≤ 0 + 2 * ρ * aux_sym_406 τ S
  rw [aux_eq_lem_14559 _ X A₁ h_step_27813, aux_eq_lem_14559 _ X' A₂ h_step_6595]
  have hf := aux_lem_22965 ((zmodNnrealDef_24 ρ q' y).fix _ h_step_27813)
  have hf' := aux_lem_22965 ((zmodNnrealDef_24 ρ q' y).fix _ h_step_6595)
  rw [← AuxNs5947.aux_eq_lem_8637 (W := w.A.toAuxStruct53) hind (aux_sym_1069.aux_sym_10186 X X') hf,
    ← AuxNs5947.aux_eq_lem_8637 (W := w.A.toAuxStruct53) hA₂.2 (aux_sym_1069.aux_sym_2975 X X') hf']
  refine (AuxNs5947.dist_le_lem_83 _ _ _).trans ?_
  have h_step_42552 : (fun o => zmodDef_292 (A₂ o) (X' o)) = fun o => zmodDef_292 (A₁ o) (X o) := by
    funext o α
    simp only [zmodDef_292, A₂, B, c, Pi.add_apply, Pi.sub_apply, sub_add_cancel]
  show dist (y.Y (fun o => zmodDef_292 (A₁ o) (X o)) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => A₁ o)
      (y.Y (fun o => zmodDef_292 (A₂ o) (X' o)) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => A₂ o) ≤ _
  rw [h_step_42552]
  refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, zero_add, aux_sym_10020.dist_eq_of_nnreal_lem]
  have hcard : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
    simp [Fintype.card_pi, ZMod.card]
  have hrange : ∀ Z : aux_sym_1797 → ∀ α, ZMod (q α), (Set.range Z).ncard ≤ Fintype.card (∀ α, ZMod (q α)) := by
    intro Z
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have h_step_54838 : (aux_sym_297 fun o => A₁ o ≠ A₂ o) ≤ τ := by
    refine le_trans (AuxNs325.aux_le_lem_3747 fun o ho => ?_) hpr
    intro hx
    apply ho
    simp only [A₂, B, hx, add_sub_cancel_right]
  have hF := aux_sym_9833.dist_log_le_lem_18 w.A.toAuxStruct53 hA.1 hA₂.1.1 (hrange A₁) (hrange A₂) h_step_31128 hτ1 h_step_54838
  rw [hcard] at hF
  have hk := aux_le_lem_8837 (h := Real.log (∏ α, (q α : ℝ))) h_step_31128 hS
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  calc (ρ : ℝ) * dist (aux_sym_9505 w.A.toAuxStruct53 fun o => A₁ o) (aux_sym_9505 w.A.toAuxStruct53 fun o => A₂ o)
      ≤ ρ * (2 * aux_sym_406 τ (Real.log (∏ α, (q α : ℝ)))) := mul_le_mul_of_nonneg_left hF hρ
    _ ≤ ρ * (2 * aux_sym_406 τ S) := by gcongr
    _ = 0 + 2 * ρ * aux_sym_406 τ S := by ring

theorem zmod_sum_of_log_lem (ρ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) (hS' : Real.log (∏ α, (q' α : ℝ)) ≤ S)
    (hq : ∑ α, (q'' α : ℝ) / q' α ≤ 1) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => zmodDef_292 a d) (aux_decl_105 ρ q' y)
      (AuxStruct302.aux_decl_151 fun α => (AuxStruct302.aux_sym_8746 ρ : AuxStruct302 w (ZMod (q'' α))))
      (2 * ρ * aux_sym_406 (∑ α, (q'' α : ℝ) / q' α) S) :=
  MeasureZmodNs97.zmod_sum_of_log_lem_2 ρ y hS

end AuxNs1836

end AuxNs207

end aux_sym_10207
