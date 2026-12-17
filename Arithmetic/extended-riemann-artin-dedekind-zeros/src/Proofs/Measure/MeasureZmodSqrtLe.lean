module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.ZMod.ZmodNnrealFinsetEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.MeasureZmodNs24

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem card_sum_le_of_zmod_lem_4 {q : ℕ} [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, ZmodDistLogStruct2 w sc q (a x))
    (hζ : ∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) (X : aux_sym_1797 → σ → ZMod q) (hX : AuxNs2909 X) :
    aux_sym_2804 ((AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302).Y X) ^ 2 ≤
      ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hX' : AuxNs2909 fun o (x : σ) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := aux_iff_lem_1763.1 hX'
  have hreg := (aux_sym_2044 (A := w.A) hI (x := fun x => (ζ x).Y fun o => X o x)
    (y := fun x => (ζ x).Y fun o => X o x) (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)
    (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)).2.1
  have hY : (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302).Y X = aux_sym_4518 Finset.univ fun x => (ζ x).Y fun o => X o x := rfl
  rw [hY, hreg]
  have hc : (Fintype.card σ : ℝ) / sc.T = ∑ _x : σ, 1 / sc.T := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := (hζ x).aux_sym_9005 _ (hu x)
  linarith [le_abs_self (aux_sym_2804 ((ζ x).Y fun o => X o x) ^ 2 - integralNnrealFinsetDef sc.n (a x) (a x))]

theorem card_sum_le_of_nnreal_lem_7 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q]
    [NeZero q'] {a : aux_sym_4585 Φ β r → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, ZmodDistLogStruct2 w sc q (a x)) (hζ : ∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x))
    (v : AuxNs269) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q') (aux_sym_5944 : AuxNs2909 Z) :
    aux_sym_2804 ((aux_sym_9018 v q' (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z) ^ 2 ≤
      ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) + (Fintype.card (aux_sym_4585 Φ β r) : ℝ) / sc.T := by
  set S := ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) + (Fintype.card (aux_sym_4585 Φ β r) : ℝ) / sc.T
  set ρ : ℝ≥0 := (aux_sym_3513 β r : ℝ≥0)
  set Y := AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302
  have hS : 0 ≤ S := by
    have hpos : ∀ X : aux_sym_1797 → aux_sym_4585 Φ β r → ZMod q, AuxNs2909 X → 0 ≤ S := fun X hX =>
      le_trans (sq_nonneg _) (card_sum_le_of_zmod_lem_4 ζ hζ X hX)
    by_cases h : ∃ X : aux_sym_1797 → aux_sym_4585 Φ β r → ZMod q, AuxNs2909 X
    · obtain ⟨X, hX⟩ := h
      exact hpos X hX
    · have hsum : 0 ≤ ∑ x, integralNnrealFinsetDef sc.n (a x) (a x) := Finset.sum_nonneg fun x _ => by
        unfold integralNnrealFinsetDef
        refine Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
        have : (0 : ℝ) < μ := hμ
        positivity
      have hT : 0 ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) / sc.T := by
        have := sc.aux_sym_5686
        positivity
      linarith
  have hF : aux_sym_1607 (AuxStruct302.smul ρ Y) ≤ ρ * Real.sqrt S := by
    unfold aux_sym_1607
    split_ifs with h
    · change aux_sym_2804 (ρ • Y.Y h.choose) ≤ _
      rw [aux_eq_lem_14871]
      refine mul_le_mul_of_nonneg_left ?_ ρ.2
      rw [← Real.sqrt_sq (aux_sym_6881 _)]
      exact Real.sqrt_le_sqrt (card_sum_le_of_zmod_lem_4 ζ hζ _ h.choose_spec)
    · positivity
  have hE : aux_sym_2804 ((aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => q') v (2 * r : ℝ≥0) (AuxStruct302.smul ρ Y)).Y Z) ≤ ρ * Real.sqrt S := by
    rw [← aux_eq_lem_14495 _ Z aux_sym_5944]
    exact (aux_sym_86.le_of_zmod_nnreal_lem_15 _ _ _).trans hF
  have hL : aux_sym_2804 ((aux_sym_9018 v q' Y).Y Z) ≤ Real.sqrt S := by
    change aux_sym_2804 (ρ⁻¹ • _) ≤ _
    rw [aux_eq_lem_14871]
    by_cases hρ : ρ = 0
    · rw [hρ]
      simp
    · calc ((ρ⁻¹ : ℝ≥0) : ℝ) * aux_sym_2804 ((aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => q') v (2 * r : ℝ≥0) (AuxStruct302.smul ρ Y)).Y Z)
          ≤ ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ * Real.sqrt S) := mul_le_mul_of_nonneg_left hE (ρ⁻¹).2
        _ = Real.sqrt S := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc aux_sym_2804 ((aux_sym_9018 v q' Y).Y Z) ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) hL 2
    _ = S := Real.sq_sqrt hS

theorem aux_le_lem_2763 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 6 ^ 2 := by
  have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h0 : (0 : ℝ) ≤ sc.T := by linarith
  unfold aux_sym_7357.aux_decl_302
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem nnreal_card_le_lem : ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q aux_sym_4692 : ℕ} [NeZero q] [NeZero aux_sym_4692] {a : aux_sym_4585 Φ β r → ℕ → ℝ → ℝ≥0},
    aux_sym_7357.auxDef_12108 sc → (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q (a x), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) →
      ∀ (v : AuxNs269) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692), AuxNs2909 Z →
        aux_sym_2804 ((aux_sym_9018 v aux_sym_4692 (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)).Y Z) ^ 2 ≤
          ∑ x, aux_sym_9833.integralNnrealFinsetDef sc.n (a x) (a x) + C * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by
  refine ⟨1, ?_⟩
  intro w sc β r Φ _ _ q aux_sym_4692 _ _ a hT _ ζ hζ v Z aux_sym_5944
  have h := card_sum_le_of_nnreal_lem_7 ζ hζ v Z aux_sym_5944
  have hc : (0 : ℝ) ≤ (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := Nat.cast_nonneg _
  have he : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) / sc.T ≤ 1 * aux_sym_7357.aux_decl_302 sc 6 ^ 2 * (Fintype.card (aux_sym_4585 Φ β r) : ℝ) := by
    rw [div_eq_mul_one_div, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (aux_le_lem_2763 hT) hc
  linarith

end aux_sym_10207.AuxNs200.AuxNs6849.MeasureZmodNs24
