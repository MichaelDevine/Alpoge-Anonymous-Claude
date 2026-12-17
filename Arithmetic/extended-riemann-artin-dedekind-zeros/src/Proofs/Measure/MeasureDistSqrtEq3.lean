module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureNnrealProdEq
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Topology.TendstoNhdsFilterMem3
public import Proofs.Measure.MeasureFilterDistEq10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs2771

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

namespace MeasureDistNs11

theorem dist_eq_lem_134 (g : auxDef_4947) (x y : w.A.M.F) : dist (g • x) (g • y) = dist x y := by
  have hn : ∀ z : w.A.M.F, aux_sym_2804 (g • z) ^ 2 = aux_sym_2804 z ^ 2 := fun z => by
    rw [← aux_sym_2604, ← aux_sym_2604, aux_sym_5245]
  have hsq : dist (g • x) (g • y) ^ 2 = dist x y ^ 2 := by
    rw [aux_sym_10020.dist_lem, aux_sym_10020.dist_lem, hn, hn, aux_sym_5245]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h

theorem dist_eq_lem_73 {Γ : Type} [Fintype Γ] (y y' : AuxStruct302 w Γ) (X X' : aux_sym_1797 → Γ) (hX : AuxNs2909 X) (hX' : AuxNs2909 X') :
    dist (y.Y X) (y'.Y X) = dist (y.Y X') (y'.Y X') := by
  obtain ⟨g, hg⟩ := AuxNs4126.aux_lem_17624 hX hX'
  rw [← hg, ← y.eqv g X hX, ← y'.eqv g X hX, dist_eq_lem_134]

theorem aux_eq_lem_9321 {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

theorem nnreal_eq_lem_36 (x : w.A.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

end MeasureDistNs11

open MeasureDistNs11 in
theorem dist_le_lem_379 {Θ Φ : Type} [Fintype Θ] [Fintype Φ] {y₁ y₂ h_step_11537 y₂' : AuxStruct302 w (Θ × Φ)} {ε s : ℝ}
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (h₁ : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd y₁) h_step_11537 ε)
    (h₂ : aux_sym_7087 (aux_sym_314 1 Prod.fst Prod.snd y₂) y₂' ε) {Y : aux_sym_1797 → Θ × Φ} (hY : AuxNs2909 Y)
    (hd : dist (y₁.Y Y) (y₂.Y Y) ^ 2 ≤ dist (h_step_11537.Y Y) (y₂'.Y Y) ^ 2 + s) :
    dist ((aux_sym_314 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y) ((add h_step_11537 y₂').Y Y) ^ 2 ≤
      s + 4 * ε * √(dist (h_step_11537.Y Y) (y₂'.Y Y) ^ 2 + s) + 4 * ε ^ 2 := by
  set D := dist (y₁.Y Y) (y₂.Y Y) with hD
  set D' := dist (h_step_11537.Y Y) (y₂'.Y Y) with hD'
  set m : AuxStruct302 w (Θ × Φ) := (add y₁ y₂).smul (1 / 2) with hm
  have hmid : ∀ X : aux_sym_1797 → Θ × Φ, m.Y X = aux_sym_4249.AuxNs355.mid (y₁.Y X) (y₂.Y X) := fun X => by
    rw [aux_sym_10020.nnreal_eq_lem_27]
    rfl
  have h_step_3285 : aux_sym_7087 m y₁ (D / 2) := fun X hX => by
    rw [hmid, dist_comm]
    unfold aux_sym_4249.AuxNs355.mid
    rw [aux_sym_4249.AuxNs355.AuxNs2922.dist_eq_lem_81 _ _ aux_sym_4249.AuxNs355.AuxNs2922.aux_lem_11376, dist_eq_lem_73 y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  have h_step_34962 : aux_sym_7087 m y₂ (D / 2) := fun X hX => by
    rw [hmid]
    unfold aux_sym_4249.AuxNs355.mid
    rw [aux_sym_4249.AuxNs355.AuxNs2922.dist_eq_lem_7 _ _ aux_sym_4249.AuxNs355.AuxNs2922.aux_lem_11376, dist_eq_lem_73 y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  set p := (aux_sym_314 1 Prod.fst Prod.snd m).Y Y with hp
  have ha : dist p (h_step_11537.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (aux_sym_7087.aux_sym_314 1 Prod.fst Prod.snd h_step_3285 Y hY) (h₁ Y hY))
  have hb : dist p (y₂'.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (aux_sym_7087.aux_sym_314 1 Prod.fst Prod.snd h_step_34962 Y hY) (h₂ Y hY))
  have aux_sym_7077 := aux_sym_4249.AuxNs355.AuxNs2922.dist_le_lem_113 (h_step_11537.Y Y) (y₂'.Y Y) p
  have hD0 : 0 ≤ D := dist_nonneg
  have hDs : D ≤ √(D' ^ 2 + s) := Real.le_sqrt_of_sq_le hd
  have aux_sym_9871 : m.smul 2 = add y₁ y₂ := aux_eq_lem_9321 (funext fun X => nnreal_eq_lem_36 _)
  have hleft : (aux_sym_314 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y = (2 : ℝ≥0) • p := by
    rw [← aux_sym_9871, hp, ← eq_of_nnreal_lem_332 1 2 (by norm_num) Prod.fst Prod.snd m Y hY, mul_one]
  have hright : (add h_step_11537 y₂').Y Y = (2 : ℝ≥0) • aux_sym_4249.AuxNs355.mid (h_step_11537.Y Y) (y₂'.Y Y) := by
    rw [aux_sym_10020.nnreal_eq_lem_27, nnreal_eq_lem_36]
    rfl
  rw [hleft, hright, aux_sym_10020.dist_eq_of_nnreal_lem]
  have ha0 : 0 ≤ dist p (h_step_11537.Y Y) := dist_nonneg
  have aux_sym_989 : 0 ≤ dist p (y₂'.Y Y) := dist_nonneg
  have hsa : dist p (h_step_11537.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have aux_sym_8090 : dist p (y₂'.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ aux_sym_989 hb 2
  have h_step_15857 : ε * D ≤ ε * √(D' ^ 2 + s) := mul_le_mul_of_nonneg_left hDs hε
  push_cast
  nlinarith [aux_sym_7077, hsa, aux_sym_8090, hd, h_step_15857]

end aux_sym_10207.aux_sym_7357.AuxNs2771
