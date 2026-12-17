module

public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistNnrealLe10
import Proofs.Measure.MeasureMatrixDetEq10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1306

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open AuxNs207 MeasureMatrixNs26

variable {w : aux_sym_9833.AuxNs1686}

theorem card_of_nnreal_lem_4 {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_step_10213 : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, AuxStruct302 w (Γ' α)) {o : ℝ} (hz : ∀ v α, AuxNs5581 (z v α) (R' / t) o) :
    aux_sym_7087 (aux_sym_5632 hν pt t R fun v => AuxStruct302.aux_decl_151 (z v)) (AuxStruct302.aux_decl_151 fun α => aux_sym_5632 hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) := by
  intro X hX
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := aux_sym_2202.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  have h_step_6166 : ∀ α, AuxNs2909 fun o => X o α := fun α =>
    aux_lem_24513 AuxNs207.aux_lem_22755 _ (aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.piSplitAt α Γ')) X hX)
  choose u hu hud using fun v α => hz v α (fun o => X o α) (h_step_6166 α)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
  set n : ℕ := Fintype.card σ with hn
  set a : Fin k → σ → w.A.M.F := fun v α => (z v α).Y fun o => X o α with ha
  set aux_sym_5829 : Fin k → σ → w.A.M.F := fun v α => aux_sym_10033.aux_decl_664 R' (t • a v α) with h_step_17
  have aux_sym_9320 : ∀ v α, aux_sym_10033.AuxNs2652 (aux_sym_5829 v α) R' := fun v α => aux_sym_10033.aux_lem_6400 R' _
  have hfix : ∀ v α, aux_sym_34 (fun o => X o α) (aux_sym_5829 v α) := fun v α =>
    aux_lem_24703 (of_nnreal_lem_70 ((z v α).fix _ (h_step_6166 α)) t) R'
  set F : σ → w.A.M.F := fun α => (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v))
    (aux_lem_11125 hν) (fun v => aux_sym_5829 v α) R' (fun v => aux_sym_9320 v α)).aux_sym_228.aux_sym_347 q with hF
  set aux_sym_8582 := nnrealDef_29 hν t R (fun v => AuxStruct302.aux_decl_151 (z v)) X with hDL
  have hlen : (Finset.univ : Finset σ).toList.length = n := by rw [Finset.length_toList, Finset.card_univ]
  have hS : ∀ v, aux_sym_10033.AuxNs2652 (((Finset.univ : Finset σ).toList.map (aux_sym_5829 v)).foldr (· ⊞₂ ·) 0)
      ((Finset.univ : Finset σ).toList.length * R') := fun v => of_list_lem_12 _ (aux_sym_9320 v)
  set aux_sym_6401 := matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
    (fun v => ((Finset.univ : Finset σ).toList.map (aux_sym_5829 v)).foldr (· ⊞₂ ·) 0)
    ((Finset.univ : Finset σ).toList.length * R') hS with h_step_48966
  have h_step_55395 : aux_sym_8582.g = aux_sym_6401.g := by rw [hDL, h_step_48966]; rfl
  have h_step_45742 : ∀ v, aux_sym_8582.z v = aux_sym_10033.aux_decl_664 R (t • aux_sym_4518 Finset.univ (a v)) := fun v => by rw [hDL]; rfl
  have h_step_3067 : ∀ v, aux_sym_6401.z v = aux_sym_4518 Finset.univ (aux_sym_5829 v) := fun v => by rw [h_step_48966]; rfl
  have c1 : dist (aux_sym_8582.aux_sym_228.aux_sym_347 q) (aux_sym_6401.aux_sym_228.aux_sym_347 q) ≤ k * (n * (2 * (t * o) + 3)) := by
    refine (aux_sym_10033.dist_sum_le_lem_20 aux_sym_8582 aux_sym_6401 h_step_55395 q aux_sym_2439).trans ?_
    calc _ ≤ ∑ _v : Fin k, ((n : ℝ) * (2 * (t * o) + 3)) := Finset.sum_le_sum fun v _ => by
          rw [h_step_45742, h_step_3067]
          have h_step_14898 : (Finset.univ : Finset σ).card * R' ≤ R := by rw [Finset.card_univ]; exact h_step_10213
          have := dist_card_le_of_nnreal_lem_5 (R := R) (R' := R') (Finset.univ : Finset σ) ht h_step_14898
            (u := u v) (a := a v) (fun α => hu v α) (fun α => hud v α)
          rw [Finset.card_univ] at this
          exact this
      _ = k * (n * (2 * (t * o) + 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c2 : dist (aux_sym_6401.aux_sym_228.aux_sym_347 q) (aux_sym_4518 Finset.univ F) ≤ 10 * k * n := by
    have := dist_le_of_list_lem_2 hν aux_sym_2202 hX aux_sym_9320 hfix (Finset.univ : Finset σ).toList (Finset.nodup_toList _)
      ((Finset.univ : Finset σ).toList.length * R') hS
    refine this.trans (le_of_eq ?_)
    rw [hlen]
  have hY : (aux_sym_5632 hν pt t R fun v => AuxStruct302.aux_decl_151 (z v)).Y X = ((k : ℝ≥0) * t)⁻¹ • (aux_sym_8582.aux_sym_228.aux_sym_347 q).aux_sym_2728 := rfl
  have hY' : (AuxStruct302.aux_decl_151 fun α => aux_sym_5632 hν pt t R' fun v => z v α).Y X =
      aux_sym_4518 Finset.univ fun α => ((k : ℝ≥0) * t)⁻¹ • (F α).aux_sym_2728 := rfl
  rw [hY, hY', ← aux_sym_670, ← eq_of_finset_lem_275, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_10146 := aux_sym_6440.dist_le_lem_184 hm (aux_sym_8582.aux_sym_228.aux_sym_347 q) (aux_sym_4518 Finset.univ F)
  have h_step_32563 : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [h_step_32563]
  have aux_sym_7550 : (0 : ℝ) < k * t := mul_pos aux_sym_6142 aux_sym_9449
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (n * (2 * (t * o) + 3)) + 10 * k * n) :=
        mul_le_mul_of_nonneg_left (aux_sym_10146.trans ((dist_triangle _ _ _).trans (add_le_add c1 c2)))
          (inv_nonneg.mpr aux_sym_7550.le)
    _ = (2 * o + 13 / t) * n := by field_simp; ring
    _ ≤ (2 * o + 22 / t) * n := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
        have : (13 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) aux_sym_9449.le
        linarith

end aux_sym_10207.AuxNs1306
