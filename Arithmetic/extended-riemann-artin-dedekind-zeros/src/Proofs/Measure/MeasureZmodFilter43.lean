module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Topology.ZmodFilterFinset
public import Proofs.Measure.MeasureAlgHomZmodLe
public import Proofs.Measure.MeasureZmodFilterEqZero3
public import Proofs.Measure.MeasureZmodFilter27
public import Proofs.Measure.MeasureZmodFilter26
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Matrix.MatrixDetAlgHomEq4
public import Proofs.Measure.MeasureGaloisNumberFieldEq68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem aux_lem_3765 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : AuxNs3837 K Q) (hK : K' ≤ K) :
    AuxNs3837 K' Q := by
  intro i
  refine le_trans ?_ (h i)
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem aux_le_lem_8430 {sc : AuxStruct286} (hT : (100 : ℝ) ^ 27 ≤ sc.T) : 45 * aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 3 := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) = 100 ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (42 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) := by rw [h1] at h2; linarith
  unfold aux_sym_7357.aux_decl_302
  have e2 : -((1 / 3 : ℝ) ^ 3) = -((1 / 3 : ℝ) ^ 2) + 2 / 27 := by norm_num
  rw [e2, Real.rpow_add aux_sym_4786]
  have h4 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 2)) := by positivity
  nlinarith

open Classical in
theorem zmod_dist_le_lem_5 : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], AuxNs3837 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AuxNs3805 sc (Q i) a) (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q), AuxNs2909 B →
      sc.ω.AuxNs6603 (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)),
        AuxNs1163 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.auxDef_6224 P ((nnrealDef_221 ϖ R fun v => nnrealDef_22 (κ := κ) J v).Y B))
          ((w.core P).aux_decl_62 (ϖ⁻¹ • aux_sym_312 (P : ℕ) (zmodFinsetDef_21 P) (fun x => (ϖ * aux_sym_4323 (aux_sym_115 (zmodDef_246 P x))) •
            aux_sym_4518 Finset.univ fun k : Fin κ =>
              zmodDef_159 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (aux_sym_115 (zmodDef_246 P x))) (AuxNs269.aux_sym_205 P (some 0)))) ≤ aux_sym_7357.aux_decl_302 sc 3 := by
  obtain ⟨aux_sym_10311, hA⟩ := MeasureZmodNs74.zmod_dist_eq_zero_lem
  obtain ⟨aux_sym_519, hB⟩ := MeasureAlgHomNs.zmod_dist_eq_zero_lem_2
  obtain ⟨aux_sym_6769, hC⟩ := MeasureZmodNs.nnreal_le_lem_88
  obtain ⟨aux_sym_10316, h_step_21353⟩ := MeasureZmodNs69.log_nnreal_le_lem_46
  refine ⟨0, max (max aux_sym_10311 aux_sym_519) (max (max aux_sym_6769 aux_sym_10316) 30), ?_⟩
  intro w sc g h_step_31412 Θ hΘ h_step_41210 κ m hm1 h_step_22233 h_step_14765 ϖ R h_step_3930 h_step_14753 h_step_11696 h_step_50127 Q _ h_step_24271 aux_sym_5417 a J B h_step_53770
  have h_step_54585 : aux_sym_10311 ≤ max (max aux_sym_10311 aux_sym_519) (max (max aux_sym_6769 aux_sym_10316) 30) := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_step_30259 : aux_sym_519 ≤ max (max aux_sym_10311 aux_sym_519) (max (max aux_sym_6769 aux_sym_10316) 30) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_step_43568 : aux_sym_6769 ≤ max (max aux_sym_10311 aux_sym_519) (max (max aux_sym_6769 aux_sym_10316) 30) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have h_step_36264 : aux_sym_10316 ≤ max (max aux_sym_10311 aux_sym_519) (max (max aux_sym_6769 aux_sym_10316) 30) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have h_step_5857 : 30 ≤ max (max aux_sym_10311 aux_sym_519) (max (max aux_sym_6769 aux_sym_10316) 30) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have h_step_2671 : ∀ c' ≤ max (max aux_sym_10311 aux_sym_519) (max (max aux_sym_6769 aux_sym_10316) 30), Θ ^ c' ≤ sc.T := fun c' h =>
    (pow_le_pow_right₀ h_step_36657 h).trans h_step_41210
  have hβ : sc.T ^ (max (max aux_sym_10311 aux_sym_519) (max (max aux_sym_6769 aux_sym_10316) 30)) ≤ g.β := h_step_31412.aux_sym_7415.2.2.2.1
  have h_step_17974 : 1 ≤ g.β * sc.T := by
    have h1 : 1 ≤ sc.T ^ (max (max aux_sym_10311 aux_sym_519) (max (max aux_sym_6769 aux_sym_10316) 30)) := one_le_pow₀ (by linarith)
    nlinarith
  have h_step_23542 : ∀ c' ≤ max (max aux_sym_10311 aux_sym_519) (max (max aux_sym_6769 aux_sym_10316) 30), AuxNs3837 ((g.β * sc.T) ^ c') Q := fun c' h =>
    aux_lem_3765 h_step_24271 (pow_le_pow_right₀ h_step_17974 h)
  have h_step_20368 := hA w sc g (h_step_31412.mono h_step_54585) Θ hΘ (h_step_2671 aux_sym_10311 h_step_54585) κ m hm1 h_step_22233 h_step_14765 Q (h_step_23542 aux_sym_10311 h_step_54585) aux_sym_5417 a J B h_step_53770
  have h_step_45179 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_2075 : aux_sym_7357.aux_decl_302 sc 2 ≤ 1 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_step_21762 := hB w sc g (h_step_31412.mono h_step_30259) ϖ R h_step_3930 h_step_14753 h_step_11696 h_step_50127
    (fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (nnrealDef_22 (κ := κ) J (aux_sym_1160 i))) h_step_45179 h_step_2075
    (fun i => hC w sc g (h_step_31412.mono h_step_43568) Θ hΘ (h_step_2671 aux_sym_6769 h_step_43568) κ m hm1 h_step_22233 h_step_14765 ϖ R h_step_3930 h_step_11696 Q a J (aux_sym_1160 i))
    (fun i => h_step_21353 w sc g (h_step_31412.mono h_step_36264) Θ hΘ (h_step_2671 aux_sym_10316 h_step_36264) κ m hm1 h_step_22233 h_step_14765 ϖ R h_step_3930 h_step_14753 h_step_11696 h_step_50127 Q
      (h_step_23542 aux_sym_10316 h_step_36264) aux_sym_5417 a J (aux_sym_1160 i)) le_rfl B h_step_53770
  have h_step_53749 : (100 : ℝ) ^ 27 ≤ sc.T :=
    le_trans (pow_le_pow_left₀ (by norm_num) hΘ 27) (h_step_2671 27 (by omega))
  refine AuxNs26.AuxNs6603.mono _ (AuxNs26.AuxNs6603.aux_decl_400 _ h_step_20368 h_step_21762) (by norm_num) fun P _ hP => ?_
  obtain ⟨hL, hC'⟩ := hP
  intro h7 E hE
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have aux_sym_8036 : ∀ k : ℕ, 0 < k → k < (P : ℕ) → ((k : ℕ) : (ZMod (P : ℕ))) ≠ 0 := fun k hk aux_sym_10693 h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have h_step_42554 : (1 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast aux_sym_8036 1 (by norm_num) (by omega)
  have h_step_41701 : (2 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast aux_sym_8036 2 (by norm_num) (by omega)
  have h21 : (2 : (ZMod (P : ℕ))) ≠ 1 := fun h => h_step_42554 (by linear_combination h)
  have h_step_25923 : (-2 : (ZMod (P : ℕ))) ≠ -1 := fun h => h_step_42554 (by linear_combination -h)
  let aux_sym_3409 : AuxNs269 → (w.core P).W'.M.F := fun v => aux_sym_4518 Finset.univ fun k : Fin κ =>
    zmodDef_159 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) v
  let y : Fin 3 → (w.core P).W'.M.F := fun i => aux_sym_4323 (aux_sym_1160 i) • aux_sym_3409 (aux_sym_1160 i)
  let aux_sym_2361 : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun x => (ϖ * aux_sym_4323 (aux_sym_115 (zmodDef_246 (P : ℕ) x))) • aux_sym_3409 (aux_sym_115 (zmodDef_246 (P : ℕ) x))
  let z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun u =>
    if u = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 0 else if u = ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 1 else ϖ • y 2
  have hbase : ∀ i : Fin 3, aux_sym_1160 i = aux_sym_115 (![2, 1, 0] i) := by
    intro i
    fin_cases i <;> rfl
  have h_step_19795 : ∀ v : AuxNs269, (aux_sym_4323 v : ℝ) ≤ 4 := by
    intro v
    cases v <;> norm_num [aux_sym_4323]
  have hy0 : ∀ i, (y i).aux_sym_181 = 0 := by
    intro i
    show (aux_sym_4323 (aux_sym_1160 i) • aux_sym_3409 (aux_sym_1160 i)).aux_sym_181 = 0
    rw [aux_sym_6440.aux_sym_1080, hbase i,
      show (aux_sym_3409 (aux_sym_115 (![2, 1, 0] i))).aux_sym_181 = 0 from (hL h7 E hE (![2, 1, 0] i)).2, mul_zero]
  have h_step_18726 : z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 0 := by simp [z']
  have aux_sym_10234 : z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 1 := by simp [z', h_step_42554]
  have hz2 : z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 2 := by simp [z', h_step_41701, h21]
  have hc := hC' h7 y z' hy0 h_step_18726 aux_sym_10234 hz2
  have h_step_16328 : zmodDef_246 (P : ℕ) ((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 0 := by simp [zmodDef_246, aux_sym_115, AuxNs269.aux_sym_205]
  have h_step_5206 : zmodDef_246 (P : ℕ) ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 1 := by simp [zmodDef_246, aux_sym_115, AuxNs269.aux_sym_205, h_step_25923]
  have h_step_50601 : zmodDef_246 (P : ℕ) OnePoint.infty = 2 := by simp [zmodDef_246, aux_sym_115, AuxNs269.aux_sym_205]
  have h_step_6322 := aux_sym_10207.aux_sym_86.zmod_lem_157 (P : ℕ) hP2 aux_sym_2361 z'
    (by rw [hz2]; simp only [aux_sym_2361, h_step_16328, y, mul_smul]; rfl)
    (by rw [aux_sym_10234]; simp only [aux_sym_2361, h_step_5206, y, mul_smul]; rfl)
    (by rw [h_step_18726]; simp only [aux_sym_2361, h_step_50601, y, mul_smul]; rfl)
  have aux_sym_4271 : zmodFinsetDef_21 (P : ℕ) = {((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), OnePoint.infty} := by
    ext x
    simp only [zmodFinsetDef_21, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      fin_cases v <;> simp [aux_sym_115, AuxNs269.aux_sym_205]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [aux_sym_115, AuxNs269.aux_sym_205]⟩
      · exact ⟨1, by simp [aux_sym_115, AuxNs269.aux_sym_205]⟩
      · exact ⟨2, by simp [aux_sym_115, AuxNs269.aux_sym_205]⟩
  have h_step_5552 : AuxNs269.aux_sym_205 (P : ℕ) (some 0) = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) := by simp [AuxNs269.aux_sym_205]
  have h_step_47700 : (ϖ : ℝ≥0) ≠ 0 := by
    intro h
    have : (ϖ : ℝ) = 0 := by rw [h]; rfl
    linarith
  have hinv : ϖ⁻¹ = (3 : ℝ≥0) * (3 * ϖ)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  show dist (w.A.auxDef_6224 P ((3 : ℝ≥0) • (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R
      fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (nnrealDef_22 (κ := κ) J (aux_sym_1160 i))).Y B))
    ((w.core P).aux_decl_62 (ϖ⁻¹ • aux_sym_312 (P : ℕ) (zmodFinsetDef_21 (P : ℕ)) aux_sym_2361 (AuxNs269.aux_sym_205 (P : ℕ) (some 0)))) ≤ aux_sym_7357.aux_decl_302 sc 3
  rw [aux_sym_4271, h_step_5552, ← h_step_6322, hinv, mul_smul, Core.eq_of_nnreal_lem_250, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10207.AuxNs214.AuxNs6437.dist_eq_lem_125]
  have aux_sym_9320 : ∀ i : Fin 3, dist (w.A.auxDef_6224 P ((AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (nnrealDef_22 (κ := κ) J (aux_sym_1160 i))).Y B))
      ((w.core P).aux_decl_62 (y i)) ≤ 4 * aux_sym_7357.aux_decl_302 sc 2 := by
    intro i
    show dist (w.A.auxDef_6224 P (aux_sym_4323 (aux_sym_1160 i) • (nnrealDef_22 (κ := κ) J (aux_sym_1160 i)).Y B))
      ((w.core P).aux_decl_62 (aux_sym_4323 (aux_sym_1160 i) • aux_sym_3409 (aux_sym_1160 i))) ≤ 4 * aux_sym_7357.aux_decl_302 sc 2
    rw [aux_sym_279.eq_of_nnreal_lem_449, Core.eq_of_nnreal_lem_250, aux_sym_10207.AuxNs214.AuxNs6437.dist_eq_lem_125, hbase i]
    have h := (hL h7 E hE (![2, 1, 0] i)).1
    exact mul_le_mul (h_step_19795 _) h dist_nonneg (by norm_num)
  rw [Fin.sum_univ_three] at hc
  have h_step_48463 := aux_le_lem_8430 h_step_53749
  have h_step_17229 := aux_sym_9320 0
  have aux_sym_2961 := aux_sym_9320 1
  have aux_sym_7560 := aux_sym_9320 2
  push_cast
  linarith

end aux_sym_10207.Filter
