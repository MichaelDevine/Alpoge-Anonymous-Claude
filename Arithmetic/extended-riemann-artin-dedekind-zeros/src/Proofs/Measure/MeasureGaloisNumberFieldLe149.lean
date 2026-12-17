module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs2
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.NumberField.NumberFieldZmodFinset
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Galois.GaloisNumberFieldDistLe13
public import Proofs.Measure.MeasureGaloisNumberFieldLe130

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1752.AuxNs2671
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_9827 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (F : ℕ → AuxNs3964.AuxNs2220 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r F → ∀ h_step_46396 : ℕ, cF ≤ h_step_46396 → ∀ (K : AlgHomStruct3 E m r F h_step_46396) (j : Fin 2),
      aux_sym_10827 m (E.aux_sym_205 (F r)) (E.aux_sym_205 (F r)) - (E.Z ^ k)⁻¹ / 3 ≤ aux_sym_6129 (E.S.aux_sym_27 (finsetDef_392 E.ℛ K.G K.C.aux_sym_8338)) (E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0) (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω))) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm h_step_38147 hmn hr h_step_25315 hF h_step_46396 _ K j
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := by linarith
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hcR : k + 8 ≤ E.aux_sym_2847 := hE.1
  have hc1 : 1 ≤ E.aux_sym_2847 := by omega
  have aux_sym_514 : 2 ≤ E.aux_sym_2847 := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have h_step_28864 : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ aux_sym_1266 (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.aux_sym_7415.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hE.1))
  have hn : K.G.n = r := K.n_eq
  have aux_sym_1930 : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have h_step_3006 : K.C.aux_sym_8338 (K.G.n - 0) = E.aux_sym_205 (F r) := by
    rw [Nat.sub_zero, K.fld_2869 K.G.n le_rfl, hn]
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (E.aux_sym_205 (F r)) := by
    rw [← K.fld_2869 r hrn]; exact K.aux_sym_939 r hrn
  have h_step_44009 : aux_sym_7570 E.w E.sc m (K.G.M 0) := (K.adm 0 aux_sym_1930).2
  have h_step_23455 : AuxNs2909 (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) :=
    aux_sym_9833.Field.AuxNs6046.aux_lem_26744 K.G (Nat.zero_le _)
  set aux_sym_3129 := E.ℛ.aux_sym_3555 (E.aux_sym_205 (F r)) (K.G.M 0) (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω)) with hy0
  set f : ℕ → E.w.W.M.F := fun i => E.ℛ.aux_sym_3555 (K.C.aux_sym_8338 (K.G.n - i)) (K.G.M i)
    (fun o => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M i) (K.G.aux_sym_7269 i o)) with hf
  have h_step_23599 : aux_sym_6129 (finsetDef_392 E.ℛ K.G K.C.aux_sym_8338) aux_sym_3129 ≤
      aux_sym_6129 (E.S.aux_sym_27 (finsetDef_392 E.ℛ K.G K.C.aux_sym_8338)) (E.aux_sym_74 (E.aux_sym_205 (F r)) (K.G.M 0)
        (fun ω => zmodDef_268 (E.w.aux_decl_33 1) (K.G.M 0) (K.G.aux_sym_7269 0 ω))) := by
    simp only [AuxNs3964.aux_sym_74]
    exact aux_sym_10207.AuxNs3964.AuxNs6675.aux_le_lem_9866 E.S _ _
  have aux_sym_903 : ∑ i ∈ Finset.range K.G.n, aux_sym_6129 (f i) aux_sym_3129 ≤ aux_sym_6129 (finsetDef_392 E.ℛ K.G K.C.aux_sym_8338) aux_sym_3129 :=
    aux_sym_10207.AuxNs3964.AuxNs3013.sum_le_of_finset_lem_114 _ _ _
  have aux_sym_706 : aux_sym_10827 m (E.aux_sym_205 (F r)) (E.aux_sym_205 (F r)) - E.sc.e * E.sc.T ^ 2 ≤ aux_sym_6129 (f 0) aux_sym_3129 := by
    have h := aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ hc1 aux_sym_514 aux_sym_7163 aux_sym_7163 h_step_44009 h_step_23455
    have h_step_14599 : f 0 = aux_sym_3129 := by simp only [hf, hy0, h_step_3006]
    rw [h_step_14599]
    linarith [(abs_le.1 h).1]
  have h_step_40333 : ∀ i ∈ Finset.range (K.G.n - 1), -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 (f (i + 1)) aux_sym_3129 := by
    intro i hi
    have hi' : i + 1 < K.G.n := by have := Finset.mem_range.1 hi; omega
    exact aux_sym_10207.AuxNs205.aux_le_lem_4226 E.ℛ hc1 (K.aux_sym_939 _ (Nat.sub_le _ _)) aux_sym_7163 (K.adm (i + 1) hi').2 h_step_44009
      (aux_sym_9833.Field.AuxNs6046.aux_lem_26744 K.G hi'.le) h_step_23455
  have hsum : aux_sym_10827 m (E.aux_sym_205 (F r)) (E.aux_sym_205 (F r)) - K.G.n * (E.sc.e * E.sc.T ^ 2) ≤
      ∑ i ∈ Finset.range K.G.n, aux_sym_6129 (f i) aux_sym_3129 := by
    obtain ⟨n', hn'⟩ : ∃ n', K.G.n = n' + 1 := ⟨K.G.n - 1, by omega⟩
    have h_step_11121 := h_step_40333
    rw [hn'] at h_step_11121 ⊢
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel] at h_step_11121
    have hs := Finset.sum_le_sum h_step_11121
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    push_cast
    nlinarith [aux_sym_706]
  set t := E.sc.T with ht
  have h_step_19514 : (r : ℝ) ≤ t ^ 3 := h_step_25315.trans (pow_le_pow_left₀ (by linarith) h_step_28864 3)
  have he0 : 0 ≤ E.sc.e := E.sc.aux_sym_1729.le
  have h_step_19785 : (K.G.n : ℝ) * (E.sc.e * t ^ 2) ≤ (E.Z ^ k)⁻¹ / 3 := by
    rw [hn]
    have h_step_45489 : 3 * E.Z ^ k ≤ t ^ (k + 3) := by
      have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) h_step_28864 k
      have h2 : (3 : ℝ) ≤ t ^ 3 := le_trans (by norm_num) (le_trans E.sc.aux_sym_5686 (le_self_pow₀ aux_sym_9572 (by norm_num)))
      rw [pow_add]
      nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
    have hz : 0 < E.Z ^ k := by positivity
    have h3 : (r : ℝ) * (E.sc.e * t ^ 2) ≤ t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) :=
      mul_le_mul h_step_19514 (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
    have h4 : t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) = (t ^ (k + 3))⁻¹ := by
      rw [show k + 8 = (k + 3) + 5 by ring, pow_add]
      field_simp
    rw [h4] at h3
    refine h3.trans ?_
    rw [inv_le_comm₀ (by positivity) (by positivity), show ((E.Z ^ k)⁻¹ / 3)⁻¹ = 3 * E.Z ^ k by
      field_simp]
    exact h_step_45489
  linarith [h_step_23599, aux_sym_903, hsum, h_step_19785]

end aux_sym_10207.AuxNs1752.AuxNs2671

end
