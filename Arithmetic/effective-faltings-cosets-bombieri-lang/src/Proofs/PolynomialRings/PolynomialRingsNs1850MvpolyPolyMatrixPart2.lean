module
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
public import Proofs.PolynomialRings.PolynomialRingsNs1850MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

private def mvpolyPolyMatrixDef_130 {ι : Type} (T : Finset ι) (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) :
    Matrix {i : ι // i ∉ T} {i : ι // i ∉ T} (MvPolynomial ι ℤ) :=
  fun i j => pderiv (j : ι) (mvpoly_poly_fld_6 i)

private def mvpolyPolyMvpolyDef_284 {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (t : T) (j : ι) : MvPolynomial ι ℤ :=
  if hj : j ∈ T then (if j = (t : ι) then (mvpolyPolyMatrixDef_130 T mvpoly_poly_fld_6).det else 0)
  else ∑ i, (mvpolyPolyMatrixDef_130 T mvpoly_poly_fld_6).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (mvpoly_poly_fld_6 i)

private theorem card_prop_of_mvpoly_poly_lem_20 {σ n : Type} [Fintype n] [DecidableEq n] {g : ℕ}
    (M : Matrix n n (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded2 g (M i j)) (i j : n) :
    Bounded2 (Fintype.card n * (g + Fintype.card n)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  apply Bounded2.det
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
    · exact mvpoly_poly_le_lem_90 g
  · exact h a b

theorem mvpoly_poly_exists_lem_266 {ι F : Type} [Fintype ι] [Field F]
    (T : Finset ι) (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (m : ℕ)
    (hm : ∀ i ∉ T, Bounded2 m (mvpoly_poly_fld_6 i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → MvPowerSeries T F)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) :
    ∃ (abelianHeightsDef_396 : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ), Bounded2 (4 * (m + 1) ^ 2) abelianHeightsDef_396 ∧
      (∀ t j, Bounded2 (4 * (m + 1) ^ 2) (N t j)) ∧ aeval x abelianHeightsDef_396 ≠ 0 ∧
      ∀ t j, aeval w abelianHeightsDef_396 * MvPowerSeries.pderiv t (w j) = aeval w (N t j) := by
  classical
  set k := Fintype.card {i : ι // i ∉ T}
  have hk : k ≤ m := (Fintype.card_subtype_le _).trans hcard
  have hnum : k * (2 * m + k) + 2 * m + k ≤ 4 * (m + 1) ^ 2 := by
    have := Nat.mul_le_mul hk (Nat.add_le_add_left hk (2 * m))
    nlinarith
  have matrix_eq_zero_lem_168 : ∀ i j, Bounded2 (2 * m) (mvpolyPolyMatrixDef_130 T mvpoly_poly_fld_6 i j) :=
    fun i j => Bounded2.mvpoly_poly_eq_of_computable_lem _ (hm i i.2)
  have diff_det_eq_of_matrix_lem_6 : Bounded2 (k * (2 * m + k)) (mvpolyPolyMatrixDef_130 T mvpoly_poly_fld_6).det := Bounded2.det _ matrix_eq_zero_lem_168
  refine ⟨(mvpolyPolyMatrixDef_130 T mvpoly_poly_fld_6).det, mvpolyPolyMvpolyDef_284 T mvpoly_poly_fld_6, Bounded2.mono (by omega) diff_det_eq_of_matrix_lem_6, ?_, ?_, ?_⟩
  · intro t j
    unfold mvpolyPolyMvpolyDef_284
    split_ifs with hj h_step_hyp_17044
    · exact Bounded2.mono (by omega) diff_det_eq_of_matrix_lem_6
    · exact mvpoly_poly_le_lem_90 _
    · have := Bounded2.core_arithmetic_prop_lem_8 (Finset.univ : Finset {i : ι // i ∉ T})
        (fun i => (mvpolyPolyMatrixDef_130 T mvpoly_poly_fld_6).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (mvpoly_poly_fld_6 i))
        (fun i _ => Bounded2.mul (card_prop_of_mvpoly_poly_lem_20 _ matrix_eq_zero_lem_168 _ _)
          (Bounded2.mvpoly_poly_eq_lem_14 (Bounded2.mvpoly_poly_eq_of_computable_lem _ (hm i i.2))))
      rw [Finset.card_univ] at this
      exact Bounded2.mono (by omega) this
  · intro h0
    rw [AlgHom.map_det] at h0
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply abs_sum_le_lem_246
    let u : ι → F := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
    have hu : u = 0 := by
      refine hx.2 u (fun l hl => by simp [u, hl]) (fun i hi => ?_)
      have h_eq_hyp_7176 := congrFun core_arithmetic_eq_lem_15176 ⟨i, hi⟩
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
      simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply,
        mvpolyPolyMatrixDef_130, Pi.zero_apply] at h_eq_hyp_7176
      simp only [u, Finset.coe_mem, dite_true, zero_mul, Finset.sum_const_zero, zero_add]
      rw [← h_eq_hyp_7176]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [j.2, mul_comm]
    funext j
    simpa [u, j.2] using congrFun hu j
  · intro t j
    set J' := (aeval w).mapMatrix (mvpolyPolyMatrixDef_130 T mvpoly_poly_fld_6) with hJ'
    have h_step_hyp_60940 : ∀ l : T, MvPowerSeries.pderiv t (w l) = if l = t then 1 else 0 := by
      intro l
      rw [h_mem_hyp_3222 l, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X,
        Pi.single_apply]
    unfold mvpolyPolyMvpolyDef_284
    split_ifs with hj h_step_hyp_17044
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, h_step_hyp_60940]
      simp [h_step_hyp_17044]
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, h_step_hyp_60940]
      simp [Subtype.ext_iff, h_step_hyp_17044]
    have h_step_hyp_20072 : Matrix.mulVec J' (fun j : {i : ι // i ∉ T} => MvPowerSeries.pderiv t (w j)) =
        fun i : {i : ι // i ∉ T} => -aeval w (pderiv (t : ι) (mvpoly_poly_fld_6 i)) := by
      funext i
      have hc := mvpoly_poly_eq_of_supp_lem (mvpoly_poly_fld_6 i) w t
      rw [hw i i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at hc
      simp only [h_step_hyp_60940, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at hc
      rw [eq_neg_iff_add_eq_zero, add_comm, hc]
      rfl
    have h_step_hyp_41694 := congrFun (congrArg (fun v => Matrix.mulVec J'.adjugate v) h_step_hyp_20072) ⟨j, hj⟩
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at h_step_hyp_41694
    rw [AlgHom.map_det, ← hJ', h_step_hyp_41694, map_sum, hJ', ← AlgHom.map_adjugate]
    simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, map_mul,
      map_neg]

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
