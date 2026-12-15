import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace MatrixLinearNs2266

theorem matrix_det_prop_lem_2 {K : Type} [Field K] [Algebra ℂ K] (X : Arithmetic2.V.SchemeSetting.ArtinGaloisNs80 ℂ K) (hV : SchemesCurvesNs258)
    {n : ℕ} (y : Fin (X.M + 1) → ℂ) (b : Fin (X.M + 1)) (hy : IsArtinGaloisPropPred76 X y) (hb : y b ≠ 0)
    (M : Fin n → Fin n → K) (A : Fin n → Fin n → ℂ) (hM : ∀ i l, HasValue X (M i l) y (A i l)) :
    HasValue X (Matrix.of M).det y (Matrix.of A).det := by
  obtain ⟨q, ev, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hV ℂ K X y b hy hb
  choose hm he using fun i l => (matrix_linear_eq_of_mvpoly_poly_lem_12 (M i l) (A i l)).1 (hM i l)
  let N : Matrix (Fin n) (Fin n) (core_arithmetic_eq_lem_236 q) := Matrix.of fun i l => ⟨M i l, hm i l⟩
  have h1 : (core_arithmetic_eq_lem_236 q).val N.det = (Matrix.of M).det := by
    rw [AlgHom.map_det]
    congr 1
  have h2 : ev N.det = (Matrix.of A).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i l
    exact he i l
  rw [← h1]
  exact (matrix_linear_eq_of_mvpoly_poly_lem_12 _ _).2 ⟨N.det.2, h2⟩

end MatrixLinearNs2266

theorem MatrixLinearNs2266 : IsCoreArithmeticEqPred1576 := by
  intro hV hS h_step_hyp_40454 K _ _ X n b b' D D' z z' U U' W W' ψ ψ' hc hc'
  classical
  have hcont : ContinuousOn ψ U := hc.smooth.continuousOn
  have h1 : ContinuousOn (fun w => ψ w b') U := (continuous_apply b').comp_continuousOn hcont
  have val_fld_4958 : IsOpen (U ∩ (fun w => ψ w b') ⁻¹' {0}ᶜ) :=
    h1.isOpen_inter_preimage hc.isOpen.1 isOpen_compl_singleton
  have h2 : ContinuousOn (fun w => (ψ w b')⁻¹ • ψ w) (U ∩ (fun w => ψ w b') ⁻¹' {0}ᶜ) :=
    ((h1.mono Set.inter_subset_left).inv₀ fun w hw => hw.2).smul (hcont.mono Set.inter_subset_left)
  have hSo : IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} := by
    have := h2.isOpen_inter_preimage val_fld_4958 hc'.isOpen.2
    convert this using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_singleton_iff]
    tauto
  refine ⟨hSo, ?_⟩
  set S := {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} with h_step_hyp_43226
  have hex : ∀ w, ∃ v, w ∈ S → v ∈ U' ∧ ψ' v = (ψ w b')⁻¹ • ψ w := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨h_mem_hyp_2694, hb', hW'⟩ := hw
      obtain ⟨matrix_linear_exists_lem_288, -, -⟩ := hc.point w h_mem_hyp_2694
      obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_34334⟩ := hc'.combinatorics_graph_eq_lem_462 _ hW' ((hS ℂ K X _ _ (inv_ne_zero hb')).1 matrix_linear_exists_lem_288)
        (by simp [hb'])
      exact ⟨v, fun _ => ⟨core_arithmetic_eq_lem_15176, h_step_hyp_34334⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose T hT using hex
  have zmodDef_48 : ∀ w ∈ S, ∀ l, HasValue X (z' l) (ψ w) (T w l) := by
    intro w hw l
    have h := hc'.value (T w) (hT w hw).1 l
    rw [(hT w hw).2] at h
    have h' := (hS ℂ K X _ (ψ w b') hw.2.1).2 _ _ h
    rwa [smul_inv_smul₀ hw.2.1] at h'
  have h_exp_le_hyp_16 := fun l => h_step_hyp_40454 K X n b D z U W ψ S (z' l) (fun w => T w l) hc hSo
    (fun w hw => hw.1) (fun w hw => zmodDef_48 w hw l)
  have hdiff : ∀ l, ∀ w ∈ S, DifferentiableAt ℂ (fun w => T w l) w := fun l w hw =>
    ((h_exp_le_hyp_16 l).1.differentiableOn one_ne_zero).differentiableAt (hSo.mem_nhds hw)
  have hcomp : ∀ w ∈ S, ∀ v l, fderiv ℂ T w v l = fderiv ℂ (fun w => T w l) w v := by
    intro w hw v l
    have := fderiv_pi (φ := fun l x => T x l) (x := w) (fun l => hdiff l w hw)
    exact congrArg (fun f => f v l) this
  refine ⟨T, ?_⟩
  intro w h_mem_hyp_2694 hb' hW'
  have hw : w ∈ S := ⟨h_mem_hyp_2694, hb', hW'⟩
  obtain ⟨matrix_linear_exists_lem_288, hb1, -⟩ := hc.point w h_mem_hyp_2694
  have hA : ∀ i l, HasValue X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l) := by
    intro i l
    rw [hcomp w hw]
    exact (h_exp_le_hyp_16 l).2 w hw i
  refine ⟨(hT w hw).1, (hT w hw).2, differentiableAt_pi.2 fun l => hdiff l w hw, ?_, hA⟩
  have hd := MatrixLinearNs2266.matrix_det_prop_lem_2 X hV (ψ w) b matrix_linear_exists_lem_288 (by rw [hb1]; exact one_ne_zero)
    (fun i l => D i (z' l)) (fun i l => fderiv ℂ T w (Pi.single i 1) l) hA
  have diff_det_eq_of_matrix_lem_6 : (fderiv ℂ T w).det = (Matrix.of fun i l => fderiv ℂ T w (Pi.single i 1) l).det := by
    change LinearMap.det (fderiv ℂ T w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = _
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose]
    congr 1
  rw [diff_det_eq_of_matrix_lem_6]
  exact hd

end Arithmetic2.PolynomialRingsNs1682
