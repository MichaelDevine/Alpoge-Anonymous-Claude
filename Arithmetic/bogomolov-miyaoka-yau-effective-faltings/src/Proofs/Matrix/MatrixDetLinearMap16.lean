import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs5470

theorem matrix_det_of_complex_lem_5 {K : Type} [Field K] [Algebra ℂ K] (X : aux_sym_5167.V.aux_sym_956.AuxNs400 ℂ K) (hV : AuxNs1781)
    {n : ℕ} (y : Fin (X.M + 1) → ℂ) (b : Fin (X.M + 1)) (hy : auxDef_6025 X y) (hb : y b ≠ 0)
    (M : Fin n → Fin n → K) (A : Fin n → Fin n → ℂ) (hM : ∀ i l, AuxNs2277 X (M i l) y (A i l)) :
    AuxNs2277 X (Matrix.of M).det y (Matrix.of A).det := by
  obtain ⟨q, ev, -, aux_sym_398⟩ := hV ℂ K X y b hy hb
  choose hm he using fun i l => (aux_sym_398 (M i l) (A i l)).1 (hM i l)
  let N : Matrix (Fin n) (Fin n) (aux_decl_367 q) := Matrix.of fun i l => ⟨M i l, hm i l⟩
  have h1 : (aux_decl_367 q).val N.det = (Matrix.of M).det := by
    rw [AlgHom.map_det]
    congr 1
  have h2 : ev N.det = (Matrix.of A).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i l
    exact he i l
  rw [← h1]
  exact (aux_sym_398 _ _).2 ⟨N.det.2, h2⟩

end AuxNs5470

theorem AuxNs5470 : auxDef_7445 := by
  intro hV hS h_step_35719 K _ _ X n b b' D D' z z' U U' W W' ψ ψ' hc hc'
  classical
  have hcont : ContinuousOn ψ U := hc.smooth.continuousOn
  have h1 : ContinuousOn (fun w => ψ w b') U := (continuous_apply b').comp_continuousOn hcont
  have aux_sym_8118 : IsOpen (U ∩ (fun w => ψ w b') ⁻¹' {0}ᶜ) :=
    h1.isOpen_inter_preimage hc.isOpen.1 isOpen_compl_singleton
  have h2 : ContinuousOn (fun w => (ψ w b')⁻¹ • ψ w) (U ∩ (fun w => ψ w b') ⁻¹' {0}ᶜ) :=
    ((h1.mono Set.inter_subset_left).inv₀ fun w hw => hw.2).smul (hcont.mono Set.inter_subset_left)
  have hSo : IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} := by
    have := h2.isOpen_inter_preimage aux_sym_8118 hc'.isOpen.2
    convert this using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_singleton_iff]
    tauto
  refine ⟨hSo, ?_⟩
  set S := {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} with h_step_38171
  have hex : ∀ w, ∃ v, w ∈ S → v ∈ U' ∧ ψ' v = (ψ w b')⁻¹ • ψ w := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨h_step_34755, hb', hW'⟩ := hw
      obtain ⟨aux_sym_2202, -, -⟩ := hc.point w h_step_34755
      obtain ⟨v, aux_sym_6589, h_step_30256⟩ := hc'.aux_sym_1139 _ hW' ((hS ℂ K X _ _ (inv_ne_zero hb')).1 aux_sym_2202)
        (by simp [hb'])
      exact ⟨v, fun _ => ⟨aux_sym_6589, h_step_30256⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose T hT using hex
  have aux_sym_1515 : ∀ w ∈ S, ∀ l, AuxNs2277 X (z' l) (ψ w) (T w l) := by
    intro w hw l
    have h := hc'.value (T w) (hT w hw).1 l
    rw [(hT w hw).2] at h
    have h' := (hS ℂ K X _ (ψ w b') hw.2.1).2 _ _ h
    rwa [smul_inv_smul₀ hw.2.1] at h'
  have h_step_8070 := fun l => h_step_35719 K X n b D z U W ψ S (z' l) (fun w => T w l) hc hSo
    (fun w hw => hw.1) (fun w hw => aux_sym_1515 w hw l)
  have hdiff : ∀ l, ∀ w ∈ S, DifferentiableAt ℂ (fun w => T w l) w := fun l w hw =>
    ((h_step_8070 l).1.differentiableOn one_ne_zero).differentiableAt (hSo.mem_nhds hw)
  have hcomp : ∀ w ∈ S, ∀ v l, fderiv ℂ T w v l = fderiv ℂ (fun w => T w l) w v := by
    intro w hw v l
    have := fderiv_pi (φ := fun l x => T x l) (x := w) (fun l => hdiff l w hw)
    exact congrArg (fun f => f v l) this
  refine ⟨T, ?_⟩
  intro w h_step_34755 hb' hW'
  have hw : w ∈ S := ⟨h_step_34755, hb', hW'⟩
  obtain ⟨aux_sym_2202, hb1, -⟩ := hc.point w h_step_34755
  have hA : ∀ i l, AuxNs2277 X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l) := by
    intro i l
    rw [hcomp w hw]
    exact (h_step_8070 l).2 w hw i
  refine ⟨(hT w hw).1, (hT w hw).2, differentiableAt_pi.2 fun l => hdiff l w hw, ?_, hA⟩
  have hd := AuxNs5470.matrix_det_of_complex_lem_5 X hV (ψ w) b aux_sym_2202 (by rw [hb1]; exact one_ne_zero)
    (fun i l => D i (z' l)) (fun i l => fderiv ℂ T w (Pi.single i 1) l) hA
  have aux_sym_6395 : (fderiv ℂ T w).det = (Matrix.of fun i l => fderiv ℂ T w (Pi.single i 1) l).det := by
    change LinearMap.det (fderiv ℂ T w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = _
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose]
    congr 1
  rw [aux_sym_6395]
  exact hd

end aux_sym_5167.AuxNs4944
