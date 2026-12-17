import Proofs.General.AuxLemmas957
import Proofs.Polynomial.PolySubmoduleComplexEq
import Proofs.Polynomial.PolyComplexFilter5
import Proofs.Polynomial.PolyLinearMapComplex4
import Proofs.Polynomial.PolyComplexFilterEq3

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open PolySubmoduleNs3 PolyComplexNs8 PolyLinearMapNs PolyComplexNs10

variable {k d : ℕ}

private theorem eval_sum_of_complex_lem (u : AuxNs1909 k d) (T Y : ℂ) : (derivative (u.F T)).eval Y =
    k * Y ^ (k - 1) + ∑ p : AuxStruct7 k, u.1 p * T ^ (p.1.1 : ℕ) * ((p.1.2 : ℕ) * Y ^ ((p.1.2 : ℕ) - 1)) := by
  have h0 : ∀ n : ℕ, derivative (C T ^ n) = 0 := fun n => by rw [← C_pow, derivative_C]
  simp [AuxNs1909.F, derivative_X_pow, eval_finsetSum, mul_assoc, h0]

private theorem aux_lem_23881 (hk : 0 < k) :
    IsCoveringMapOn (fun z : {z : (AuxNs1909 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
      {w | (w.1.F w.2).Separable} := by
  apply (complex_lem_341 hk).isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w _
    have aux_sym_8036 : w.1.F w.2 ≠ 0 := (poly_of_complex_lem_4 hk w.1 w.2).1.ne_zero
    refine Set.Finite.of_finite_image (f := fun z => z.1.2) ((Polynomial.finite_setOfPred_isRoot aux_sym_8036).subset ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff] at hz
      have := z.2
      rw [hz] at this
      exact this
    · intro z hz z' hz' h
      simp only [mem_preimage, mem_singleton_iff] at hz hz'
      exact Subtype.ext (Prod.ext (hz.trans hz'.symm) h)
  · rintro ⟨⟨w₀, Y₀⟩, hr⟩ hw
    obtain ⟨S, V, g, hS, hV, h_step_42514, h_step_36885, hg, -, hgV, huniq⟩ := complex_lem_281 hw hr
    classical
    refine ⟨{ toFun := fun z => z.1.1
              invFun := fun w => if h : w ∈ V then ⟨(w, g w), (hgV w h).2⟩ else ⟨(w₀, Y₀), hr⟩
              source := {z | z.1 ∈ S}
              target := V
              map_source' := fun z hz => (huniq z.1 hz z.2).1
              map_target' := fun w hw => by simp [hw, (hgV w hw).1]
              left_inv' := fun z hz => by
                obtain ⟨h1, h2⟩ := huniq z.1 hz z.2
                apply Subtype.ext
                simp [h1, h2]
              right_inv' := fun w hw => by simp [hw]
              open_source := hS.preimage continuous_subtype_val
              open_target := hV
              continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
              continuousOn_invFun := ?_ }, h_step_42514, rfl⟩
    rw [continuousOn_iff_continuous_domRestrict]
    apply Topology.IsInducing.subtypeVal.continuous_iff.2
    refine (continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.1 hg)).congr fun w => ?_
    simp [Set.domRestrict]
    rfl

private theorem complex_lem_364 (hk : 0 < k) : IsOpen {w : AuxNs1909 k d × ℂ | (w.1.F w.2).Separable} := by
  have hcont : Continuous fun z : {z : (AuxNs1909 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} =>
      (derivative (z.1.1.1.F z.1.1.2)).eval z.1.2 := by
    simp only [eval_sum_of_complex_lem]
    fun_prop
  have hC := complex_lem_341 (d := d) hk {z | (derivative (z.1.1.1.F z.1.1.2)).eval z.1.2 = 0}
    (isClosed_eq hcont continuous_const)
  convert hC.isOpen_compl using 1
  ext w
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Subtype.exists, exists_prop]
  rw [← not_iff_not, not_not, iff_of_complex_lem_93]
  constructor
  · rintro ⟨Y, h1, h2⟩
    exact ⟨(w, Y), h1, h2, rfl⟩
  · rintro ⟨z, h1, h2, rfl⟩
    exact ⟨z.2, h1, h2⟩

theorem aux_lem_10029 : auxDef_7879 := by
  intro _ aux_sym_10283 k d hk
  obtain ⟨ρ, W, hρ, -, hinf⟩ := aux_sym_10283 k d hk
  have hopen := complex_lem_364 (d := d) hk
  refine ⟨aux_lem_23881 hk, hopen, fun u => ⟨poly_of_complex_lem_4 hk u, ?_, ?_, ?_, ?_⟩⟩
  · refine aux_lem_2465 hk u ⟨((|ρ u| + 1 : ℝ) : ℂ) ^ k, (hinf u _ ?_).2.1⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self (ρ u)]
  · set R := max (ρ u + 1) 1
    refine ⟨R ^ k, ?_⟩
    filter_upwards [hρ.continuousAt.eventually (gt_mem_nhds (lt_add_one (ρ u)))] with u' hu' T hT
    obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq T hk
    refine (hinf u' t ?_).2.1
    rw [norm_pow] at hT
    have : R < ‖t‖ := lt_of_pow_lt_pow_left₀ k (norm_nonneg t) hT
    linarith [le_max_left (ρ u + 1) 1]
  · exact fun β hβ => of_complex_lem_421 hk (aux_lem_23881 hk) hopen u β hβ
  · intro O Y hO hY h_step_25907 T₀ hT₀
    obtain ⟨-, hs, hr⟩ := h_step_25907 T₀ hT₀
    obtain ⟨S, V, g, hS, -, h_step_42514, -, -, hgd, -, huniq⟩ := complex_lem_281 (w₀ := (u, T₀)) hs hr
    have h_step_43800 : ContinuousAt Y T₀ := hY.continuousAt (hO.mem_nhds hT₀)
    have aux_sym_398 : ∀ᶠ T in 𝓝 T₀, ((u, T), Y T) ∈ S :=
      (continuousAt_const.prodMk continuousAt_id |>.prodMk h_step_43800).eventually (hS.mem_nhds h_step_42514)
    have heq : (fun T => g (u, T)) =ᶠ[𝓝 T₀] Y := by
      filter_upwards [aux_sym_398, hO.mem_nhds hT₀] with T h1 h2
      exact (huniq _ h1 (h_step_25907 T h2).2.2).2
    have hd : DifferentiableAt ℂ (fun T => g (u, T)) T₀ :=
      hgd.comp T₀ (differentiableAt_const _ |>.prodMk differentiableAt_id)
    exact (hd.congr_of_eventuallyEq heq.symm).differentiableWithinAt

end aux_sym_5167.aux_sym_7962.AuxNs5779
