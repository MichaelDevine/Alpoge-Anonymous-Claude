import Mathlib
import Proofs.Polynomial.PolyMatrixRingHom5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P

open Filter Topology

noncomputable section

namespace AuxNs4916

def complexAnalyticDef_4 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : AuxStruct4 := ⟨((g : ℂ → ℂ) : aux_sym_4746), g, hg, rfl⟩

theorem nhds_of_complex_analytic_lem_3 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : aux_sym_262 (complexAnalyticDef_4 g hg) =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (complex_eq_lem_432 (complexAnalyticDef_4 g hg))

theorem eq_of_complex_analytic_lem_6 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : ev (complexAnalyticDef_4 g hg) = g 0 := rfl

theorem aux_eq_lem_14908 (f : AuxStruct4) : ev f = aux_sym_262 f 0 := by
  show Germ.valueRingHom (f : aux_sym_4746) = aux_sym_262 f 0
  rw [← complex_eq_lem_432 f]
  rfl

theorem aux_lem_93 (f : AuxStruct4) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ aux_sym_262 f =ᶠ[𝓝 0] g ∧ g 0 = ev f := by
  obtain ⟨g, hg, h⟩ := aux_lem_23434 f
  exact ⟨g, hg, h, by rw [aux_eq_lem_14908]; exact h.eq_of_nhds.symm⟩

theorem eq_zero_of_nhds_lem (f : AuxStruct4) (h : aux_sym_262 f =ᶠ[𝓝 0] 0) : f = 0 := by
  apply Subtype.ext
  rw [← complex_eq_lem_432 f]
  exact Germ.coe_eq.mpr h

theorem aux_sym_8807 (f : AuxStruct4) (hf : f ≠ 0) (g : ℂ → ℂ) (hg : aux_sym_262 f =ᶠ[𝓝 0] g) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
  intro hz
  apply hf
  apply eq_zero_of_nhds_lem
  filter_upwards [hg, hz] with s a b
  rw [Pi.zero_apply, a, b]

theorem nhds_lem_15 (e : ℕ+) (y : AuxStruct4) : aux_sym_262 (aux_sym_5212 e y) =ᶠ[𝓝 0] fun s => aux_sym_262 y (s ^ (e : ℕ)) := by
  apply Germ.coe_eq.mp
  rw [complex_eq_lem_432]
  show ringHomComplexDef_31 e (y : aux_sym_4746) = _
  rw [← complex_eq_lem_432 y]
  rfl

theorem complex_tendsto_lem_3 (N : ℕ) (hN : N ≠ 0) : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 ((0 : ℂ) ^ N)) := (continuous_pow N).tendsto 0
  rwa [zero_pow hN] at h

theorem complex_analytic_lem_137 (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (fun s => w (s ^ k)) 0 :=
  hw.comp_of_eq (analyticAt_id.pow k) (by simp [hk])

theorem aux_lem_159 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧ ∀ s, w s ^ k = g s := by
  have key : ∀ s, (g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹)) ^ k = g s := by
    intro s
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hk, Complex.cpow_nat_inv_pow _ hk]
    field_simp
  refine ⟨fun s => g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹), ?_, ?_, key⟩
  · apply analyticAt_const.mul
    apply AnalyticAt.cpow (hg.div analyticAt_const h0) analyticAt_const
    show g 0 / g 0 ∈ Complex.slitPlane
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  · intro hz
    apply h0
    rw [← key 0]
    simp only at hz
    rw [hz, zero_pow hk]

theorem complex_analytic_eq_zero_lem_3 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (k : ℕ)
    (hk : k ≠ 0) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧ ∀ᶠ s in 𝓝 0, y s ^ k = g (s ^ k) := by
  have hT := complex_tendsto_lem_3 k hk
  by_cases hz : ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0
  · refine ⟨fun _ => 0, analyticAt_const, rfl, ?_⟩
    filter_upwards [hT.eventually hz] with s hs
    rw [hs, zero_pow hk]
  · obtain ⟨j, w, hw, hw0, h_step_41195⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hj : j ≠ 0 := by
      rintro rfl
      have h1 := h_step_41195.self_of_nhds
      rw [h0, sub_zero, pow_zero, one_smul] at h1
      exact hw0 h1.symm
    obtain ⟨r, hr, -, hrk⟩ := aux_lem_159 _ (complex_analytic_lem_137 w hw k hk)
      (by simpa [zero_pow hk] using hw0) k hk
    refine ⟨fun s => s ^ j * r s, (analyticAt_id.pow j).mul hr, by simp [hj], ?_⟩
    filter_upwards [hT.eventually h_step_41195] with s hs
    rw [hs, mul_pow, hrk s]
    simp only [sub_zero, smul_eq_mul]
    ring

theorem complex_analytic_ne_zero_lem_3 (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (aux_sym_8036 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, h s = H s ^ n := by
  obtain ⟨n, u, hu, hu0, h_step_21538⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr aux_sym_8036
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := h_step_21538.self_of_nhds
    rw [h0, sub_zero, pow_zero, one_smul] at h1
    exact hu0 h1.symm
  obtain ⟨v, aux_sym_6589, aux_sym_10642, h_step_48820⟩ := aux_lem_159 u hu hu0 n hn
  refine ⟨n, hn, fun s => s * v s, analyticAt_id.mul aux_sym_6589, by simp, ?_, ?_⟩
  · have hd : HasDerivAt (fun s => s * v s) (1 * v 0 + 0 * deriv v 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).mul aux_sym_6589.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simpa using aux_sym_10642
  · filter_upwards [h_step_21538] with s hs
    rw [hs, mul_pow, h_step_48820 s]
    simp only [sub_zero, smul_eq_mul]

theorem aux_lem_182 (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h0 : H 0 = 0) (hd : deriv H 0 ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ ∀ᶠ s in 𝓝 0, H (G s) = s := by
  have hA := hH.analyticAt_localInverse hd
  have hI : hH.hasStrictDerivAt.localInverse H (deriv H 0) 0 hd (H 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hR := hH.hasStrictDerivAt.eventually_right_inverse hd
  rw [h0] at hA hI hR
  exact ⟨_, hA, hI, hR⟩

theorem complex_analytic_eq_zero_lem_2 (h g : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0) (h0 : h 0 = 0)
    (aux_sym_6713 : g 0 = 0) (aux_sym_8036 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ m : ℕ+, ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, h (ψ s) = g (s ^ (m : ℕ)) := by
  obtain ⟨n, hn, H, hH, h_step_8519, h_step_46829, aux_sym_4586⟩ := complex_analytic_ne_zero_lem_3 h hh h0 aux_sym_8036
  obtain ⟨G, hG, h_step_41509, hHG⟩ := aux_lem_182 H hH h_step_8519 h_step_46829
  obtain ⟨y, hy, hy0, h_step_16070⟩ := complex_analytic_eq_zero_lem_3 g hg aux_sym_6713 n hn
  have h_step_17485 : AnalyticAt ℂ (fun s => G (y s)) 0 := hG.comp_of_eq hy hy0
  have h_step_49843 : G (y 0) = 0 := by rw [hy0, h_step_41509]
  refine ⟨⟨n, Nat.pos_of_ne_zero hn⟩, fun s => G (y s), h_step_17485, h_step_49843, ?_⟩
  have hyT : Tendsto y (𝓝 0) (𝓝 0) := by
    have h1 := hy.continuousAt.tendsto
    rwa [hy0] at h1
  have h_step_13020 : Tendsto (fun s => G (y s)) (𝓝 0) (𝓝 0) := by
    have h1 := h_step_17485.continuousAt.tendsto
    rwa [h_step_49843] at h1
  filter_upwards [h_step_13020.eventually aux_sym_4586, hyT.eventually hHG, h_step_16070] with s h1 h2 h3
  show h (G (y s)) = g (s ^ n)
  rw [h1, h2, h3]

end AuxNs4916

theorem aux_lem_12662 : nhdsDef_6 := by
  intro h y aux_sym_8036 aux_sym_398 h_step_29607
  obtain ⟨h', hh', hfh, aux_sym_8602⟩ := AuxNs4916.aux_lem_93 h
  obtain ⟨y', hy', hfy, hy0⟩ := AuxNs4916.aux_lem_93 y
  obtain ⟨m, ψ, hψ, h_step_43690, hcomp⟩ := AuxNs4916.complex_analytic_eq_zero_lem_2 h' y' hh' hy' (aux_sym_8602.trans aux_sym_398)
    (hy0.trans h_step_29607) (AuxNs4916.aux_sym_8807 h aux_sym_8036 h' hfh)
  refine ⟨m, AuxNs4916.complexAnalyticDef_4 ψ hψ, (AuxNs4916.eq_of_complex_analytic_lem_6 ψ hψ).trans h_step_43690, ?_⟩
  have h_step_29611 := AuxNs4916.nhds_of_complex_analytic_lem_3 ψ hψ
  have hT : Tendsto (aux_sym_262 (AuxNs4916.complexAnalyticDef_4 ψ hψ)) (𝓝 0) (𝓝 0) := by
    have h1 := Tendsto.congr' h_step_29611.symm hψ.continuousAt.tendsto
    rwa [h_step_43690] at h1
  filter_upwards [hT.eventually hfh, h_step_29611, hcomp, AuxNs4916.nhds_lem_15 m y,
    (AuxNs4916.complex_tendsto_lem_3 (m : ℕ) (PNat.ne_zero m)).eventually hfy] with s a b c d e
  rw [a, b, c, d, e]

end

end aux_sym_1422.P
