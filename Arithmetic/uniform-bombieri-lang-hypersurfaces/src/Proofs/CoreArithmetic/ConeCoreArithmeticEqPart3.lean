import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

noncomputable section

open Set Metric Filter Topology

namespace Arithmetic2.MilnorWood.Cone
open MatrixLinearNs110
open Hyperbolic (Space2)

variable {X : Type} {n : ℕ}

private lemma core_arithmetic_eq_lem_23886 (T : ArtinGaloisNs88 X n) {φ φ' : X → ℝ} {l l' : Space2 n → ℂ} (e : ℤ) (h : T.SchemesCurvesNs26 φ l)
    (h' : T.SchemesCurvesNs26 φ' l') : T.SchemesCurvesNs26 (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + |(e : ℝ)| * C', fun ζ hζ => ?_⟩
  obtain ⟨hl, hb⟩ := hC ζ hζ
  obtain ⟨hl', hb'⟩ := hC' ζ hζ
  refine ⟨mul_ne_zero hl (zpow_ne_zero e hl'), ?_⟩
  have hn : ‖l ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl)
  have hn' : ‖l' ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl')
  have deriv_coeff_nat_deg_le_lem_6 : (‖l' ζ‖ ^ e) ^ 2 = (‖l' ζ‖ ^ 2) ^ e := by
    rw [← zpow_natCast, ← zpow_natCast (‖l' ζ‖) 2, ← zpow_mul, ← zpow_mul, mul_comm]
  have diff_on_diff_exists_lem_8 : Real.log (‖l ζ * l' ζ ^ e‖ ^ 2) = Real.log (‖l ζ‖ ^ 2) + e * Real.log (‖l' ζ‖ ^ 2) := by
    rw [norm_mul, norm_zpow, mul_pow, deriv_coeff_nat_deg_le_lem_6, Real.log_mul hn (zpow_ne_zero e hn'), Real.log_zpow]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, diff_on_diff_exists_lem_8]
  calc |φ (T.ι ζ) + e * φ' (T.ι ζ) - (Real.log (‖l ζ‖ ^ 2) + e * Real.log (‖l' ζ‖ ^ 2))|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + e * (φ' (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2))| := by ring_nf
    _ ≤ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| + |(e : ℝ)| * |φ' (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)| := by
      rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C + |(e : ℝ)| * C' := by gcongr

private lemma core_arithmetic_eq_lem_252 (T : ArtinGaloisNs88 X n) : T.IdealSuppSchemeStruct 0 :=
  ⟨fun _ => 1, differentiableOn_const 1, 0, fun _ _ => ⟨one_ne_zero, by simp⟩⟩

private lemma core_arithmetic_prop_lem_2766 (T : ArtinGaloisNs88 X n) {φ φ' : X → ℝ} (e : ℤ) (h : T.IdealSuppSchemeStruct φ)
    (h' : T.IdealSuppSchemeStruct φ') : T.IdealSuppSchemeStruct (φ + (e : ℝ) • φ') := by
  obtain ⟨l, hd, hl⟩ := h
  obtain ⟨l', hd', hl'⟩ := h'
  refine ⟨fun ζ => l ζ * l' ζ ^ e, hd.mul (hd'.zpow (Or.inl fun ζ hζ => ?_)), core_arithmetic_eq_lem_23886 T e hl hl'⟩
  obtain ⟨C, hC⟩ := hl'
  exact (hC ζ hζ).1

private lemma core_arithmetic_eq_lem_25508 [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := fun x _ => by
  have : Unique ((id : X → X) ⁻¹' {x}) := ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext y.2⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    (Homeomorph.setCongr preimage_univ).trans (Homeomorph.prodUnique _ _).symm, fun _ => rfl⟩

private lemma core_arithmetic_prop_lem_798 {U : MatrixLinearNs626 X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (k : ℕ) :
    U.Le ((k : ℝ) • φ) ((k : ℝ) • φ') := by
  obtain ⟨D, hD⟩ := h
  refine ⟨k * D, fun x hx => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [hD x hx, (k.cast_nonneg : (0 : ℝ) ≤ k)]

variable [TopologicalSpace X]

private lemma core_arithmetic_subset_lem_36 {U : MatrixLinearNs626 X n} {φ φ' : X → ℝ} (h : U.Le φ φ') : U.core_arithmetic_eq_lem_244 φ ⊆ U.core_arithmetic_eq_lem_244 φ' := by
  obtain ⟨D, hD⟩ := h
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, C * Real.exp D, fun x hx => ?_⟩
  have val_fld_5594 : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((by positivity : (0 : ℝ) ≤ ‖f x‖ ^ 2).trans (hC x hx))
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ C * Real.exp (φ' x + D) := by gcongr; exact hD x hx
    _ = C * Real.exp D * Real.exp (φ' x) := by rw [Real.exp_add]; ring

private lemma core_arithmetic_eq_lem_10510 {U : MatrixLinearNs626 X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (hφ : U.EffectiveForm φ) : U.EffectiveForm φ' := by
  obtain ⟨k, hk, f, hf, core_arithmetic_eq_zero_lem_46⟩ := hφ
  exact ⟨k, hk, f, core_arithmetic_subset_lem_36 (core_arithmetic_prop_lem_798 h k) hf, core_arithmetic_eq_zero_lem_46⟩

private lemma core_arithmetic_prop_lem_3026 {U : MatrixLinearNs626 X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (h' : U.Le φ' φ) {σ : ℂ → X}
    {a : ℝ} (hσ : U.IsMvpolyPolyCoeffEqZeroPred2 σ) (ho : IsLogNormAbsEventuallyPred σ φ' a) : IsLogNormAbsEventuallyPred σ φ a := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨D', hD'⟩ := h'
  obtain ⟨c, hc⟩ := ho
  refine ⟨c + |D| + |D'|, ?_⟩
  filter_upwards [hc, hσ.1] with s hs hs'
  have h1 := hD _ hs'.2
  have h2 := hD' _ hs'.2
  rw [abs_le] at hs ⊢
  obtain ⟨hs1, det_eq_lem_132⟩ := hs
  constructor <;> linarith [le_abs_self D, le_abs_self D', abs_nonneg D, abs_nonneg D']

private lemma core_arithmetic_prop_lem_426 {U : MatrixLinearNs626 X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (h' : U.Le φ' φ) {A : TowerConstants X}
    (hA : A.MatrixLinearStruct6 U φ) : A.MatrixLinearStruct6 U φ' :=
  fun σ a hσ ho => hA σ a hσ (core_arithmetic_prop_lem_3026 h h' hσ ho)

private lemma core_arithmetic_prop_of_cont_lem (common : IsAbsExistsPred272) {U : MatrixLinearNs626 X n} {φ φ' : X → ℝ} {N : ℕ} {T : Fin N → ArtinGaloisNs88 X n}
    (hU : U.IsMatrixLinearEqPred1430) (hT : CoreArithmeticNs150 U T) (hφ : ContinuousOn φ U.Ω) (hφ' : ContinuousOn φ' U.Ω)
    (h : ∀ γ, ∃ l, (T γ).SchemesCurvesNs26 φ l ∧ (T γ).SchemesCurvesNs26 φ' l) : U.Le φ φ' := by
  choose l hl hl' using h
  choose C hC using hl
  choose C' hC' using hl'
  set D := ∑ γ, (|C γ| + |C' γ|) with h_step_hyp_8568
  have core_arithmetic_le_lem_6836 : ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → φ x - φ' x ≤ D := by
    intro x hx hxV
    obtain ⟨γ, hball, hι⟩ := hT.2 x hx hxV
    have h_mem_hyp_1824 := hT.1 γ
    have hdom : (T γ).V.p x ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 :=
      ⟨ball_subset_ball (by linarith [h_mem_hyp_1824.2.1]) hball, h_mem_hyp_1824.1.1.2.1 x (hxV γ)⟩
    have h1 := (hC γ _ hdom).2
    have h2 := (hC' γ _ hdom).2
    rw [hι] at h1 h2
    have hγ : |C γ| + |C' γ| ≤ D :=
      Finset.single_le_sum (f := fun γ => |C γ| + |C' γ|) (fun _ _ => by positivity) (Finset.mem_univ γ)
    rw [abs_le] at h1 h2
    linarith [le_abs_self (C γ), le_abs_self (C' γ)]
  have hcov : U.AbelianHeightsNs8 (id : X → X) 1 := ⟨core_arithmetic_eq_lem_25508 _, fun x _ => by simp⟩
  have h_mem_hyp_2968 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hT.1 γ).1).2.2 X id 1 hcov
  refine ⟨D, fun x hx => ?_⟩
  have hx' : x ∈ closure {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} := h_mem_hyp_2968 hx
  have hcont : ContinuousWithinAt (fun y => φ y - φ' y) {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} x :=
    ((hφ.sub hφ') x hx).mono fun y hy => hy.1
  have hsub : (fun y => φ y - φ' y) '' {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} ⊆ Iic D := by
    rintro _ ⟨y, hy, rfl⟩
    exact core_arithmetic_le_lem_6836 y hy.1 hy.2
  have hle : φ x - φ' x ∈ Iic D := closure_minimal hsub isClosed_Iic (hcont.mem_closure_image hx')
  simp only [mem_Iic] at hle
  linarith

theorem core_arithmetic_eq_lem_15884 : IsCoreArithmeticEqPred2676 := fun h _ _ _ _ _ _ =>
  ⟨fun T _ _ e hl hl' => core_arithmetic_eq_lem_23886 T e hl hl',
    fun T e => ⟨core_arithmetic_eq_lem_252 T, core_arithmetic_prop_lem_2766 T e⟩,
    fun _ _ hU hT hφ hφ' hl => core_arithmetic_prop_of_cont_lem h.common hU hT hφ hφ' hl,
    fun hle => ⟨core_arithmetic_subset_lem_36 hle, core_arithmetic_eq_lem_10510 hle, fun hle' _ hA => core_arithmetic_prop_lem_426 hle hle' hA⟩⟩

end Arithmetic2.MilnorWood.Cone
