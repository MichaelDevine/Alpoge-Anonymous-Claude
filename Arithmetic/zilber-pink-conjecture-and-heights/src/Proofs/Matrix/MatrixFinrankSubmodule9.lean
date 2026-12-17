import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Matrix.MatrixDetComplexEq35

noncomputable section
namespace aux_sym_9078.MatrixFinrankNs
open Matrix Complex aux_sym_9078.MatrixDetNs53
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_lem_21497 {𝔩 : Lie g} (h : auxDef_7669 𝔩) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔩) : aux_sym_2941 Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have aux_sym_5952 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    have h0 : (Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A).map (Rat.castHom ℝ) = 0 := by
      rw [h A hA]; simp
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h0
    unfold aux_sym_2941
    simpa [aux_sym_5952, toR] using h0
  | zero => simp [aux_sym_2941]
  | add x y _ _ hx hy =>
    unfold aux_sym_2941 at *
    rw [transpose_add, add_mul, mul_add]
    calc xᵀ * J (Fin g) ℝ + yᵀ * J (Fin g) ℝ + (J (Fin g) ℝ * x + J (Fin g) ℝ * y)
        = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold aux_sym_2941 at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

theorem aux_mem_lem_949 {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔩) :
    aux_sym_822 τ * Y - Y * aux_sym_822 τ ∈ aux_sym_4713 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have : aux_sym_822 τ * (x + y) - (x + y) * aux_sym_822 τ = (aux_sym_822 τ * x - x * aux_sym_822 τ) + (aux_sym_822 τ * y - y * aux_sym_822 τ) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ c hx

theorem complex_eq_lem_73 (c : ℝ) (A : AuxNs196 g ℝ) : toC (c • A) = (c : ℂ) • toC A := by
  ext i j; simp [toC]

theorem complex_eq_lem_649 (A : AuxNs196 g ℝ) (M : AuxNs196 g ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, complex_eq_lem_231]

theorem complex_eq_lem_110 (A : AuxNs196 g ℝ) (M : AuxNs196 g ℂ) :
    (M * toC A).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * toC A := by
  rw [Matrix.map_mul, complex_eq_lem_231]

theorem complex_eq_lem_603 (c : ℂ) (M : AuxNs196 g ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

theorem aux_mem_lem_388 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (s : aux_sym_3628 g) : auxDef_3694 τ s ∈ aux_sym_19 τ := by
  have e1 := aux_eq_lem_14298 h s
  have e2 := aux_eq_lem_10331 h s
  have aux_sym_7858 := congrArg (fun M : AuxNs196 g ℂ => M.map (starRingEnd ℂ)) e1
  have aux_sym_755 := congrArg (fun M : AuxNs196 g ℂ => M.map (starRingEnd ℂ)) e2
  simp only [complex_eq_lem_649, complex_eq_lem_110, complex_eq_lem_603, map_neg, conj_I, neg_neg] at aux_sym_7858 aux_sym_755
  simp only [aux_sym_19, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply complex_injective_lem_3
  rw [aux_eq_lem_1686, aux_sym_1751, aux_sym_1751, complex_eq_lem_374, mul_add, add_mul, e1, aux_sym_7858, e2, aux_sym_755]
  have : (toC (0 : AuxNs196 g ℝ)) = 0 := by ext i j; simp [toC]
  rw [this]
  module

theorem aux_eq_lem_5414 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (s : aux_sym_3628 g) :
    aux_sym_6817 τ s = toC ((1 / 2 : ℝ) • auxDef_3694 τ s) + I • toC ((1 / 2 : ℝ) • (aux_sym_822 τ * auxDef_3694 τ s)) := by
  have e1 := aux_eq_lem_14298 h s
  have aux_sym_7858 := congrArg (fun M : AuxNs196 g ℂ => M.map (starRingEnd ℂ)) e1
  simp only [complex_eq_lem_649, complex_eq_lem_603, map_neg, conj_I, neg_neg] at aux_sym_7858
  rw [complex_eq_lem_73, complex_eq_lem_73, aux_sym_1751, complex_eq_lem_374, mul_add, e1, aux_sym_7858]
  push_cast
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring


theorem aux_mem_lem_356 {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔩)
    (hA : Y ∈ aux_sym_19 τ) : aux_sym_822 τ * Y ∈ aux_sym_4713 𝔩 := by
  have hz : aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0 := by
    simpa [aux_sym_19, LinearMap.mem_ker] using hA
  have e : aux_sym_822 τ * Y = (1 / 2 : ℝ) • (aux_sym_822 τ * Y - Y * aux_sym_822 τ) := by
    rw [eq_neg_of_add_eq_zero_right hz]; module
  rw [e]; exact Submodule.smul_mem _ _ (aux_mem_lem_949 h hY)

theorem aux_iff_lem_2101 {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ) (s : aux_sym_3628 g) :
    aux_sym_6817 τ s ∈ aux_sym_13 𝔩 ↔ auxDef_3694 τ s ∈ aux_sym_4713 𝔩 := by
  rw [aux_eq_lem_5414 h.1 s, ((aux_lem_17026 g).2.2 𝔩).1]
  constructor
  · rintro ⟨h1, -⟩
    have h2 := Submodule.smul_mem (aux_sym_4713 𝔩) (2 : ℝ) h1
    rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  · intro hY
    exact ⟨Submodule.smul_mem _ _ hY,
      Submodule.smul_mem _ _ (aux_mem_lem_356 h hY (aux_mem_lem_388 h.1 s))⟩

def submoduleComplexDef_18 (𝔩 : Lie g) (τ : aux_sym_3628 g) : Submodule ℂ (aux_sym_3628 g) where
  carrier := {s | s.IsSymm ∧ aux_sym_6817 τ s ∈ aux_sym_13 𝔩}
  add_mem' := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.add ht, by rw [aux_eq_lem_321]; exact add_mem hs' ht'⟩
  zero_mem' := ⟨isSymm_zero, by simp [aux_sym_6817]⟩
  smul_mem' := by
    rintro c s ⟨hs, hs'⟩
    exact ⟨hs.smul c, by rw [eq_of_complex_lem_398]; exact Submodule.smul_mem _ c hs'⟩

theorem aux_eq_lem_11883 (𝔩 : Lie g) (τ : aux_sym_3628 g) : slice 𝔩 τ = submoduleComplexDef_18 𝔩 τ :=
  Submodule.span_eq (submoduleComplexDef_18 𝔩 τ)

theorem complex_eq_lem_350 (τ s : aux_sym_3628 g) (c : ℝ) : auxDef_3694 τ ((c : ℂ) • s) = c • auxDef_3694 τ s := by
  unfold auxDef_3694
  rw [eq_of_complex_lem_398]
  ext i j
  simp
  ring

theorem aux_eq_lem_13330 (τ s t : aux_sym_3628 g) : auxDef_3694 τ (s + t) = auxDef_3694 τ s + auxDef_3694 τ t := by
  ext i j
  simp [auxDef_3694, aux_eq_lem_321]
  ring

theorem aux_eq_lem_3270 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {s t : aux_sym_3628 g} (hst : auxDef_3694 τ s = auxDef_3694 τ t) :
    s = t := by
  have e := aux_lem_20450 τ s
  rw [hst, aux_lem_20450 τ t] at e
  have hy : IsUnit ((τ.map im).map ofReal) := by
    exact h.2.isUnit.map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin g) (Fin g) ℝ →+* Matrix (Fin g) (Fin g) ℂ)
  have e2 := smul_right_injective (aux_sym_3628 g) (by norm_num : (4 : ℂ) ≠ 0) e
  exact (hy.mul_left_cancel (hy.mul_right_cancel e2)).symm

theorem finrank_complex_eq_lem_7 {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ)
    (hex : ∀ Y ∈ aux_sym_19 τ, aux_sym_2941 Y → ∃ s : aux_sym_3628 g, s.IsSymm ∧ auxDef_3694 τ s = Y) :
    Module.finrank ℝ ↥(aux_sym_4713 𝔩 ⊓ aux_sym_19 τ) = 2 * Module.finrank ℂ ↥(submoduleComplexDef_18 𝔩 τ) := by
  rw [← finrank_real_of_complex]
  let f : ↥(submoduleComplexDef_18 𝔩 τ) →ₗ[ℝ] ↥(aux_sym_4713 𝔩 ⊓ aux_sym_19 τ) :=
    { toFun := fun s => ⟨auxDef_3694 τ s.1, (aux_iff_lem_2101 h s.1).1 s.2.2, aux_mem_lem_388 h.1 s.1⟩
      map_add' := fun s t => Subtype.ext (aux_eq_lem_13330 τ s.1 t.1)
      map_smul' := fun c s => Subtype.ext (complex_eq_lem_350 τ s.1 c) }
  have hf : Function.Bijective f := by
    refine ⟨fun s t hst => Subtype.ext (aux_eq_lem_3270 h.1 (congrArg Subtype.val hst)), ?_⟩
    rintro ⟨Y, h_step_40752, h_step_33477⟩
    obtain ⟨s, hs, rfl⟩ := hex Y h_step_33477 (aux_lem_21497 h.2.1 h_step_40752)
    exact ⟨⟨s, hs, (aux_iff_lem_2101 h s).2 h_step_40752⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

theorem finrank_complex_iff_lem_2 {τ₀ : aux_sym_3628 g} (𝔩 : Lie g) (h : aux_sym_5787 𝔩 τ₀)
    (hex : ∀ Y ∈ aux_sym_19 τ₀, aux_sym_2941 Y → ∃ s : aux_sym_3628 g, s.IsSymm ∧ auxDef_3694 τ₀ s = Y) :
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ auxDef_3694 τ₀ s ∈ aux_sym_4713 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ aux_sym_6817 τ₀ s ∈ aux_sym_13 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = aux_sym_5355 𝔩 τ₀ ∧
      Module.finrank ℝ ↥(aux_sym_4713 𝔩 ⊓ aux_sym_19 τ₀) = 2 * aux_sym_5355 𝔩 τ₀ := by
  have hr := finrank_complex_eq_lem_7 h hex
  refine ⟨fun s => ?_, fun s => ?_, ?_, ?_⟩
  · rw [aux_eq_lem_11883]; exact and_congr_right fun _ => aux_iff_lem_2101 h s
  · rw [aux_eq_lem_11883]; exact Iff.rfl
  · rw [aux_eq_lem_11883]; unfold aux_sym_5355; omega
  · unfold aux_sym_5355; omega

end aux_sym_9078.MatrixFinrankNs
