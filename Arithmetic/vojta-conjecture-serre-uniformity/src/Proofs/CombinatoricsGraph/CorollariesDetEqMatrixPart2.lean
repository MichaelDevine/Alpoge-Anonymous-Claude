module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolynomialRings430Part2
public import Proofs.CombinatoricsGraph.CorollariesPolynomialRingsEqPart2
public import Proofs.CoreArithmetic.CorollariesZmodPrime32

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem det_eq_of_matrix_lem_46 {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem combinatorics_graph_prop_of_prime_lem_4 (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_le_hyp_14504 : IsAbelianHeightsExistsPred18) (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10)
    {p : ℕ} [Fact p.Prime] {A r : ℕ} {b : Fin r → ℍ → ℂ} {ι : Type}
    [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (γ : ι → ℕ → matrixZmodPrimeDef p)
    (c : Fin r → ι) (hfc : ∀ i, f (c i) = b i) (hsurj : ∀ a, ∃ i, c i = a)
    (matrix_linear_eq_lem_5150 : ∀ a, PolynomialRingsNs2194 p A (f a) fun k => (γ a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p) (u : Equiv.Perm (Fin r)) (l : ι ≃ ι)
    (hl : ∀ a k, σ (γ a k) = γ (l a) k)
    (hlc : ∀ i, l (c i) = c (u i)) (E : Subfield ℂ) (hE : ∀ x ∈ matrixZmodPrimeDef p, x ∈ E)
    (s : E →+* ℂ) (hs : ∀ x (hx : x ∈ matrixZmodPrimeDef p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ : ℍ) (hb : ∀ i, b i τ₀ ∈ E) (hj : discrMatrixDef τ₀ ∈ E) :
    ∃ (τ' : ℍ) (g : SL(2, ℤ)), discrMatrixDef τ' = s ⟨discrMatrixDef τ₀, hj⟩ ∧
      ∀ i (h : b i (g⁻¹ • τ₀) ∈ E), s ⟨b i (g⁻¹ • τ₀), h⟩ = b (u i) τ' := by
  have := Fintype.ofFinite ι
  have core_arithmetic_eq_lem_15176 : ∀ a, f a τ₀ ∈ E := by
    intro a
    obtain ⟨i, rfl⟩ := hsurj a
    rw [hfc]
    exact hb i
  obtain ⟨τ', hτ'⟩ := matrix_eq_zero_lem_168.1 (s ⟨discrMatrixDef τ₀, hj⟩)
  obtain ⟨g, hg⟩ :=
    polynomial_rings_prop_of_prime_lem_24 h_step_hyp_22306 h_le_hyp_14504 f γ A matrix_linear_eq_lem_5150 hinv σ l hl E hE s hs τ₀ τ' core_arithmetic_eq_lem_15176 hj hτ'
  refine ⟨τ', g, hτ', fun i h => ?_⟩
  have e₁ : f (g • c i) τ₀ = b i (g⁻¹ • τ₀) := by
    rw [← hfc i, ← hinv g (c i) (g⁻¹ • τ₀), smul_inv_smul]
  rw [← hfc (u i), ← hlc, ← hg (c i)]
  exact congrArg s (Subtype.ext e₁.symm)

theorem ConvexMeasureNs256.combinatorics_graph_prop_of_matrix_prime_lem_2 (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_le_hyp_14504 : IsAbelianHeightsExistsPred18) (matrix_eq_zero_lem_168 : IsAbelianHeightsIffPred10)
    {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hcyc : ∀ x ∈ matrixZmodPrimeDef p, x ∈ ι.fieldRange) (hL : ConvexMeasureNs256 t N A r b β n m R)
    (τ₁ τ₂ : ℍ) (hb : ∀ i, b i τ₁ ∈ ι.fieldRange ∧ b i τ₂ ∈ ι.fieldRange) (j₁ j₂ : L)
    (hj₁ : ι j₁ = discrMatrixDef τ₁) (hj₂ : ι j₂ = discrMatrixDef τ₂) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ τ₁ τ₂) (σ : L →+* ℂ) :
    ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁' τ₂' : ℍ), ψ'.det = t ∧ discrMatrixDef τ₁' = σ j₁ ∧
      discrMatrixDef τ₂' = σ j₂ ∧ σ ρ = R ψ' τ₁' τ₂' := by
  let s : ι.fieldRange →+* ℂ := σ.comp ι.rangeRestrictFieldEquiv.symm.toRingHom
  have h_le_hyp_9748 : ∀ (x : L) (h : ι x ∈ ι.fieldRange), s ⟨ι x, h⟩ = σ x := by
    intro x h
    change σ (ι.rangeRestrictFieldEquiv.symm ⟨ι x, h⟩) = σ x
    congr 1
    apply ι.injective
    exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply ι _
  have h_le_hyp_566 : ∀ (x : L) (z : ℂ) (hz : z ∈ ι.fieldRange), ι x = z → s ⟨z, hz⟩ = σ x := by
    rintro x z hz rfl
    exact h_le_hyp_9748 x hz
  obtain ⟨h_ne_zero_hyp_766, h_cont_hyp_160⟩ := core_arithmetic_mem_of_prime_lem ι.fieldRange hcyc s
  obtain ⟨u, hu, h_step_hyp_57022⟩ := hL.twist h_ne_zero_hyp_766
  obtain ⟨ι', _, _, f, γ, c, hfc, -, hsurj, matrix_linear_eq_lem_5150, hinv, hrel⟩ := hL.LinIndepSubmoduleSubmoduleStruct
  obtain ⟨l, hl, hlc⟩ := hrel h_ne_zero_hyp_766 u hu
  have h_mem_hyp_2042 : discrMatrixDef τ₁ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₁, hj₁⟩
  have h_mem_hyp_3680 : discrMatrixDef τ₂ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₂, hj₂⟩
  obtain ⟨τ₁', g₁, h_step_hyp_40610, hg₁⟩ := combinatorics_graph_prop_of_prime_lem_4 h_step_hyp_22306 h_le_hyp_14504 matrix_eq_zero_lem_168 f γ c hfc hsurj
    matrix_linear_eq_lem_5150 hinv h_ne_zero_hyp_766 u l hl hlc ι.fieldRange hcyc s h_cont_hyp_160 τ₁ (fun i => (hb i).1) h_mem_hyp_2042
  obtain ⟨τ₂', g₂, h_step_hyp_29010, hg₂⟩ := combinatorics_graph_prop_of_prime_lem_4 h_step_hyp_22306 h_le_hyp_14504 matrix_eq_zero_lem_168 f γ c hfc hsurj
    matrix_linear_eq_lem_5150 hinv h_ne_zero_hyp_766 u l hl hlc ι.fieldRange hcyc s h_cont_hyp_160 τ₂ (fun i => (hb i).2) h_mem_hyp_3680
  have hψ₁ : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [det_mul, det_eq_of_matrix_lem_46, hψ, mul_one]
  set h_step_hyp_50902 := (g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) with h_step_hyp_29114
  have hψs : h_step_hyp_50902.det = t := by
    rw [h_step_hyp_29114, det_mul, hψ₁, det_eq_of_matrix_lem_46, one_mul]
  have hR : R ψ τ₁ τ₂ = R h_step_hyp_50902 (g₁⁻¹ • τ₁) (g₂⁻¹ • τ₂) := by
    have e₁ := (hL.convex_measure_eq_of_cont_lem_46 ψ g₁ 1 (g₁⁻¹ • τ₁) τ₂ hψ).2
    have e₂ := (hL.convex_measure_eq_of_cont_lem_46 _ 1 g₂⁻¹ (g₁⁻¹ • τ₁) τ₂ hψ₁).1
    rw [smul_inv_smul] at e₁
    rw [e₁, ← e₂]
  obtain ⟨ψ', h_step_hyp_21690, hψ'⟩ := h_step_hyp_57022 h_step_hyp_50902 hψs
  refine ⟨ψ', τ₁', τ₂', h_step_hyp_21690, ?_, ?_, ?_⟩
  · rw [h_step_hyp_40610]
    exact h_le_hyp_566 j₁ _ h_mem_hyp_2042 hj₁
  · rw [h_step_hyp_29010]
    exact h_le_hyp_566 j₂ _ h_mem_hyp_3680 hj₂
  have hbx : ∀ (g : SL(2, ℤ)) (τ : ℍ), (∀ i, b i τ ∈ ι.fieldRange) →
      ∀ i, b i (g⁻¹ • τ) ∈ ι.fieldRange := by
    intro g τ h i
    obtain ⟨i', hi'⟩ := hL.prop_fld_472 g⁻¹ i
    rw [hi']
    exact h i'
  have h_eq_hyp_4156 := hbx g₁ τ₁ fun i => (hb i).1
  have h_eq_hyp_9632 := hbx g₂ τ₂ fun i => (hb i).2
  choose μ hμ using fun i i' => RingHom.mem_fieldRange.1 (hcyc _ (m h_step_hyp_50902 i i').2)
  choose α₁ hα₁ using fun i => RingHom.mem_fieldRange.1 (h_eq_hyp_4156 i)
  choose α₂ hα₂ using fun i => RingHom.mem_fieldRange.1 (h_eq_hyp_9632 i)
  have key : (n : L) * ρ = ∑ i, ∑ i', μ i i' * α₁ i * α₂ i' := by
    apply ι.injective
    rw [map_mul, map_natCast, hρ, hR, hL.tensor h_step_hyp_50902 _ _ hψs]
    simp only [map_sum, map_mul, hμ, hα₁, hα₂]
  have h_step_hyp_60878 : ∀ i i', σ (μ i i') = h_ne_zero_hyp_766 (m h_step_hyp_50902 i i') :=
    fun i i' => (h_le_hyp_566 _ _ (hcyc _ (m h_step_hyp_50902 i i').2) (hμ i i')).symm.trans (h_cont_hyp_160 _ _)
  have h_step_hyp_28620 : ∀ i, σ (α₁ i) = b (u i) τ₁' :=
    fun i => (h_le_hyp_566 _ _ (h_eq_hyp_4156 i) (hα₁ i)).symm.trans (hg₁ i _)
  have h_step_hyp_22278 : ∀ i, σ (α₂ i) = b (u i) τ₂' :=
    fun i => (h_le_hyp_566 _ _ (h_eq_hyp_9632 i) (hα₂ i)).symm.trans (hg₂ i _)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
  apply mul_left_cancel₀ hn
  rw [hψ' τ₁' τ₂', ← map_natCast σ n, ← map_mul, key]
  simp only [map_sum, map_mul, h_step_hyp_60878, h_step_hyp_28620, h_step_hyp_22278]

end Corollaries
