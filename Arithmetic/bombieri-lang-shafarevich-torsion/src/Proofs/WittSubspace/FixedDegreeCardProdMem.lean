import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodule

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

private lemma card_prod_mem_lem_12 {p : ℕ} {m : ℕ} {K S η : Type} [Field K]
    [CommRing S] [Algebra K S] (x : η → WittVector p S) (γ : CombinatoricsGraphNs4 fun _ : η => m + 1) :
    γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) ∈
      wittSubmoduleWittDef_2 p K (m + 1) x (deg_ne_lem p (1 : η → ℝ) γ) := by
  refine ⟨monomial γ (1 : K), ?_, ?_⟩
  · change monomial γ (1 : K) ∈ restrictSupport K _
    rw [mem_restrictSupport_iff]
    intro a ha
    have : a = γ := by simpa using support_monomial_subset ha
    simp only [Set.mem_ofPred_eq, this, le_refl]
  · simp [ev, aeval_monomial]

private lemma supp_coeff_mem_of_witt_lem {p : ℕ} {m : ℕ} {S η : Type} [CommRing S]
    (x : η → WittVector p S) (F : CoreArithmeticNs16 S fun _ : η => m + 1) :
    ev S _ x F = ∑ γ ∈ F.support, F.coeff γ * γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [ev, aeval_monomial]
  rfl

theorem witt_subspace_eq_lem_1946 : IsWittSubmoduleMatrixNeZeroPred := by
  intro hL p _ m c d K S ι κ η _ _ _ _ ν w 𝔅 k G hν hG IsPolyCoeffNatDegLePred6
  obtain ⟨hmono, -, hmul, -, -, -, -, hsub⟩ := hL p K (m + 1) η S w
  set y : ι × κ → WittVector p S := fun q => ν q.1 q.2
  set z : ι → WittVector p S := fun l => ν l k
  rw [supp_coeff_mem_of_witt_lem]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  rw [coeff_map]
  change ev S _ y (G.coeff γ) * _ ∈ _
  rw [supp_coeff_mem_of_witt_lem, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b hb => ?_
  have polynomial_rings_eq_lem_496 : (G.coeff γ).coeff b ≠ 0 := mem_support_iff.mp hb
  have hB : (G.coeff γ).coeff b ∈ 𝔅 := hG γ b
  have h1 := hsub (ι × κ) y c _ (fun q => hν q.1 q.2) (card_prod_mem_lem_12 (K := K) y b)
  have h2 := hsub ι z c _ (fun l => hν l k) (card_prod_mem_lem_12 (K := K) z γ)
  have h3 := hmul _ _ _ _ h1 h2
  have hle : (c : ℝ) * deg_ne_lem p (1 : ι × κ → ℝ) b + c * deg_ne_lem p (1 : ι → ℝ) γ ≤ ((c * d : ℕ) : ℝ) := by
    have := IsPolyCoeffNatDegLePred6 γ b polynomial_rings_eq_lem_496
    rw [← mul_add]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  rw [mul_assoc]
  exact Submodule.mul_mem_mul hB (hmono hle h3)

end Arithmetic2.FixedDegree
