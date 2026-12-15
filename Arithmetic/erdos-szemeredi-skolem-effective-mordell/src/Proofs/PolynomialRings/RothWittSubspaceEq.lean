module
public import Proofs.WittSubspace.RothWittPrime20
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEq

@[expose] public section

namespace Arithmetic2.Roth
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem witt_subspace_eq_lem_2702 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    IsPolynomialRingsExistsPred102 p dep K (X l) = X (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l) ^ p ^ (dep l - 1) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, ← PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem mvpoly_poly_exists_lem_182 (h1 : ∀ l, dep l = 1) {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ IsPolynomialRingsExistsPred102 p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_22 (witt_subspace_eq_lem_2702 (p := p) h0) (R := Q) fun b _ =>
    PolynomialRingsNs1992.polynomial_rings_exists_of_inj_lem (fun l l' hl => congrArg (fun w : ConvexMeasureNs106 dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have coeff_ne_zero_of_val_lem : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← PolynomialRingsNs1992.witt_subspace_eq_lem_1712 (p := p) h0]
    exact supp_iff_lem_32.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 coeff_ne_zero_of_val_lem
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, coeff_ne_zero_of_val_lem, fun b hb => ?_, IsPolyCoeffNatDegLePred6 a ha, hh⟩
  exact_mod_cast (IsPolyCoeffNatDegLePred6 b (mem_support_iff.2 hb)).trans (IsPolyCoeffNatDegLePred6 a ha).symm

private theorem polynomial_rings_exists_lem_548 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : CoreArithmeticNs16 K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : CoreArithmeticNs16 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleAbsDef_16 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ mvpolyPolyDef_646 p dep _ K Q' ∈ IsIdealSuppAbsExistsPred p 2 Q := by
  let y : ConvexMeasureNs106 dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_mem_hyp_1934, hle₁, h_le_hyp_11480, hs₁⟩ := supp_abs_exists_lem_2 hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := witt_subspace_exists_of_supp_abs_lem hy hy0 hQ₁ h_mem_hyp_1934 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := PolynomialRingsNs1992.witt_subspace_le_lem_758 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact ideal_le_lem_6 h_le_hyp_11480 hD'

private theorem polynomial_rings_le_lem_1726 (S N : ℕ) : N ≤ polynomialRingsDef_1092 S N :=
  (Nat.le_succ N).trans (Nat.le_self_pow (by positivity) _)

private theorem polynomial_rings_le_lem_780 (S N : ℕ) : polynomialRingsDef_1092 S ((N + 1) * N) ≤ polynomialRingsDef_1092 (S + 1) N := by
  unfold polynomialRingsDef_1092
  rw [pow_succ', pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [sq, mul_add_one]
  exact Nat.add_le_add_left (Nat.le_add_left 1 N) _

theorem abs_eq_lem_806 : IsMvpolyPolyPrimeExistsPred44 := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_182 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (h_le_hyp_10204.trans_le hN)).trans (polynomial_rings_le_lem_1726 _ _),
      PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_182 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (h_le_hyp_10204.trans_le hN)).trans (polynomial_rings_le_lem_1726 _ _),
        PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      polynomial_rings_exists_lem_548 polynomial_rings_mem_of_mvpoly_poly_lem_170 hQ hγ hN ((polynomial_rings_le_lem_1726 _ _).trans_lt hp)
    obtain ⟨hle, h_deriv_hyp_28, hS'⟩ := PolynomialRingsNs1992.sum_le_lem_730 h0 polynomial_rings_mem_of_mvpoly_poly_lem_170 hS
    obtain ⟨h, δ, hh, hδ, h_step_hyp_25952, hb⟩ :=
      ih ((N₁ + 1) * N₁) p ((polynomial_rings_le_lem_780 S N₁).trans_lt hp) K ι _ Q' γ' h_deriv_hyp_28 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, h_step_hyp_25952.trans (polynomial_rings_le_lem_780 S N₁), ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_432 hle h_deriv_hyp_28 h, h2]
    exact ideal_le_lem_6 hD (witt_subspace_mem_lem_618 hle hb)

end Arithmetic2.Roth
