import Proofs.WittSubspace.CoreArithmeticNs156SumExistsPred48
import Proofs.CoreArithmetic.CoreArithmeticNs156ComputableEq580

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.E.CoreArithmeticNs156

section card_eq_lem_300
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem artin_galois_eq_lem_8662 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    IsPolynomialRingsExistsPred102 p dep K (X l) = X (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l) ^ p ^ (dep l - 1) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, ← PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem mvpoly_poly_exists_lem_216 (h1 : ∀ l, dep l = 1) {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ IsPolynomialRingsExistsPred102 p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_22 (artin_galois_eq_lem_8662 (p := p) h0) (R := Q) fun b _ =>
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

private theorem witt_subspace_exists_lem_194 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : CoreArithmeticNs16 K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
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

end card_eq_lem_300

theorem witt_subspace_eq_lem_3472 : IsPolynomialRingsEqPred1396 := by
  unfold IsPolynomialRingsEqPred1396
  intro S
  induction S with
  | zero =>
    intro N₁
    show IsMvpolyPolyPrimeExistsPred70 0 N₁ N₁
    intro p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_216 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_le_hyp_10204.trans_le hN), PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [core_arithmetic_eq_lem_22532]
    have hκ := ih (mvpolyPolyDef_420 N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_216 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (h_le_hyp_10204.trans_le hN)), PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := witt_subspace_exists_lem_194 polynomial_rings_mem_of_mvpoly_poly_lem_170 hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h_deriv_hyp_28, hS'⟩ := PolynomialRingsNs1992.sum_le_lem_730 h0 polynomial_rings_mem_of_mvpoly_poly_lem_170 hS
    obtain ⟨h, δ, hh, hδ, h_step_hyp_25952, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h_deriv_hyp_28 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right h_step_hyp_25952, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_432 hle h_deriv_hyp_28 h, h2]
    exact ideal_le_lem_6 hD (witt_subspace_mem_lem_618 hle hb)

theorem matrix_linear_eq_lem_6826 : IsCoreArithmeticEqPred726 := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := witt_subspace_exists_lem_40 hP hP0
  have h_le_hyp_838 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := supp_iff_lem_50.1 (witt_subspace_le_lem_594 h1) a ha
    rw [supp_iff_lem_32.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (primeDef_54 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_le_hyp_838
  refine ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_abs_exists_lem_22 hγ (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := witt_subspace_mem_lem_202 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end Arithmetic2.E.CoreArithmeticNs156.CombinatoricsGraphNs812
