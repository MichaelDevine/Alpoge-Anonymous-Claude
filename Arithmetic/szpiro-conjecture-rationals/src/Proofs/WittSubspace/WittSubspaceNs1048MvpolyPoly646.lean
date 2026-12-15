module
public import Proofs.MatrixLinear.WittSubspaceNs1048IdealSuppAbs
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEq
import Proofs.PolynomialRings.PolynomialRingsNs1992SupportedSuppAbsIff

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep h_step_hyp_6540 : ι → ℕ} {K : Type} [Field K]

variable (p K dep h_step_hyp_6540) in
def mvpolyPolyDef_646 : CoreArithmeticNs16 K h_step_hyp_6540 →ₐ[K] CoreArithmeticNs16 K dep := ev K h_step_hyp_6540 (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => dep l - h_step_hyp_6540 l) (threeSiteGhzOrWittVar p dep K))

variable (p K dep) in
def IsPolynomialRingsExistsPred102 : MvPolynomial ι K →ₐ[K] CoreArithmeticNs16 K dep := aeval fun l => (threeSiteGhzOrWittVar p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem witt_subspace_le_lem_1230 {c : ℝ} {Q R : CoreArithmeticNs16 K dep} (h : R ∈ IsIdealSuppAbsExistsPred p c Q) (I : CombinatoricsGraphNs4 dep) : D p K I R ∈ IsIdealSuppAbsExistsPred p (c + deg_ne_lem p 1 I) Q :=
  PolynomialRingsNs1992.witt_subspace_mem_lem_572 h I

theorem ideal_le_lem_6 {c c' : ℝ} {Q R : CoreArithmeticNs16 K dep} (h : R ∈ IsIdealSuppAbsExistsPred p c Q) : IsIdealSuppAbsExistsPred p c' R ≤ IsIdealSuppAbsExistsPred p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact PolynomialRingsNs1992.ideal_le_lem_74 (by linarith) Q (witt_subspace_le_lem_1230 h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_subspace_eq_lem_3508 [CharP K p] (h : ∀ l, h_step_hyp_6540 l ≤ dep l) (v : ConvexMeasureNs106 h_step_hyp_6540) :
    mvpolyPolyDef_646 p dep h_step_hyp_6540 K (X v) = X (PolynomialRingsNs1992.IsTensorLiouvilleEqPred10 h v) ^ p ^ (dep v.1.1 - h_step_hyp_6540 v.1.1) := by
  rw [mvpolyPolyDef_646, ideal_eq_lem_354, ArtinGaloisNs1088.convexMeasureDef_12, WittVector.iterate_frobenius_coeff, ← PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (PolynomialRingsNs1992.IsTensorLiouvilleEqPred10 h v)]
  rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem artin_galois_eq_lem_8662 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    IsPolynomialRingsExistsPred102 p dep K (X l) = X (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l) ^ p ^ (dep l - 1) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, ← PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l)]
  rfl

theorem witt_subspace_mem_lem_618 [CharP K p] (h : ∀ l, h_step_hyp_6540 l ≤ dep l) {c : ℝ} {Q R : CoreArithmeticNs16 K h_step_hyp_6540} (hR : R ∈ IsIdealSuppAbsExistsPred p c Q) :
    mvpolyPolyDef_646 p dep h_step_hyp_6540 K R ∈ IsIdealSuppAbsExistsPred p c (mvpolyPolyDef_646 p dep h_step_hyp_6540 K Q) :=
  PolynomialRingsNs1992.witt_subspace_mem_lem_614 (witt_subspace_eq_lem_3508 h) hR

theorem witt_subspace_eq_of_mvpoly_poly_lem_432 [CharP K p] (h : ∀ l, h_step_hyp_6540 l ≤ dep l) (h0 : ∀ l, 1 ≤ h_step_hyp_6540 l) (f : MvPolynomial ι K) :
    mvpolyPolyDef_646 p dep h_step_hyp_6540 K (IsPolynomialRingsExistsPred102 p h_step_hyp_6540 K f) = IsPolynomialRingsExistsPred102 p dep K f := by
  have : (mvpolyPolyDef_646 p dep h_step_hyp_6540 K).comp (IsPolynomialRingsExistsPred102 p h_step_hyp_6540 K) = IsPolynomialRingsExistsPred102 p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - h_step_hyp_6540 l + (h_step_hyp_6540 l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, artin_galois_eq_lem_8662 h0, map_pow, witt_subspace_eq_lem_3508 h, artin_galois_eq_lem_8662 fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f

theorem witt_subspace_mem_of_mvpoly_poly_lem_142 (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    IsPolynomialRingsExistsPred102 p dep K f ∈ submoduleAbsDef_16 p dep K 1 δ := by
  refine supp_iff_lem_32.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_12 (artin_galois_eq_lem_8662 h0) hb
  rw [PolynomialRingsNs1992.witt_subspace_eq_lem_1712 h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))

theorem witt_subspace_exists_of_supp_abs_lem [CharP K p] [Infinite K] {y : ConvexMeasureNs106 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hs : Q ∈ supported K {u : ConvexMeasureNs106 dep | u ≠ y}) :
    ∃ (Q' : CoreArithmeticNs16 K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleAbsDef_16 p _ K 1 γ' ∧ γ' ≤ γ ∧
      mvpolyPolyDef_646 p dep _ K Q' ∈ IsIdealSuppAbsExistsPred p 1 Q := by
  obtain ⟨R, γ', hR, h_eq_hyp_7626, hγ', val_fld_3994, hRs, h_step_hyp_14068⟩ := PolynomialRingsNs1992.deriv_eq_zero_of_supp_abs_lem hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := PolynomialRingsNs1992.witt_subspace_exists_of_supp_lem (witt_subspace_eq_lem_3508 hle) h_eq_hyp_7626
    (fun b hb w hw => by
      have core_arithmetic_exists_lem_718 := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at core_arithmetic_exists_lem_718
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact PolynomialRingsNs1992.supp_abs_iff_lem.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact PolynomialRingsNs1992.abs_le_of_deriv_supp_lem (h_step_hyp_14068 w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ val_fld_3994⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])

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

theorem mvpoly_poly_prime_exists_lem_6 (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : CoreArithmeticNs16 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleAbsDef_16 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ IsPolynomialRingsExistsPred102 p dep K h ∈ IsIdealSuppAbsExistsPred p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_216 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_le_hyp_10204.trans_le hN), PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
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

theorem submodule_abs_exists_lem_22 {c γ δ : ℝ} {Q R : CoreArithmeticNs16 K dep} (hQ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hR : R ∈ submoduleAbsDef_16 p dep K 1 δ)
    (h : R ∈ IsIdealSuppAbsExistsPred p c Q) :
    R ∈ Submodule.span K {x | ∃ I : CombinatoricsGraphNs4 dep, deg_ne_lem p 1 I ≤ c ∧ ∃ A ∈ IsSubmoduleAbsLePred p dep K 1 δ, x = D p K I Q * A} := by
  have hc := PolynomialRingsNs1992.submodule_abs_exists_lem_50 (δ := δ) hQ h 1
  rwa [mul_one, PolynomialRingsNs1992.witt_subspace_eq_zero_lem_228 hR] at hc

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
