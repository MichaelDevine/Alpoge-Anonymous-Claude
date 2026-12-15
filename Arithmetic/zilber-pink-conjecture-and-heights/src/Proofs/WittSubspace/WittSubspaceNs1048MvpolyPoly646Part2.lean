module
public import Proofs.PolynomialRings.WittSubspaceNs1048IdealSuppAbs
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs1992SupportedSuppAbsIffPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep h_step_hyp_6540 : ι → ℕ} {K : Type}
  [Field K]

variable (p K dep h_step_hyp_6540) in
def mvpolyPolyDef_646 : CoreArithmeticNs16 K h_step_hyp_6540 →ₐ[K] CoreArithmeticNs16 K dep := ev K h_step_hyp_6540 (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => dep l - h_step_hyp_6540 l) (threeSiteGhzOrWittVar p dep K))

variable (p K dep) in
def IsPolynomialRingsExistsPred102 : MvPolynomial ι K →ₐ[K] CoreArithmeticNs16 K dep := aeval fun l => (threeSiteGhzOrWittVar p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem witt_subspace_le_lem_1230 {c : ℝ} {Q R : CoreArithmeticNs16 K dep} (h : R ∈ IsIdealSuppAbsExistsPred p c Q) (I : CombinatoricsGraphNs4 dep) :
    D p K I R ∈ IsIdealSuppAbsExistsPred p (c + deg_ne_lem p 1 I) Q :=
  PolynomialRingsNs1992.witt_subspace_mem_lem_572 h I

theorem ideal_le_lem_6 {c c' : ℝ} {Q R : CoreArithmeticNs16 K dep} (h : R ∈ IsIdealSuppAbsExistsPred p c Q) : IsIdealSuppAbsExistsPred p c' R ≤ IsIdealSuppAbsExistsPred p (c + c') Q :=
  Ideal.span_le.2 fun _ ⟨I, hI, hx⟩ => hx ▸ PolynomialRingsNs1992.ideal_le_lem_74 (by linarith) Q (witt_subspace_le_lem_1230 h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem witt_subspace_eq_lem_3508 [CharP K p] (h : ∀ l, h_step_hyp_6540 l ≤ dep l) (v : ConvexMeasureNs106 h_step_hyp_6540) :
    mvpolyPolyDef_646 p dep h_step_hyp_6540 K (X v) = X (PolynomialRingsNs1992.IsTensorLiouvilleEqPred10 h v) ^ p ^ (dep v.1.1 - h_step_hyp_6540 v.1.1) := by
  rw [mvpolyPolyDef_646, ideal_eq_lem_354, ArtinGaloisNs1088.convexMeasureDef_12, WittVector.iterate_frobenius_coeff]
  exact congrArg (· ^ _) (PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (PolynomialRingsNs1992.IsTensorLiouvilleEqPred10 h v))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem artin_galois_eq_lem_8662 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    IsPolynomialRingsExistsPred102 p dep K (X l) = X (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l) ^ p ^ (dep l - 1) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X]
  exact congrArg (· ^ _) (PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l))

theorem witt_subspace_mem_lem_618 [CharP K p] (h : ∀ l, h_step_hyp_6540 l ≤ dep l) {c : ℝ} {Q R : CoreArithmeticNs16 K h_step_hyp_6540}
    (hR : R ∈ IsIdealSuppAbsExistsPred p c Q) : mvpolyPolyDef_646 p dep h_step_hyp_6540 K R ∈ IsIdealSuppAbsExistsPred p c (mvpolyPolyDef_646 p dep h_step_hyp_6540 K Q) :=
  PolynomialRingsNs1992.witt_subspace_mem_lem_614 (witt_subspace_eq_lem_3508 h) hR

theorem witt_subspace_eq_of_mvpoly_poly_lem_432 [CharP K p] (h : ∀ l, h_step_hyp_6540 l ≤ dep l) (h0 : ∀ l, 1 ≤ h_step_hyp_6540 l)
    (f : MvPolynomial ι K) : mvpolyPolyDef_646 p dep h_step_hyp_6540 K (IsPolynomialRingsExistsPred102 p h_step_hyp_6540 K f) = IsPolynomialRingsExistsPred102 p dep K f := by
  show ((mvpolyPolyDef_646 p dep h_step_hyp_6540 K).comp (IsPolynomialRingsExistsPred102 p h_step_hyp_6540 K)) f = IsPolynomialRingsExistsPred102 p dep K f
  refine AlgHom.congr_fun (algHom_ext fun l => ?_) f
  rw [AlgHom.comp_apply, artin_galois_eq_lem_8662 h0, map_pow, witt_subspace_eq_lem_3508 h, artin_galois_eq_lem_8662 fun l => (h0 l).trans (h l), ← pow_mul,
    ← pow_add]
  congr 2
  exact tsub_add_tsub_cancel (h l) (h0 l)

theorem witt_subspace_mem_of_mvpoly_poly_lem_142 (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    IsPolynomialRingsExistsPred102 p dep K f ∈ submoduleAbsDef_16 p dep K 1 δ := by
  rw [supp_iff_lem_32]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_12 (artin_galois_eq_lem_8662 h0) hb
  rw [PolynomialRingsNs1992.witt_subspace_eq_lem_1712 h0, hf (mem_support_iff.1 ha)]

theorem witt_subspace_exists_of_supp_abs_lem [CharP K p] [Infinite K] {y : ConvexMeasureNs106 dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0) {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ)
    (hs : Q ∈ supported K {u : ConvexMeasureNs106 dep | u ≠ y}) :
    ∃ (Q' : CoreArithmeticNs16 K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleAbsDef_16 p _ K 1 γ' ∧
      γ' ≤ γ ∧ mvpolyPolyDef_646 p dep _ K Q' ∈ IsIdealSuppAbsExistsPred p 1 Q := by
  obtain ⟨R, γ', hR, h_eq_hyp_7626, hγ', val_fld_3994, hRs, h_step_hyp_14068⟩ := PolynomialRingsNs1992.deriv_eq_zero_of_supp_abs_lem hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    rw [Function.update_apply]; split_ifs with hl <;> (try subst hl) <;> omega
  have hwy : ∀ w : ConvexMeasureNs106 dep, w.1.1 = y.1.1 → y.1.2 ≤ w.1.2 → w = y := fun w hl hj =>
    Subtype.ext (Prod.ext hl (by have hw := w.2; rw [hl] at hw; omega))
  obtain ⟨Q', hQ', hQR⟩ := PolynomialRingsNs1992.witt_subspace_exists_of_supp_lem (witt_subspace_eq_lem_3508 hle) h_eq_hyp_7626
    (fun b hb w hw => by
      rcases eq_or_ne w.1.1 y.1.1 with hl | hl
      · rw [hl, Function.update_self] at hw
        rw [hwy w hl hw]
        exact PolynomialRingsNs1992.supp_abs_iff_lem.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        exact absurd w.2 (not_lt.2 hw))
    (fun b hb w => by
      rcases eq_or_ne w.1.1 y.1.1 with hl | hl
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact PolynomialRingsNs1992.abs_le_of_deriv_supp_lem (h_step_hyp_14068 w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  exact ⟨Q', γ', fun h0 => hR (hQR.symm.trans (h0 ▸ map_zero _)), hQ', hγ', hQR ▸ val_fld_3994⟩

omit [DecidableEq ι] in
private theorem mvpoly_poly_exists_lem_216 (h1 : ∀ l, dep l = 1) {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      IsPolynomialRingsExistsPred102 p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  have hbot : ∀ w : ConvexMeasureNs106 dep, PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 w.1.1 = w := fun w => by
    have hw := w.2
    rw [h1] at hw
    exact Subtype.ext (Prod.ext rfl (show 0 = w.1.2 by omega))
  obtain ⟨h, hh, hs⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_22 (artin_galois_eq_lem_8662 (p := p) h0) (R := Q) fun b _ =>
    PolynomialRingsNs1992.polynomial_rings_exists_of_inj_lem (fun l l' e => congrArg (fun w : ConvexMeasureNs106 dep => w.1.1) e)
      (fun w hw => (hw ⟨w.1.1, hbot w⟩).elim) fun l => by simp [h1]
  have coeff_ne_zero_of_val_lem : h ≠ 0 := fun e => hQ (hh.symm.trans (e ▸ map_zero _))
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha =>
    (PolynomialRingsNs1992.witt_subspace_eq_lem_1712 (p := p) h0 a).symm.trans (supp_iff_lem_32.1 hγ _ (hs a ha))
  obtain ⟨a, ha⟩ := support_nonempty.2 coeff_ne_zero_of_val_lem
  exact ⟨h, _, coeff_ne_zero_of_val_lem, fun b hb => Nat.cast_injective ((IsPolyCoeffNatDegLePred6 b (mem_support_iff.2 hb)).trans
    (IsPolyCoeffNatDegLePred6 a ha).symm), IsPolyCoeffNatDegLePred6 a ha, hh⟩

private theorem witt_subspace_exists_lem_194 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : CoreArithmeticNs16 K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : CoreArithmeticNs16 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleAbsDef_16 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ mvpolyPolyDef_646 p dep _ K Q' ∈ IsIdealSuppAbsExistsPred p 2 Q := by
  let y : ConvexMeasureNs106 dep := ⟨(l, dep l - 1), by show dep l - 1 < dep l; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by show dep l - 1 + 1 = dep l; omega
  have hy0 : y.1.2 ≠ 0 := by show dep l - 1 ≠ 0; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_mem_hyp_1934, hle₁, h_le_hyp_11480, hs₁⟩ :=
    supp_abs_exists_lem_2 hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := witt_subspace_exists_of_supp_abs_lem hy hy0 hQ₁ h_mem_hyp_1934 hs₁
  have hsq : (γ + 1) * γ ≤ ((N₁ : ℝ) + 1) * N₁ :=
    mul_le_mul (by linarith) hN (PolynomialRingsNs1992.witt_subspace_le_lem_758 hQ hγ) (by positivity)
  refine ⟨Q', γ', hQ', hγ', by push_cast; linarith, ?_⟩
  exact (by norm_num : (1 : ℝ) + 1 = 2) ▸ ideal_le_lem_6 h_le_hyp_11480 hD'

theorem mvpoly_poly_prime_exists_lem_6 (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : CoreArithmeticNs16 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ submoduleAbsDef_16 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        IsPolynomialRingsExistsPred102 p dep K h ∈ IsIdealSuppAbsExistsPred p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hS) l (Finset.mem_univ l)
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_216 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, by exact_mod_cast h_le_hyp_10204.trans_le hN, PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by norm_num) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_216 h1 hQ hγ
      refine ⟨h, δ, hh, hδ, le_max_of_le_left ?_, PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by positivity) _⟩
      exact_mod_cast h_le_hyp_10204.trans_le hN
    push_neg at h1
    obtain ⟨l, hl⟩ := h1
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      witt_subspace_exists_lem_194 polynomial_rings_mem_of_mvpoly_poly_lem_170 hQ hγ hN (lt_of_le_of_lt (le_max_left _ _) hp)
    obtain ⟨hle, h_deriv_hyp_28, hS'⟩ := PolynomialRingsNs1992.sum_le_lem_730 h0 polynomial_rings_mem_of_mvpoly_poly_lem_170 hS
    obtain ⟨h, δ, hh, hδ, h_step_hyp_25952, hb⟩ :=
      hκ p (lt_of_le_of_lt (le_max_right _ _) hp) K ι _ Q' γ' h_deriv_hyp_28 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, h_step_hyp_25952.trans (le_max_right _ _), ?_⟩
    have key := ideal_le_lem_6 hD (witt_subspace_mem_lem_618 hle hb)
    rw [witt_subspace_eq_of_mvpoly_poly_lem_432 hle h_deriv_hyp_28 h] at key
    convert key using 2; push_cast; ring

theorem submodule_abs_exists_lem_22 {c γ δ : ℝ} {Q R : CoreArithmeticNs16 K dep} (hQ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hR : R ∈ submoduleAbsDef_16 p dep K 1 δ)
    (h : R ∈ IsIdealSuppAbsExistsPred p c Q) :
    R ∈ Submodule.span K
      {x | ∃ I : CombinatoricsGraphNs4 dep, deg_ne_lem p 1 I ≤ c ∧ ∃ A ∈ IsSubmoduleAbsLePred p dep K 1 δ, x = D p K I Q * A} := by
  simpa only [mul_one, PolynomialRingsNs1992.witt_subspace_eq_zero_lem_228 hR] using PolynomialRingsNs1992.submodule_abs_exists_lem_50 (δ := δ) hQ h 1

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
