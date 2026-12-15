module

public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.WittSubspace.AffineWittSubspace952
public import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.WittSubspaceNs48.PolynomialRingsWeightsNs2 Arithmetic2.V.WittSubspaceNs48.Affine
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

section elimination
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2702 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    IsPolynomialRingsExistsPred102 p dep K (X l) = X (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l) ^ p ^ (dep l - 1) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, ← PolynomialRingsNs1992.witt_coeff_le_lem_6 (p := p) (PolynomialRingsNs1992.IsWittSubspaceLePred2 h0 l)]
  rfl

private theorem mvpoly_poly_exists_lem_182 [Finite ι] (h1 : ∀ l, dep l = 1) {Q : CoreArithmeticNs16 K dep} {γ : ℝ}
    (hQ : Q ≠ 0) (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      IsPolynomialRingsExistsPred102 p dep K h = Q := by
  have := Fintype.ofFinite ι
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_22 (witt_subspace_eq_lem_2702 (p := p) h0) (R := Q) fun b _ =>
    PolynomialRingsNs1992.polynomial_rings_exists_of_inj_lem (fun l l' hl => congrArg (fun w : ConvexMeasureNs106 dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl
        (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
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

private theorem witt_subspace_exists_lem_182 [Finite ι] [DecidableEq ι] [CharP K p] [Infinite K] {l : ι}
    (hl : 2 ≤ dep l) {Q : CoreArithmeticNs16 K dep} {γ : ℝ} {N : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ)
    (hN : γ ≤ N) (hp : N < p) :
    ∃ (Q' : CoreArithmeticNs16 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleAbsDef_16 p _ K 1 γ' ∧
      γ' ≤ ((N + 1) * N : ℕ) ∧ mvpolyPolyDef_646 p dep _ K Q' ∈ IsIdealSuppAbsExistsPred p 2 Q := by
  have := Fintype.ofFinite ι
  let y : ConvexMeasureNs106 dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_mem_hyp_1934, hle₁, h_le_hyp_11480, hs₁⟩ :=
    supp_abs_exists_lem_2 hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := witt_subspace_exists_of_supp_abs_lem hy hy0 hQ₁ h_mem_hyp_1934 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := PolynomialRingsNs1992.witt_subspace_le_lem_758 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact ideal_le_lem_6 h_le_hyp_11480 hD'

end elimination

private theorem mvpoly_poly_exists_of_prime_sum_lem (S N : ℕ) (p : ℕ) [Fact p.Prime] (hp : (N + 1) ^ 2 ^ S < p)
    (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] (dep : ι → ℕ)
    (Q : CoreArithmeticNs16 K dep) (γ : ℝ) (h0 : ∀ l, 1 ≤ dep l) (hS : ∑ l, (dep l - 1) ≤ S) (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hN : γ ≤ N) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ (N + 1) ^ 2 ^ S ∧
      IsPolynomialRingsExistsPred102 p dep K h ∈ IsIdealSuppAbsExistsPred p (2 * S) Q := by
  classical
  induction S generalizing N dep Q γ with
  | zero =>
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_182 h1 hQ hγ
    refine ⟨h, δ, hh, hδ, ?_, PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by positivity) _⟩
    have : δ ≤ N := Nat.cast_le.1 (h_le_hyp_10204.trans_le hN)
    simp only [pow_zero, pow_one]
    omega
  | succ S ih =>
    have h_abs_le_hyp_192 : N + 1 ≤ (N + 1) ^ 2 ^ (S + 1) := Nat.le_self_pow (by positivity) _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_182 h1 hQ hγ
      have : δ ≤ N := Nat.cast_le.1 (h_le_hyp_10204.trans_le hN)
      exact ⟨h, δ, hh, hδ, by omega, PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := witt_subspace_exists_lem_182 polynomial_rings_mem_of_mvpoly_poly_lem_170 hQ hγ hN (by omega)
    obtain ⟨hle, h_deriv_hyp_28, hS'⟩ := PolynomialRingsNs1992.sum_le_lem_730 h0 polynomial_rings_mem_of_mvpoly_poly_lem_170 hS
    have core_arithmetic_exists_lem_630 : ((N + 1) * N + 1) ^ 2 ^ S ≤ (N + 1) ^ 2 ^ (S + 1) := by
      rw [pow_succ', pow_mul]
      exact Nat.pow_le_pow_left (by rw [sq]; nlinarith [Nat.zero_le N]) _
    obtain ⟨h, δ, hh, hδ, h_step_hyp_25952, hb⟩ :=
      ih ((N + 1) * N) (core_arithmetic_exists_lem_630.trans_lt hp) _ Q' γ' h_deriv_hyp_28 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, h_step_hyp_25952.trans core_arithmetic_exists_lem_630, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_432 hle h_deriv_hyp_28 h, h2]
    exact ideal_le_lem_6 hD (witt_subspace_mem_lem_618 hle hb)

private theorem witt_subspace_le_lem_386 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : G^[3] b ≤ jump G b := by
  have coreArithmeticDef_2274 : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 x
    change x ≤ G x
    omega
  have hmono := Function.monotone_iterate_of_id_le coreArithmeticDef_2274
  refine hmono ?_ b
  have h1 : G^[1] b ≤ G^[99] b := hmono (by norm_num) b
  have h2 : 2 ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 := hG.2 b
  simp only [Function.iterate_one] at h1
  omega

private theorem witt_subspace_le_lem_1098 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (s n k : ℕ) :
    (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) + 2 * (s + 1) * n ≤ G^[3] (s + n + k) := by
  set b := s + n + k
  set y := G b
  set z := G y
  have hy : (b + 2) ^ (b + 2) ≤ y := hG.2 b
  have hz : (y + 2) ^ (y + 2) ≤ z := hG.2 y
  have hw : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have hb2 : (b + 2) ^ 2 ≤ y := (Nat.pow_le_pow_right (by omega) (by omega)).trans hy
  have hyz : 2 ^ y ≤ z := (Nat.pow_le_pow_left (by omega) _).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hz)
  have hy2 : (y + 2) ^ 2 ≤ z := (Nat.pow_le_pow_right (by omega) (by omega)).trans hz
  have hsq : ∀ u v, u ≤ b + 2 → v ≤ b + 2 → u * v ≤ y := fun u v hu core_arithmetic_eq_lem_15176 =>
    (Nat.mul_le_mul hu core_arithmetic_eq_lem_15176).trans ((sq (b + 2)).symm.le.trans hb2)
  have hS : (s + 1) * (n - 1) ≤ y := hsq _ _ (by omega) (by omega)
  have hN : n * k ≤ y := hsq _ _ (by omega) (by omega)
  have hsn : (s + 1) * n ≤ y := hsq _ _ (by omega) (by omega)
  have deriv_coeff_nat_deg_le_lem_6 : (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) ≤ (z + 1) ^ z :=
    (Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.pow_le_pow_right (by omega) hS).trans hyz))
  have h_step_hyp_56388 : 2 * (s + 1) * n ≤ z := by
    have h1 : 2 * (s + 1) * n = 2 * ((s + 1) * n) := by ring
    have h2 : 2 * y ≤ (y + 2) ^ 2 := by nlinarith
    omega
  have hlast : (z + 1) ^ z + z ≤ (z + 2) ^ (z + 2) := by
    have h1 : (z + 1) ^ z ≤ (z + 2) ^ z := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (z + 2) ^ z := Nat.one_le_pow _ _ (by omega)
    calc (z + 1) ^ z + z ≤ (z + 2) ^ z + (z + 2) ^ z * z :=
          add_le_add h1 (Nat.le_mul_of_pos_left z h2)
      _ = (z + 2) ^ z * (z + 1) := by ring
      _ ≤ (z + 2) ^ z * (z + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (z + 2) ^ (z + 2) := by ring
  exact (show _ ≤ (z + 2) ^ (z + 2) by omega).trans hw

theorem witt_subspace_eq_lem_2434 : WittSubspaceNs642 := by
  intro clear G G' hG s n k hn
  have h_step_hyp_58940 : CoreArithmeticNs3170 G := hG.1
  set κ := (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1))
  refine ⟨κ + 2 * (s + 1) * n, (witt_subspace_le_lem_1098 h_step_hyp_58940 s n k).trans
    ((witt_subspace_le_lem_386 h_step_hyp_58940 _).trans (hG.2 _)), fun p _ hp K _ _ _ Q h_ne_zero_hyp_604 h_coeff_mem_hyp_6 => ?_⟩
  classical
  obtain ⟨Qs, h_step_hyp_28270, polynomial_rings_eq_lem_148⟩ := clear p K (Fin s) n k Q hn h_coeff_mem_hyp_6
  have h_step_hyp_57380 : ev K _ (wittSubspaceDef_952 p K s n) Qs = Q := by
    have h1 := polynomial_rings_eq_lem_148 (MatrixLinearNs166 K n (Fin s)) 1 (threeSiteGhzOrWittVar p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, witt_subspace_eq_lem_1172] at h1
    exact h1
  have h_ne_zero_hyp_1212 : Qs ≠ 0 := fun h => h_ne_zero_hyp_604 (by rw [← h_step_hyp_57380, h, map_zero])
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hhom, h_step_hyp_25952, h_eq_hyp_4562⟩ := mvpoly_poly_exists_of_prime_sum_lem ((s + 1) * (n - 1)) (n * k) p
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ)
    (fun _ => hn) (by simp) h_ne_zero_hyp_1212 h_step_hyp_28270 le_rfl
  have h_mem_hyp_2074 := submodule_abs_exists_lem_22 h_step_hyp_28270 (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => hn) hhom) h_eq_hyp_4562
  obtain ⟨T, hT⟩ : ∃ T : Set (MatrixLinearNs166 K n (Fin s)), T = {x | ∃ J : CombinatoricsGraphNs4 fun _ : Fin s => n,
      deg_ne_lem p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} :=
    ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : CombinatoricsGraphNs4 fun _ : Option (Fin s) => n, deg_ne_lem p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ IsSubmoduleAbsLePred p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (wittSubspaceDef_952 p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : deg_ne_lem p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := polynomial_rings_le_lem_922 (p := p) hn hI'
    obtain ⟨t, c, matrix_linear_eq_lem_5150, hc⟩ := witt_subspace_exists_of_witt_coeff_lem (k := k)
      (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1) (Nat.succ_pos _) polynomial_rings_eq_lem_148 I
      (by push_cast at hw ⊢; linarith)
    rw [map_mul, matrix_linear_eq_lem_5150, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_step_hyp_17692 : c J = 0
    · rw [h_step_hyp_17692, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_step_hyp_17692
    have hA' : A ∈ IsSubmoduleAbsLePred p _ K 1 (κ : ℝ) :=
      supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hA a ha).trans (by exact_mod_cast h_step_hyp_25952)
    have h1 : c J ∈ IsSubmoduleAbsLePred p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) :=
      polynomial_rings_mem_lem_290 hn hcF (hJI.trans hw)
    have h2 := witt_subspace_mem_lem_190 h1 (witt_subspace_mem_lem_460 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (polynomial_rings_le_lem_1220 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (wittSubspaceDef_952 p K s n) A,
      supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (wittSubspaceDef_952 p K s n) (IsPolynomialRingsExistsPred102 p (fun _ : Option (Fin s) => n) K h) ∈
      Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (wittSubspaceDef_952 p K s n)).toLinearMap)).2 ?_ h_mem_hyp_2074
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [witt_subspace_eq_of_mvpoly_poly_lem_94 hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : CombinatoricsGraphNs4 fun _ : Fin s => n, deg_ne_lem p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : MatrixLinearNs166 K n (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J matrix_eq_zero_lem_168 A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, polynomial_rings_eq_of_mvpoly_poly_lem_1040 K s h, witt_subspace_ne_zero_of_mvpoly_poly_lem hhom infPlaceFinPlaceDiscrDef,
    (tot_deg_le_of_mvpoly_poly_lem_312 hhom).trans (h_step_hyp_25952.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨matrix_eq_zero_lem_168 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
