module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.WittSubspace.AffineWittSubspace952
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerCoeff
public import Proofs.PolynomialRings.ExplicitInequalitiesAbsEq780

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
namespace WittSubspaceNs642
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.WittSubspaceNs48 Arithmetic2.V.WittSubspaceNs48.PolynomialRingsWeightsNs2 Arithmetic2.V.WittSubspaceNs48.Affine
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322 (IsMvpolyPolyPrimeExistsPred70)
open Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities (absDef_42 abs_eq_lem_780)

theorem mvpoly_poly_exists_of_prime_lem {s n k κ : ℕ} (clear : IsWittPrimeCoeffExistsPred2) (hn : 0 < n)
    (hκ : IsMvpolyPolyPrimeExistsPred70 ((s + 1) * (n - 1)) (n * k) κ) (p : ℕ) [Fact p.Prime] (hp : κ + 2 * (s + 1) * n < p) (K : Type)
    [Field K] [CharP K p] [Infinite K] (Q : MatrixLinearNs166 K n (Fin s)) (h_ne_zero_hyp_604 : Q ≠ 0) (h_coeff_mem_hyp_6 : Q ∈ IsSubmoduleAbsLePred p _ K 1 k) :
    ∃ (m : ℕ) (J : Fin m → CombinatoricsGraphNs4 fun _ : Fin s => n) (A : Fin m → MatrixLinearNs166 K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ κ + 2 * (s + 1) * n ∧ IsPolynomialRingsExistsPred102 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, deg_ne_lem p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ IsSubmoduleAbsLePred p _ K 1 (κ + 2 * (s + 1) * n : ℕ) := by
  classical
  obtain ⟨Qs, h_step_hyp_28270, polynomial_rings_eq_lem_148⟩ := clear p K (Fin s) n k Q hn h_coeff_mem_hyp_6
  have h_step_hyp_57380 : ev K _ (wittSubspaceDef_952 p K s n) Qs = Q := by
    have h1 := polynomial_rings_eq_lem_148 (MatrixLinearNs166 K n (Fin s)) 1 (threeSiteGhzOrWittVar p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, witt_subspace_eq_lem_1172] at h1
    exact h1
  have h_ne_zero_hyp_1212 : Qs ≠ 0 := fun h => h_ne_zero_hyp_604 (by rw [← h_step_hyp_57380, h, map_zero])
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hhom, h_step_hyp_25952, h_eq_hyp_4562⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_ne_zero_hyp_1212 h_step_hyp_28270 le_rfl
  have h_mem_hyp_2074 := submodule_abs_exists_lem_22 h_step_hyp_28270 (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => hn) hhom) h_eq_hyp_4562
  obtain ⟨T, hT⟩ : ∃ T : Set (MatrixLinearNs166 K n (Fin s)), T = {x | ∃ J : CombinatoricsGraphNs4 fun _ : Fin s => n,
      deg_ne_lem p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : CombinatoricsGraphNs4 fun _ : Option (Fin s) => n, deg_ne_lem p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ IsSubmoduleAbsLePred p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (wittSubspaceDef_952 p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : deg_ne_lem p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := polynomial_rings_le_lem_922 (p := p) hn hI'
    obtain ⟨t, c, matrix_linear_eq_lem_5150, hc⟩ := witt_subspace_exists_of_witt_coeff_lem (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) polynomial_rings_eq_lem_148 I (by push_cast at hw ⊢; linarith)
    rw [map_mul, matrix_linear_eq_lem_5150, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_step_hyp_17692 : c J = 0
    · rw [h_step_hyp_17692, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_step_hyp_17692
    have hA' : A ∈ IsSubmoduleAbsLePred p _ K 1 (κ : ℝ) := supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hA a ha).trans (by exact_mod_cast h_step_hyp_25952)
    have h1 : c J ∈ IsSubmoduleAbsLePred p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := polynomial_rings_mem_lem_290 hn hcF (hJI.trans hw)
    have h2 := witt_subspace_mem_lem_190 h1 (witt_subspace_mem_lem_460 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (polynomial_rings_le_lem_1220 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (wittSubspaceDef_952 p K s n) A, supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (wittSubspaceDef_952 p K s n) (IsPolynomialRingsExistsPred102 p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (wittSubspaceDef_952 p K s n)).toLinearMap)).2 ?_ h_mem_hyp_2074
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [witt_subspace_eq_of_mvpoly_poly_lem_94 hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : CombinatoricsGraphNs4 fun _ : Fin s => n, deg_ne_lem p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : MatrixLinearNs166 K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J matrix_eq_zero_lem_168 A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, polynomial_rings_eq_of_mvpoly_poly_lem_1040 K s h, witt_subspace_ne_zero_of_mvpoly_poly_lem hhom infPlaceFinPlaceDiscrDef,
    (tot_deg_le_of_mvpoly_poly_lem_312 hhom).trans (h_step_hyp_25952.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨matrix_eq_zero_lem_168 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

variable {G : ℕ → ℕ}

theorem sqrt_norm_sum_le_lem (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem core_arithmetic_le_lem_262 (hG : CoreArithmeticNs3170 G) (d b : ℕ) : b ≤ G^[d] b := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have := sqrt_norm_sum_le_lem hG (G^[d] b)
    nlinarith

theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + i := ⟨j - i, by omega⟩
  rw [Function.iterate_add_apply]
  exact core_arithmetic_le_lem_262 hG d _

theorem abs_le_lem_206 (hG : CoreArithmeticNs3170 G) (S N : ℕ) : absDef_42 S N ≤ G^[S] N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    have hN : (N + 1) * N ≤ G N := by
      have := sqrt_norm_sum_le_lem hG N
      nlinarith
    show max N (absDef_42 S ((N + 1) * N)) ≤ G^[S + 1] N
    rw [Function.iterate_succ_apply]
    exact max_le ((core_arithmetic_le_lem_262 hG (S + 1) N).trans_eq (Function.iterate_succ_apply G S N))
      ((ih _).trans (hG.1.iterate S hN))

theorem witt_subspace_le_lem_1184 (hG : CoreArithmeticNs3170 G) (s n k : ℕ) :
    absDef_42 ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n ≤ jump G (s + n + k) := by
  set b := s + n + k with hb
  set S := (s + 1) * (n - 1) with hS
  have h_eq_hyp_696 := sqrt_norm_sum_le_lem hG b
  have hnk : n * k ≤ G b := by
    have : n * k ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hx : absDef_42 S (n * k) ≤ G^[S + 2] b := by
    refine (abs_le_lem_206 hG S _).trans ((hG.1.iterate S hnk).trans ?_)
    rw [← Function.iterate_succ_apply]
    exact combinatorics_graph_le_lem_1586 hG (by omega) b
  have hy : 2 * (s + 1) * n ≤ G^[S + 2] b := by
    have h1 : 2 * (s + 1) * n ≤ 2 * G b := by
      have : (s + 1) * n ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h2 := sqrt_norm_sum_le_lem hG (G b)
    have h3 : G (G b) ≤ G^[S + 2] b := combinatorics_graph_le_lem_1586 hG (i := 2) (by omega) b
    exact (h1.trans (by nlinarith)).trans h3
  have hsum : absDef_42 S (n * k) + 2 * (s + 1) * n ≤ G^[S + 3] b := by
    have h2 := sqrt_norm_sum_le_lem hG (G^[S + 2] b)
    rw [Function.iterate_succ_apply']
    nlinarith
  have val_fld_3972 : S + 3 ≤ G^[99] b := by
    have : S ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
    refine le_trans ?_ (combinatorics_graph_le_lem_1586 hG (i := 1) (by omega) b)
    show S + 3 ≤ G b
    nlinarith
  exact hsum.trans (combinatorics_graph_le_lem_1586 hG val_fld_3972 b)

end WittSubspaceNs642

open WittSubspaceNs642 in
theorem witt_subspace_eq_lem_2434 : WittSubspaceNs642 := by
  intro clear G G' matrix_eq_zero_lem_168 s n k hn
  refine ⟨Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.absDef_42 ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n,
    (witt_subspace_le_lem_1184 matrix_eq_zero_lem_168.1 s n k).trans (matrix_eq_zero_lem_168.2 _), ?_⟩
  intro p _ hp K _ _ _ Q h_ne_zero_hyp_604 h_coeff_mem_hyp_6
  exact mvpoly_poly_exists_of_prime_lem clear hn (fun p _ hp' => Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.abs_eq_lem_780 _ _ p hp') p hp K Q h_ne_zero_hyp_604 h_coeff_mem_hyp_6

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
