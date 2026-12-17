module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.WittVector.WittMvpolyPoly26
public import Proofs.WittVector.WittMvpolySubmodule21
public import Proofs.MvPolynomial.MvpolyFinset6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
namespace AuxNs3801
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.AuxNs272 aux_sym_5167.V.AuxNs272.AuxNs5203 aux_sym_5167.V.AuxNs272.Affine
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.aux_sym_10678.AuxNs2322 (mvpolyPrimeSumDef_6)
open aux_sym_5167.aux_sym_10678.AuxNs3439 (auxDef_521 aux_lem_16768)

theorem mvpoly_sum_ne_zero_of_prime_lem {s n k κ : ℕ} (clear : wittPrimeCoeffDef_6) (hn : 0 < n)
    (hκ : mvpolyPrimeSumDef_6 ((s + 1) * (n - 1)) (n * k) κ) (p : ℕ) [Fact p.Prime] (hp : κ + 2 * (s + 1) * n < p) (K : Type)
    [Field K] [CharP K p] [Infinite K] (Q : AuxNs536 K n (Fin s)) (h_step_17208 : Q ≠ 0) (h_step_17065 : Q ∈ submoduleDef_45 p _ K 1 k) :
    ∃ (m : ℕ) (J : Fin m → aux_sym_87 fun _ : Fin s => n) (A : Fin m → AuxNs536 K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ κ + 2 * (s + 1) * n ∧ aux_sym_2528 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, aux_sym_377 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ submoduleDef_45 p _ K 1 (κ + 2 * (s + 1) * n : ℕ) := by
  classical
  obtain ⟨Qs, h_step_24991, aux_sym_446⟩ := clear p K (Fin s) n k Q hn h_step_17065
  have h_step_50796 : ev K _ (optionDef_136 p K s n) Qs = Q := by
    have h1 := aux_sym_446 (AuxNs536 K n (Fin s)) 1 (aux_sym_3790 p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, aux_eq_lem_5603] at h1
    exact h1
  have h_step_33900 : Qs ≠ 0 := fun h => h_step_17208 (by rw [← h_step_50796, h, map_zero])
  obtain ⟨h, δ, aux_sym_8602, hhom, h_step_22942, h_step_26455⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_step_33900 h_step_24991 le_rfl
  have h_step_26873 := submodule_le_lem_8 h_step_24991 (mem_of_mvpoly_lem_114 (fun _ => hn) hhom) h_step_26455
  obtain ⟨T, hT⟩ : ∃ T : Set (AuxNs536 K n (Fin s)), T = {x | ∃ J : aux_sym_87 fun _ : Fin s => n,
      aux_sym_377 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDef_45 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : aux_sym_87 fun _ : Option (Fin s) => n, aux_sym_377 p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ submoduleDef_45 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (optionDef_136 p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : aux_sym_377 p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := finsupp_le_lem_20 (p := p) hn hI'
    obtain ⟨t, c, aux_sym_4200, hc⟩ := finset_finsupp_ne_zero_of_witt_lem (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) aux_sym_446 I (by push_cast at hw ⊢; linarith)
    rw [map_mul, aux_sym_4200, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_step_15598 : c J = 0
    · rw [h_step_15598, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_step_15598
    have hA' : A ∈ submoduleDef_45 p _ K 1 (κ : ℝ) := aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hA a ha).trans (by exact_mod_cast h_step_22942)
    have h1 : c J ∈ submoduleDef_45 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := aux_mem_lem_1207 hn hcF (hJI.trans hw)
    have h2 := aux_sym_3570 h1 (mem_of_option_lem_6 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (le_of_finsupp_lem hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (optionDef_136 p K s n) A, aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (optionDef_136 p K s n) (aux_sym_2528 p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (optionDef_136 p K s n)).toLinearMap)).2 ?_ h_step_26873
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [option_of_mvpoly_lem hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : aux_sym_87 fun _ : Fin s => n, aux_sym_377 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDef_45 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : AuxNs536 K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J aux_sym_5952 A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, aux_sym_8476 K s h, ne_zero_of_mvpoly_lem_4 hhom aux_sym_8602,
    (mvpoly_le_of_option_lem_10 hhom).trans (h_step_22942.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨aux_sym_5952 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

variable {G : ℕ → ℕ}

theorem aux_le_lem_4 (hG : aux_sym_8606 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem aux_sym_582 (hG : aux_sym_8606 G) (d b : ℕ) : b ≤ G^[d] b := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have := aux_le_lem_4 hG (G^[d] b)
    nlinarith

theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + i := ⟨j - i, by omega⟩
  rw [Function.iterate_add_apply]
  exact aux_sym_582 hG d _

theorem aux_le_lem_811 (hG : aux_sym_8606 G) (S N : ℕ) : auxDef_521 S N ≤ G^[S] N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    have hN : (N + 1) * N ≤ G N := by
      have := aux_le_lem_4 hG N
      nlinarith
    show max N (auxDef_521 S ((N + 1) * N)) ≤ G^[S + 1] N
    rw [Function.iterate_succ_apply]
    exact max_le ((aux_sym_582 hG (S + 1) N).trans_eq (Function.iterate_succ_apply G S N))
      ((ih _).trans (hG.1.iterate S hN))

theorem aux_le_lem_9410 (hG : aux_sym_8606 G) (s n k : ℕ) :
    auxDef_521 ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n ≤ aux_sym_1727 G (s + n + k) := by
  set b := s + n + k with hb
  set S := (s + 1) * (n - 1) with hS
  have h_step_4260 := aux_le_lem_4 hG b
  have hnk : n * k ≤ G b := by
    have : n * k ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hx : auxDef_521 S (n * k) ≤ G^[S + 2] b := by
    refine (aux_le_lem_811 hG S _).trans ((hG.1.iterate S hnk).trans ?_)
    rw [← Function.iterate_succ_apply]
    exact aux_le_lem_5421 hG (by omega) b
  have hy : 2 * (s + 1) * n ≤ G^[S + 2] b := by
    have h1 : 2 * (s + 1) * n ≤ 2 * G b := by
      have : (s + 1) * n ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h2 := aux_le_lem_4 hG (G b)
    have h3 : G (G b) ≤ G^[S + 2] b := aux_le_lem_5421 hG (i := 2) (by omega) b
    exact (h1.trans (by nlinarith)).trans h3
  have hsum : auxDef_521 S (n * k) + 2 * (s + 1) * n ≤ G^[S + 3] b := by
    have h2 := aux_le_lem_4 hG (G^[S + 2] b)
    rw [Function.iterate_succ_apply']
    nlinarith
  have aux_sym_6639 : S + 3 ≤ G^[99] b := by
    have : S ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
    refine le_trans ?_ (aux_le_lem_5421 hG (i := 1) (by omega) b)
    show S + 3 ≤ G b
    nlinarith
  exact hsum.trans (aux_le_lem_5421 hG aux_sym_6639 b)

end AuxNs3801

open AuxNs3801 in
theorem aux_lem_22695 : AuxNs3801 := by
  intro clear G G' aux_sym_5952 s n k hn
  refine ⟨aux_sym_5167.aux_sym_10678.AuxNs3439.auxDef_521 ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n,
    (aux_le_lem_9410 aux_sym_5952.1 s n k).trans (aux_sym_5952.2 _), ?_⟩
  intro p _ hp K _ _ _ Q h_step_17208 h_step_17065
  exact mvpoly_sum_ne_zero_of_prime_lem clear hn (fun p _ hp' => aux_sym_5167.aux_sym_10678.AuxNs3439.aux_lem_16768 _ _ p hp') p hp K Q h_step_17208 h_step_17065

end aux_sym_5167.V.aux_sym_7037.AuxNs207
