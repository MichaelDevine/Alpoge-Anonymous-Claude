module
public import Proofs.MatrixLinear.MatrixLinearNs88SubmoduleAbsMem
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section

namespace Arithmetic2.MatrixLinearNs88

open MvPolynomial Cardinal

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem sum_prod_mem_lem_70 {y : ι → K} {κ : Type} (s : Finset κ) (u : κ → K) (n : κ → ℕ)
    (hu : ∀ i ∈ s, u i ∈ abs_exists_lem_108 B y (n i)) : ∏ i ∈ s, u i ∈ abs_exists_lem_108 B y (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    unfold abs_exists_lem_108
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact matrix_linear_mem_lem_2338 (hu a (Finset.mem_insert_self a s))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem matrix_linear_mem_lem_196 {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ abs_exists_lem_108 B y m) (k : ℕ) :
    s ^ k ∈ abs_exists_lem_108 B y (m * k) := by
  unfold abs_exists_lem_108 at hs ⊢
  rw [pow_mul]
  exact Submodule.pow_mem_pow _ hs k

theorem matrix_linear_le_lem_1682 [FaithfulSMul B K] {y : ι → K} (hy : ∀ a, y a ≠ 0) {C : ℕ}
    (h : ∀ m, 0 < m → Module.rank B (abs_exists_lem_108 B y m) ≤ (C * m ^ g : ℕ)) (c : ι) :
    Algebra.trdeg B (artin_galois_eq_lem_7100 B y c) ≤ g := by
  have hinj := FaithfulSMul.algebraMap_injective B K
  have : Nontrivial B := (algebraMap B K).domain_nontrivial
  have : FaithfulSMul B (artin_galois_eq_lem_7100 B y c) := by
    refine (faithfulSMul_iff_algebraMap_injective B (artin_galois_eq_lem_7100 B y c)).2 fun a b hab => hinj ?_
    simpa using congrArg Subtype.val hab
  obtain ⟨κ, x, hx⟩ := exists_isTranscendenceBasis'.{0} B (artin_galois_eq_lem_7100 B y c)
  rw [← hx.cardinalMk_eq_trdeg]
  by_contra hlt
  rw [not_le] at hlt
  have hle : #(Fin (g + 1)) ≤ #κ := by
    rw [Cardinal.mk_fin, Nat.cast_succ, ← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt hlt
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
  let t : Fin (g + 1) → K := fun i => (x (f i) : K)
  have hti : AlgebraicIndependent B t :=
    (hx.1.comp f f.injective).map' (f := (artin_galois_eq_lem_7100 B y c).val) Subtype.val_injective
  have hmem : ∀ i, t i ∈ artin_galois_eq_lem_7100 B y c := fun i => (x (f i)).2
  choose Nf h_step_hyp_60142 using fun i => matrix_linear_le_lem_2384 hy (hmem i)
  obtain ⟨N, hN1, h_step_hyp_28792⟩ : ∃ N, 1 ≤ N ∧ ∀ i, t i * y c ^ N ∈ abs_exists_lem_108 B y N :=
    ⟨1 + ∑ i, Nf i, le_add_right le_rfl, fun i => h_step_hyp_60142 i _
      (le_add_left (Finset.single_le_sum (fun j _ => Nat.zero_le (Nf j)) (Finset.mem_univ i)))⟩
  obtain ⟨A, hA⟩ : ∃ A, A = C * (N * (g + 1)) ^ g := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = A + 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = N * (g + 1) * d := ⟨_, rfl⟩
  have h_lt_hyp_2154 : 0 < M := by
    rw [hM]
    exact Nat.mul_pos (Nat.mul_pos hN1 (Nat.succ_pos g)) (by omega)
  let φ : (Fin (g + 1) → Fin d) → Fin (g + 1) →₀ ℕ :=
    fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  have hφ : Function.Injective φ := by
    intro e e' he
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have zmodDef_48 : ∀ e, aeval t (monomial (φ e) (1 : B)) = ∏ i, t i ^ (e i : ℕ) := by
    intro e
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  have h_step_hyp_22144 : ∀ e, aeval t (monomial (φ e) (1 : B)) * y c ^ M ∈ abs_exists_lem_108 B y M := by
    intro e
    have hS : N * ∑ i, (e i : ℕ) ≤ M := by
      rw [hM, mul_assoc]
      refine Nat.mul_le_mul_left N ?_
      calc ∑ i, (e i : ℕ) ≤ ∑ _i : Fin (g + 1), d := Finset.sum_le_sum fun i _ => (e i).isLt.le
        _ = (g + 1) * d := by simp
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, (t i * y c ^ N) ^ (e i : ℕ) ∈ abs_exists_lem_108 B y (N * ∑ i, (e i : ℕ)) := by
      rw [Finset.mul_sum]
      exact sum_prod_mem_lem_70 _ _ _ fun i _ => matrix_linear_mem_lem_196 (h_step_hyp_28792 i) _
    have heq : aeval t (monomial (φ e) (1 : B)) * y c ^ M =
        (∏ i, (t i * y c ^ N) ^ (e i : ℕ)) * y c ^ (M - N * ∑ i, (e i : ℕ)) := by
      rw [zmodDef_48]
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        ← Finset.mul_sum, mul_assoc, ← pow_add, Nat.add_sub_cancel' hS]
    rw [heq]
    have := matrix_linear_mem_lem_2338 mvpoly_poly_tot_deg_le_lem_206 (submodule_mem_lem_34 (B := B) y c (M - N * ∑ i, (e i : ℕ)))
    rwa [Nat.add_sub_cancel' hS] at this
  have hli : LinearIndependent B fun e => aeval t (monomial (φ e) (1 : B)) * y c ^ M := by
    have h1 : LinearIndependent B fun e => (monomial (φ e) (1 : B) : MvPolynomial (Fin (g + 1)) B) := by
      have := (basisMonomials (Fin (g + 1)) B).linearIndependent.comp φ hφ
      rwa [coe_basisMonomials] at this
    have det_exists_lem_30 : LinearMap.ker ((LinearMap.mulRight B (y c ^ M)).comp (aeval t).toLinearMap) = ⊥ := by
      refine LinearMap.ker_eq_bot.2 fun p q hpq => hti ?_
      exact mul_right_cancel₀ (pow_ne_zero M (hy c)) hpq
    exact h1.map' _ det_exists_lem_30
  let w : (Fin (g + 1) → Fin d) → abs_exists_lem_108 B y M := fun e => ⟨_, h_step_hyp_22144 e⟩
  have hw : LinearIndependent B w := LinearIndependent.of_comp (abs_exists_lem_108 B y M).subtype hli
  have hcard := hw.cardinal_le_rank.trans (h M h_lt_hyp_2154)
  rw [Cardinal.mk_fintype, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_le] at hcard
  have h2 : C * M ^ g = A * d ^ g := by
    rw [hM, hA, mul_pow]
    ring
  have h3 : d ^ (g + 1) = A * d ^ g + d ^ g := by
    rw [pow_succ, hd]
    ring
  have h4 : 0 < d ^ g := Nat.pow_pos (by omega)
  rw [h2, h3] at hcard
  omega

end Arithmetic2.MatrixLinearNs88
