import Proofs.MvPolynomial.MvpolyMatrixSubmodule52

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279
open Finsupp (mapDomain)
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_9078.F (aux_sym_223 aux_sym_4243)
open aux_sym_2832.C (aux_sym_1403 eval_eq_of_complex_lem_14)
variable {A κ κ' ι : Type} {X W : Set A} {φ : A → κ → ℂ} {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ}

theorem lift (c : aux_sym_223 X (aux_sym_4243 φ) W) (h : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) : aux_sym_223 X (aux_sym_4243 φ') W := aux_sym_9434.2 ⟨(aux_sym_9434.1 c).1, fun p a b => by
  obtain ⟨n, P, hP, z, z0⟩ := (aux_sym_9434.1 c).2 p a b
  obtain ⟨m, μ, m0, k⟩ := h p a
  choose Q hQ aux_sym_1855 using k
  have e : ∀ q ∈ X, eval (φ' q) (bind₁ Q P) = μ q ^ n * eval (φ q) P := fun q u => by
    rw [aux_sym_2832.eval_eq_lem_132, ← aux_sym_4804.aux_lem_5346 hP]
    exact congrArg (eval · P) (funext fun i => aux_sym_1855 i q u)
  exact ⟨_, bind₁ Q P, hP.aeval _ hQ, fun q w => by rw [e q ((aux_sym_9434.1 c).1 w), z q w, mul_zero],
    (e p a).trans_ne (mul_ne_zero (pow_ne_zero _ m0) z0)⟩⟩
theorem aux_sym_5283 (c : aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (φ p) (ψ p)) W) (h : ∀ p ∈ X, φ' p ≠ 0 ∧ ψ p ≠ 0 ∧ ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧
    ∀ i, ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) :
    aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (φ' p) (ψ p)) W := lift c fun p a => by
  obtain ⟨u, v, m, μ, m0, k⟩ := h p a
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  refine ⟨m + 1, fun q => ψ q j ^ m * φ' q i ^ 1 * μ q, mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) m0, fun t => ?_⟩
  obtain ⟨Q, hQ, aux_sym_1855⟩ := k t.1
  obtain ⟨G, hG, e⟩ := aux_sym_287 {()} (fun _ => Q) (fun _ => MvPolynomial.X t.2) (fun _ _ => ⟨hQ, isHomogeneous_X _ _⟩) i j
  exact ⟨G, hG, fun q w => by rw [e, Finset.sum_singleton, aux_sym_1855 q w, eval_X, aux_sym_5862]; ring⟩
theorem aux_lem_11904 (c : aux_sym_223 X (aux_sym_4243 φ) W) (h : ∀ p ∈ X, ψ p ≠ 0) : aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (φ p) (ψ p)) W := lift c fun p a =>
  let ⟨j, v⟩ := Function.ne_iff.1 (h p a)
  ⟨1, fun q => ψ q j, v, fun i => ⟨MvPolynomial.X (i, j), isHomogeneous_X _ _, fun _ _ => (eval_X _).trans (mul_comm _ _)⟩⟩
theorem of_complex_lem_430 {v : κ → ℂ} (c : aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 v (ψ p)) W) : aux_sym_223 X (aux_sym_4243 ψ) W := lift c fun _ _ =>
  ⟨1, 1, one_ne_zero, fun i => ⟨C (v i.1) * MvPolynomial.X i.2, isHomogeneous_C_mul_X _ _, fun _ _ => by simp⟩⟩
theorem aux_sym_205 {v : κ → ℂ} (v0 : v ≠ 0) (h : ∀ p ∈ X, φ p ≠ 0) : aux_sym_223 X (aux_sym_4243 φ) {p ∈ X | aux_sym_5591 v (φ p)} :=
  aux_sym_9434.2 ⟨fun _ h => h.1, fun p a b => by_contra fun c => by
    obtain ⟨i, u⟩ := Function.ne_iff.1 v0
    have e : φ p = (φ p i / v i) • v := _root_.funext fun j => by_contra fun n => c ⟨1, C (v i) * MvPolynomial.X j - C (v j) * MvPolynomial.X i,
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun q ⟨_, s, _, w⟩ => by
        simp only [w, map_sub, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]; ring, fun z => n (by
        simp only [map_sub, map_mul, eval_C, eval_X] at z
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff u]
        linear_combination z)⟩
    exact b ⟨a, _, fun z => h p a (by rw [e, z, zero_smul]), e⟩⟩
theorem aux_mem_lem_1626 (c : aux_sym_223 X (aux_sym_4243 φ) W) {p q : A} (m : p ∈ W) (a : q ∈ X) (h : aux_sym_5591 (φ p) (φ q)) : q ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  exact ⟨a, fun f u => (aux_sym_2832.aux_lem_28813 (s u) h).2 (m.2 f u)⟩
theorem aux_lem_29706 {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} (D : aux_sym_2832.AuxNs462 g r M 𝔲) (t : A → aux_sym_3628 (g + r)) (h : ∀ p ∈ X, aux_sym_2832.co M (t p) ≠ 0 ∧ ψ p ≠ 0)
    (c : aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (D.θ (t p)) (ψ p)) W) : aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (aux_sym_2832.co M (t p)) (ψ p)) W :=
  let ⟨N, hN⟩ := aux_sym_2832.C.aux_eq_lem_16590 D
  aux_sym_5283 c fun p a => ⟨(h p a).1, (h p a).2, N, 1, one_ne_zero, fun i =>
    ⟨monomial (D.α i) 1, isHomogeneous_monomial _ (hN i), fun _ _ => eval_eq_of_complex_lem_14 _ _ _⟩⟩
variable (x : AuxStruct44) {D E : AuxStruct54} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : auxDef_688 e) {M : ℕ} (aux_sym_9946 : 3 ∣ M)
include x h aux_sym_9946
theorem of_complex_lem_914 {w : ℕ} {f f' : aux_sym_3583 D.n ℝ → ℂ} (u : D.AuxStruct153 M w f) (u' : D.AuxStruct153 M w f') :
    E.AuxStruct153 M w fun z => f (fun i => z (e (.inl i))) * f' fun i => z (e (.inr i)) :=
  ⟨aux_sym_10665.P.aux_sym_9876 ((aux_sym_10665.P.aux_sym_10006 E).mul_mem (x := fun z => f fun i => z (e (.inl i))) (y := fun z => f' fun i => z (e (.inr i)))
    (mem_of_complex_lem_82 h x.ch u.1) (mem_of_complex_lem_200 h x.ch u'.1)) fun _ _ => rfl, fun γ g z b => by
    obtain ⟨α, a, β, a', rfl⟩ := (aux_iff_lem_81 h x.lv aux_sym_9946 γ).1 g
    obtain ⟨y, y', rfl⟩ := aux_sym_1815 e z
    obtain ⟨c, c'⟩ := (aux_iff_lem_1557 h y y').1 b
    dsimp only
    rw [aux_eq_lem_1239, aux_eq_lem_4363, aux_eq_lem_14707, aux_eq_lem_4363, aux_eq_lem_14707, aux_lem_32126, complex_eq_lem_499 h x.ch c c', u.2 α a y c, u'.2 β a' y' c']
    ring⟩
theorem of_complex_lem_152 [Fintype κ] [Fintype κ'] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {Θ : aux_sym_3583 E.n ℝ → κ' → ℂ} {𝒯 𝒮} (B : D.Base M θ 𝒯) (B₂ : E.Base M Θ 𝒮)
    (y y' : A → aux_sym_3583 D.n ℝ) (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D.X ∧ ψ p ≠ 0)
    (c : aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (aux_sym_5862 (θ (y p)) (θ (y' p))) (ψ p)) W) : aux_sym_223 X (aux_sym_4243 fun p => aux_sym_5862 (Θ (aux_sym_5035 e (y p) (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := aux_sym_9434.1 c
  obtain ⟨k, -, aux_sym_4002⟩ := B.full
  obtain ⟨l, aux_sym_7933, aux_sym_9634⟩ := B₂.full
  have m := fun p a => (aux_iff_lem_1557 h _ _).2 ⟨(hy p a).1, (hy p a).2.1⟩
  refine aux_sym_60 (fun p => aux_sym_5862 (θ (y p)) (θ (y' p))) s fun p a b => ?_
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  refine ⟨B₂.model.ne _ (m p a), (hy p a).2.2, (P ^ l).support, fun d => (P ^ l).coeff d, j * l, k * j, 1, one_ne_zero,
    fun d w => ⟨of_mvpoly_lem_291 (hP.pow _) w, ?_⟩, fun q w => by rw [← eval_eq_of_complex_lem_21, map_pow, z q w, zero_pow aux_sym_7933.ne'],
    by rw [← eval_eq_of_complex_lem_21, map_pow]; exact pow_ne_zero _ z0⟩
  have f : ∀ π : κ × κ → κ, D.AuxStruct153 M (k * (j * l)) fun u => aux_sym_1403 (θ u) (mapDomain π (mapDomain Prod.fst d)) := fun π => (aux_sym_4002 _ _).2
    ⟨_, isHomogeneous_monomial 1 ((aux_lem_17285 _ _).trans ((aux_lem_17285 _ d).trans (of_mvpoly_lem_291 (hP.pow _) w))), fun _ _ => by rw [eval_eq_of_complex_lem_14, one_mul]⟩
  have f := of_complex_lem_914 x h aux_sym_9946 (f Prod.fst) (f Prod.snd)
  rw [show k * (j * l) = l * (k * j) by ring] at f
  obtain ⟨Q, hQ, aux_sym_1855⟩ := (aux_sym_9634 _ _).1 f
  exact ⟨Q, hQ, fun q w => by rw [← aux_sym_1855 _ (m q w), aux_eq_lem_4363, aux_eq_lem_14707, eq_of_complex_lem_363, Pi.one_apply, one_mul]⟩
end AuxNs1671.T
