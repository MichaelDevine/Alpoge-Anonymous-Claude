import Proofs.Convex.ConvexIntermediateFieldMvpoly
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.AuxNs6211.aux_sym_8015
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial K
open aux_sym_10665.P (aux_sym_8275 aux_sym_9938 aux_sym_10662 aux_sym_1428 aux_sym_4150)
variable {κ μ ι : Type} {N k j e b : ℕ}

theorem aux_decl_365 {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, aux_sym_2832.aux_lem_5346 (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]
theorem eq_of_complex_finset_lem_4 (𝒯 : Finset (Finset κ)) (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) : aux_sym_529 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • aux_sym_529 𝒯 j x v := by
  ext ⟨p, i | a⟩ <;> simp only [aux_sym_529, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem aux_lem_20678 (Ψ : MvPolynomial (κ ⊕ Option μ) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : μ → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp
section
variable {D : AuxStruct54} {u : aux_sym_3583 D.n ℝ → Fin N → μ → ℂ} {α β : aux_sym_5527 D.n} {p q r : Fin N} (cn : aux_sym_10665.auxDef_10560) (a : auxDef_4889 D.L D.y₀ β)
include cn a
theorem aux_lem_29333 (h : aux_sym_8306 D k u α p q) (h' : aux_sym_8306 D k u β q r) : aux_sym_8306 D k u (α * β) p r := fun y m => by
  rw [aux_sym_10662, h _ (aux_sym_9938 a m), h' y m, aux_sym_1428, (aux_sym_8275 cn a m).2.1, smul_smul, mul_pow]
theorem aux_eq_lem_5977 (i : Function.Injective (u D.y₀)) (h : aux_sym_8306 D k u β p q) (h' : aux_sym_8306 D k u β p r) : q = r :=
  i (smul_right_injective _ (pow_ne_zero k (aux_sym_8275 cn a aux_sym_4150).1) ((h _ aux_sym_4150).symm.trans (h' _ aux_sym_4150)))
theorem aux_lem_25809 (h : aux_sym_8306 D k u β⁻¹ p q) : aux_sym_8306 D k u β q p := fun y m => by
  have e := h _ (aux_sym_9938 a m)
  rw [← aux_sym_10662, inv_mul_cancel, aux_sym_10665.P.aux_sym_324] at e
  rw [e, smul_smul, ← mul_pow, mul_comm, ← (aux_sym_8275 cn a m).2.1, ← aux_sym_1428, inv_mul_cancel, show aux_sym_10665.aux_sym_364 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    aux_sym_10665.P.aux_eq_lem_13875 cn m, one_pow, one_smul]
omit a in
theorem aux_sym_1759 : aux_sym_8306 D k u 1 p p := fun y m => by
  rw [aux_sym_10665.P.aux_sym_324, show aux_sym_10665.aux_sym_364 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, aux_sym_10665.P.aux_eq_lem_13875 cn m, one_pow, one_smul]
end
variable {r m : ℕ} (B : aux_sym_6058 b) (l : r + j + N + m ≤ b) {Y : Set (Fin r → ℂ)} (d : aux_sym_7604 b (· ∈ Y))
include B l d
theorem complex_option_ne_zero_of_mvpoly_lem (𝒯 : Finset (Finset (Fin r))) {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (h : AuxNs30 b Φ) :
    aux_sym_7604 (A 1 b) fun z : {p // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
      ∀ p : {p // {p} ∈ 𝒯}, (∀ i, z (p, .inl i) = c * (x p ^ j * x i)) ∧ ∀ a, z (p, .inr a) = c * (x p * v a) := by
  have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : aux_sym_2733 (aux_sym_4813 B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : aux_sym_2733 (aux_sym_4813 B) j 0 := ⟨by change _ ≤ b; omega⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) d).comp
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 B) h
  exact aux_lem_3209 B
theorem complex_option_ne_zero_lem : aux_sym_7604 (A 1 b) fun c : aux_sym_5412 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ => ∀ x : Fin r → ℂ, x ∈ Y → ∃ u : Fin N → Fin m → ℂ,
    (∀ p q, u p = u q → p = q) ∧ ∀ (s : ℂ) (w : Fin r ⊕ Option (Fin m) → ℂ), s ≠ 0 → (∀ i, w (.inl i) = s * x i) →
      eval w (aux_sym_9551 c) = ∏ q, (w (.inr none) - ∑ a, w (.inr (some a)) * (s ^ j * u q a)) := by
  have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : aux_sym_2733 (aux_sym_4813 B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : aux_sym_2733 (aux_sym_4813 B) j 0 := ⟨by change _ ≤ b; omega⟩
  have : aux_sym_2733 (aux_sym_4813 B) N 0 := ⟨by change _ ≤ b; omega⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) d).comp
  exact aux_lem_3209 B
end aux_sym_4729.AuxNs6211.aux_sym_8015
