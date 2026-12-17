module
public import Proofs.NumberField.NumberFieldMvpolyPoly96

@[expose] public section

noncomputable section

namespace AuxNs3019

open MvPolynomial AuxNs5658

def auxDef_1830 : AuxNs5658 ℚ 2 where
  form := ![X 0 ^ 2 + X 1 ^ 2, X 1 ^ 2]
  homogeneous := by
    intro e
    fin_cases e
    · exact (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)
    · exact isHomogeneous_X_pow 1 2
  aux_sym_9625 := by
    intro x h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    funext e
    fin_cases e
    · simpa [h1] using h0
    · simpa using h1

variable {F : Type} [Field F] {d : ℕ} (f : AuxNs5658 F d)

theorem aeval_eq_lem_121 (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    (fun e => aeval x (f.mvpolyDef_14 i e)) = f.aevalDef_9^[i] x := by
  induction i with
  | zero => funext e; simp [mvpolyDef_14]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext e
    simp only [mvpolyDef_14, aevalDef_9, aeval_bind₁]

theorem aux_ne_zero_lem_1086 (i : ℕ) {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    f.aevalDef_9^[i] x ≠ 0 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (f.aux_sym_9625 _ fun e => congrFun h e)

theorem aux_lem_5505 (i : ℕ) (e : Fin 2) : (f.mvpolyDef_14 i e).IsHomogeneous (d ^ i) := by
  induction i generalizing e with
  | zero => simpa [mvpolyDef_14] using isHomogeneous_X F e
  | succ i ih =>
    have := (f.homogeneous e).aeval (f.mvpolyDef_14 i) ih
    simpa [mvpolyDef_14, pow_succ, aeval_eq_bind₁] using this

theorem aeval_eq_lem_45 {A : Type*} [CommRing A] [Algebra F A] (G : MvPolynomial (Fin 2) F) (a : A) :
    Polynomial.aeval a (aux_sym_8476 G) = aeval ![a, 1] G := by
  have h : (fun e => Polynomial.aeval a ((![Polynomial.X, 1] : Fin 2 → Polynomial F) e)) =
      ![a, 1] := by
    ext e; fin_cases e <;> simp
  rw [aux_sym_8476, ← AlgHom.comp_apply, comp_aeval, h]

theorem eval_eq_of_mvpoly_lem_47 (G : MvPolynomial (Fin 2) F) (a : F) : (aux_sym_8476 G).eval a = eval ![a, 1] G := by
  rw [← Polynomial.coe_aeval_eq_eval, aeval_eq_lem_45]
  rfl

theorem eval_eq_lem_43 {K : Type*} [CommRing K] {G : MvPolynomial (Fin 2) K} {m : ℕ}
    (hG : G.IsHomogeneous m) (c : K) (x : Fin 2 → K) : eval (c • x) G = c ^ m * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s 0 + s 1 = m := by
    have := hG (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, ← hs', pow_add]
  ring

namespace AuxNs5658

theorem aux_ne_zero_lem_432 {x : Fin 2 → F} (hx : x ≠ 0) : f.apply x ≠ 0 := by
  intro h
  have h0 := f.aux_sym_9625 (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [MvPolynomial.aeval_algebraMap_apply]
    simpa [apply] using congrArg (algebraMap F (AlgebraicClosure F)) (congrFun h e)
  exact hx (funext fun e => (algebraMap F (AlgebraicClosure F)).injective (by
    simpa using congrFun h0 e))

theorem aux_ne_zero_lem_448 {x : Fin 2 → F} (hx : x ≠ 0) (k : ℕ) : f.apply^[k] x ≠ 0 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact f.aux_ne_zero_lem_432 ih

theorem aux_eq_lem_12403 (c : F) (x : Fin 2 → F) (k : ℕ) :
    f.apply^[k] (c • x) = c ^ d ^ k • f.apply^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext e
    simp only [apply, Pi.smul_apply, smul_eq_mul, eval_eq_lem_43 (f.homogeneous e),
      pow_succ, pow_mul]

end AuxNs5658

theorem aux_lem_17584 (β : F) (i : ℕ) :
    IsCoprime (aux_sym_8476 (f.mvpolyDef_230 β i)) (aux_sym_8476 (f.mvpolyDef_14 i 1)) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
    (K := AlgebraicClosure F) _ _ _).2 ?_
  intro a
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  rw [aeval_eq_lem_45] at h0 h1
  have aux_sym_8036 : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  apply aux_ne_zero_lem_1086 f i aux_sym_8036
  rw [← aeval_eq_lem_121]
  funext e
  fin_cases e
  · simpa [mvpolyDef_230, h1] using h0
  · simpa using h1

end AuxNs3019
