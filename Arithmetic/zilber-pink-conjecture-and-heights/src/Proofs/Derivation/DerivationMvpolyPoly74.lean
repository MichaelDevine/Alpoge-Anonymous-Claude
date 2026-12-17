import Proofs.Derivation.DerivationMvpolyPolyDefs4
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq16

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.aux_sym_7103.aux_sym_6279
open Matrix MvPolynomial aux_sym_6671
variable {Ω ι τ : Type} [CommRing Ω] [Algebra ℂ Ω] [Fintype ι] [Fintype τ] {N e : ℕ} (aux_sym_6930 : aux_sym_6671.aux_sym_7103.aux_sym_6662 Ω N) (G v : ι → Ω)
  {f : MvPolynomial ι ℂ}

def aux_sym_3308 (f : MvPolynomial ι ℂ) : Ω := ∑ t, aeval G (pderiv t f) * v t
theorem aux_lem_16951 (f g : MvPolynomial ι ℂ) : aux_sym_3308 G v (f + g) = aux_sym_3308 G v f + aux_sym_3308 G v g := by
  simp only [aux_sym_3308, map_add, add_mul, Finset.sum_add_distrib]
theorem aux_lem_28156 (f g : MvPolynomial ι ℂ) : aux_sym_3308 G v (f * g) = aeval G f * aux_sym_3308 G v g + aeval G g * aux_sym_3308 G v f := by
  simp only [aux_sym_3308, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem aux_lem_24532 (i : ι) : aux_sym_3308 G v (X i) = v i := by
  classical
  simp [aux_sym_3308, pderiv_X, Pi.single_apply, apply_ite (aeval G)]
theorem eq_of_mvpoly_complex_lem_6 (u : τ → ι) (f : MvPolynomial τ ℂ) : aux_sym_3308 G v (rename u f) = aux_sym_3308 (G ∘ u) (v ∘ u) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [aux_sym_3308]
  | add p q hp hq => rw [map_add, aux_lem_16951, aux_lem_16951, hp, hq]
  | mul_X p j hp => rw [map_mul, rename_X, aux_lem_28156, aux_lem_28156, hp, aux_lem_24532, aux_lem_24532, aeval_rename, aeval_X, aeval_X]; rfl
theorem aeval_eq_of_derivation_mvpoly_lem_5 (d : Derivation ℂ Ω Ω) (f : MvPolynomial ι ℂ) : aux_sym_3308 G (fun t => d (G t)) f = d (aeval G f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [aux_sym_3308]
  | add p q hp hq => rw [aux_lem_16951, hp, hq, map_add, map_add]
  | mul_X p j hp => rw [aux_lem_28156, hp, aux_lem_24532, map_mul, aeval_X, Derivation.leibniz]; rfl
def aux_sym_7230 (a : Fin (N + 1)) (x : Ω) : Ω := (Fin.cons x fun p => aux_sym_6930.d p x : Fin (N + 1) → Ω) a
variable {G v}
theorem row (h : f.IsHomogeneous e) (z : aeval G f = 0) (a : Fin (N + 1)) : aux_sym_3308 G (fun t => aux_sym_7230 aux_sym_6930 a (G t)) f = 0 := by
  refine Fin.cases ?_ (fun p => (aeval_eq_of_derivation_mvpoly_lem_5 G (aux_sym_6930.d p) f).trans (by rw [z, map_zero])) a
  have := congrArg (aeval G) h.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, map_nsmul, z, smul_zero, mul_comm (G _)] at this
  exact this
theorem aux_lem_361 [IsDomain Ω] {b : Fin (N + 1) → ι} (aux_sym_6589 : ∀ e (f : MvPolynomial ι ℂ), f.IsHomogeneous e → aeval G f = 0 → aux_sym_3308 G v f = 0)
    (h0 : ∀ r, v (b r) = 0) (d : (aux_sym_6930.aux_sym_9735 (G ∘ b)).det ≠ 0) {t : ι} (n : v t ≠ 0) (e : ℕ) : ∀ f : MvPolynomial (Option (Fin (N + 1))) ℂ,
      f.IsHomogeneous e → aeval (fun o : Option _ => G (o.elim t b)) f = 0 → f = 0 := by
  induction e with
  | zero =>
    intro F h1 h2
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h1.totalDegree_le)] at h2 ⊢
    simpa using h2
  | succ e ih =>
    intro F h1 h2
    have a0 : aeval (fun o : Option _ => G (o.elim t b)) (pderiv none F) = 0 := by
      have := aux_sym_6589 _ (rename (fun o : Option _ => o.elim t b) F) h1.rename_isHomogeneous ((aeval_rename _ _ _).trans h2)
      rw [eq_of_mvpoly_complex_lem_6, aux_sym_3308, Fintype.sum_option] at this
      simp only [Function.comp_apply, Option.elim, h0, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right n
    have a1 := eq_zero_of_vecMul_eq_zero d (v := fun r => aeval (fun o : Option _ => G (o.elim t b)) (pderiv (some r) F))
      (funext fun a => by
        have := row aux_sym_6930 h1 h2 a
        rw [aux_sym_3308, Fintype.sum_option, a0, zero_mul, zero_add] at this
        exact this)
    have a2 : ∀ o, pderiv o F = 0 := fun o => ih _ h1.pderiv (Option.rec a0 (congrFun a1) o)
    have aux_sym_538 := h1.sum_X_mul_pderiv
    simp only [a2, mul_zero, Finset.sum_const_zero] at aux_sym_538
    exact (smul_eq_zero.1 aux_sym_538.symm).resolve_left e.succ_ne_zero
omit [Fintype ι] in
theorem aux_sym_158 {p : ι → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • p) f = 0) (e : ℕ) : eval p (homogeneousComponent e f) = 0 := by
  rcases lt_or_ge f.totalDegree e with l | l
  · rw [homogeneousComponent_eq_zero _ _ l, map_zero]
  have : ∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial i (eval p (homogeneousComponent i f)) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s n => by
      have := h s n
      rw [← sum_homogeneousComponent f, map_sum] at this
      simp only [aux_sym_4804.aux_lem_5346 (homogeneousComponent_isHomogeneous _ f), mul_comm (s ^ _)] at this
      simpa only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_finset_sum, Polynomial.eval_monomial] using this)
  replace this := congrArg (·.coeff e) this
  simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le l)),
    Polynomial.coeff_zero] using this
variable [IsDomain Ω] {b : Fin (N + 1) → ι} {Z : (ι → ℂ) → Prop} (c : ∀ p, Z p → ∀ s : ℂ, s ≠ 0 → Z (s • p))
  (hG : ∀ e (f : MvPolynomial ι ℂ), f.IsHomogeneous e → (aeval G f = 0 ↔ ∀ p, Z p → eval p f = 0)) (d : (aux_sym_6930.aux_sym_9735 (G ∘ b)).det ≠ 0)
  {P : MvPolynomial ι ℂ} {Q : ι → Fin (N + 1) → MvPolynomial ι ℂ}
theorem aux_sym_378 (P : Ω) (Q : ι → Fin (N + 1) → Ω) (x : ι → Ω) (f) : aux_sym_3308 G (fun t => P * x t - ∑ r, Q t r * x (b r)) f =
    P * aux_sym_3308 G x f - ∑ r, (∑ t, aeval G (pderiv t f) * Q t r) * x (b r) := by
  simp only [aux_sym_3308, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_left_comm P, mul_assoc]
  rw [Finset.sum_comm]
include c hG
theorem aux_sym_294 {M : Type} [AddCommGroup M] (φ : MvPolynomial ι ℂ → M) (a : ∀ f g, φ (f + g) = φ f + φ g)
    (k : ∀ e f, f.IsHomogeneous e → aeval G f = 0 → φ f = 0) (z : ∀ p, Z p → eval p f = 0) : φ f = 0 := by
  rw [← sum_homogeneousComponent f]
  exact (map_sum (AddMonoidHom.mk' φ a) _ _).trans (Finset.sum_eq_zero fun e _ => k e _ (homogeneousComponent_isHomogeneous _ _)
    ((hG e _ (homogeneousComponent_isHomogeneous _ _)).2 fun p u => aux_sym_158 (fun s n => z _ (c p u s n)) e))
theorem aux_decl_255 (z : ∀ p, Z p → eval p f = 0) : aeval G f = 0 := aux_sym_294 c hG _ (map_add _) (fun _ _ _ k => k) z
include d
theorem aux_decl_354 {j : ℕ} (hP : P.IsHomogeneous j ∧ ∀ t r, (Q t r).IsHomogeneous j)
    (p1 : ∀ t a, aeval G P * aux_sym_7230 aux_sym_6930 a (G t) = ∑ r, aeval G (Q t r) * aux_sym_7230 aux_sym_6930 a (G (b r))) (p) (z : Z p) :
    (∀ f, (∀ p, Z p → eval p f = 0) → ∀ r, ∑ t, eval p (pderiv t f) * eval p (Q t r) = 0) ∧
      ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0 := by
  refine ⟨fun f u r => aux_sym_294 c hG (fun f => ∑ t, eval p (pderiv t f) * eval p (Q t r)) (fun f g => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]) (fun e f o k => ?_) u, fun s r => ?_⟩
  · have := (hG _ _ (IsHomogeneous.sum Finset.univ _ _ fun t _ => (o.pderiv (i := t)).mul (hP.2 t r))).1 (by
      simp only [map_sum, map_mul]
      refine congrFun (eq_zero_of_vecMul_eq_zero d (v := fun r => ∑ t, aeval G (pderiv t f) * aeval G (Q t r))
        (funext fun a => ?_)) r
      have := aux_sym_378 (G := G) (b := b) (aeval G P) (fun t r => aeval G (Q t r)) (fun t => aux_sym_7230 aux_sym_6930 a (G t)) f
      simp only [p1, sub_self, row aux_sym_6930 o k a, mul_zero, zero_sub] at this
      exact neg_eq_zero.1 (this.symm.trans (by simp [aux_sym_3308]))) p z
    simpa only [map_sum, map_mul] using this
  · have := (hG j (Q (b s) r - if s = r then P else 0) ((hP.2 _ _).sub (by
      split_ifs; exacts [hP.1, isHomogeneous_zero _ _ _]))).1 (congrFun (eq_zero_of_vecMul_eq_zero d
        (v := fun r => aeval G (Q (b s) r - if s = r then P else 0)) (funext fun a => by
          simp only [vecMul, dotProduct, map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite (aeval G), map_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, if_true]
          exact sub_eq_zero.2 (p1 _ a).symm)) r) p z
    rwa [map_sub, sub_eq_zero, apply_ite (eval p), map_zero] at this
theorem aux_decl_257 {𝓕 : MvPolynomial ι ℂ → Prop} (gen : ∀ J : Ideal (MvPolynomial ι ℂ), (∀ f, 𝓕 f → (∀ p, Z p → eval p f = 0) → f ∈ J) →
      ∀ f, (∀ p, Z p → eval p f = 0) → f ∈ J) (x1 : ∀ p, Z p → (∀ f, 𝓕 f → (∀ p, Z p → eval p f = 0) →
      ∀ r, ∑ t, eval p (pderiv t f) * eval p (Q t r) = 0) ∧ ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0) (t a)
    (al : ∃ e, ∃ f : MvPolynomial (Option (Fin (N + 1))) ℂ, f ≠ 0 ∧ f.IsHomogeneous e ∧ aeval (fun o : Option _ => G (o.elim t b)) f = 0) :
    aeval G P * aux_sym_7230 aux_sym_6930 a (G t) = ∑ r, aeval G (Q t r) * aux_sym_7230 aux_sym_6930 a (G (b r)) := sub_eq_zero.1 (by_contra fun q => by
  obtain ⟨e, f, aux_sym_1305, f1, f2⟩ := al
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, v = fun t => aeval G P * aux_sym_7230 aux_sym_6930 a (G t) - ∑ r, aeval G (Q t r) * aux_sym_7230 aux_sym_6930 a (G (b r)) := ⟨_, rfl⟩
  refine aux_sym_1305 (aux_lem_361 aux_sym_6930 (v := v) (fun e f o k => ?_) (fun s => ?_) d (aux_sym_6589 ▸ q) e f f1 f2)
  · refine (gen ⟨⟨⟨{f | aeval G f = 0 ∧ aux_sym_3308 G v f = 0}, fun u w => ⟨by rw [map_add, u.1, w.1, add_zero],
      by rw [aux_lem_16951, u.2, w.2, add_zero]⟩⟩, map_zero _, by simp [aux_sym_3308]⟩, fun g f u => ⟨by rw [smul_eq_mul, map_mul, u.1, mul_zero],
        by rw [smul_eq_mul, aux_lem_28156, u.1, u.2, mul_zero, zero_mul, add_zero]⟩⟩ (fun f u w => ⟨aux_decl_255 c hG w, ?_⟩) f ((hG e f o).1 k)).2
    rw [aux_sym_6589, aux_sym_378 (x := fun t => aux_sym_7230 aux_sym_6930 a (G t)), aux_sym_294 c hG _ (aux_lem_16951 G _) (fun _ _ o k => row aux_sym_6930 o k a) w, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun r _ => mul_eq_zero_of_left ?_ _
    simpa only [map_sum, map_mul] using aux_decl_255 c hG (f := ∑ t, pderiv t f * Q t r) fun p z => by
      simpa only [map_sum, map_mul] using (x1 p z).1 f u w r
  · have : ∀ r, aeval G (Q (b s) r) = if s = r then aeval G P else 0 := fun r => by
      have := aux_decl_255 c hG (f := Q (b s) r - if s = r then P else 0) fun p z => by
        rw [map_sub, (x1 p z).2, apply_ite (eval p), map_zero, sub_self]
      rwa [map_sub, sub_eq_zero, apply_ite (aeval G), map_zero] at this
    simp only [aux_sym_6589, this, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self])
end aux_sym_4729.aux_sym_7103.aux_sym_6279
