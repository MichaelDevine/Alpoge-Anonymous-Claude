import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixDefs
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly17
import Proofs.Galois.GaloisIntermediateFieldMvpolyMem
import Proofs.Derivation.DerivationMvpolyPoly12
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 16

namespace aux_sym_10004.AuxNs6173
open MvPolynomial IntermediateField Matrix aux_sym_10583
noncomputable section

abbrev aux_sym_10287 (A : Type) [CommRing A] := Derivation ℤ A A
variable {k ι τ Ω A : Type} [Field k] [Field Ω] [CommRing A]

theorem aux_lem_20466 [CharZero Ω] (ρ : A →+* Ω) (δ : A →+ Ω) (hδ : ∀ a b, δ (a * b) = ρ a * δ b + ρ b * δ a)
    (h : ∀ a, ρ a = 0 → δ a = 0) : ∃ E : aux_sym_10287 Ω, ∀ a, E (ρ a) = δ a := by
  obtain ⟨E, hE⟩ := C.aux_decl_782 (RingHom.kerLift ρ) (RingHom.kerLift_injective ρ)
    (QuotientAddGroup.lift (RingHom.ker ρ).toAddSubgroup δ h) (by rintro ⟨a⟩ ⟨b⟩; exact hδ a b)
  exact ⟨.mk' E.f.toIntLinearMap E.mul, fun a => hE (Ideal.Quotient.mk _ a)⟩
theorem eq_zero_of_alg_hom_lem_12 [CharZero Ω] {F : Type} [Field F] [Algebra F Ω] (E : aux_sym_10287 Ω) (h : ∀ c, E (algebraMap F Ω c) = 0) {a : Ω}
    (ha : IsAlgebraic F a) : E a = 0 := by
  haveI := RingHom.charZero (algebraMap F Ω)
  let E' : Derivation F Ω Ω := .mk' ⟨⟨E, map_add E⟩, fun c x => by simp [Algebra.smul_def, h]⟩ E.leibniz
  have := E'.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left
    ((minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F a))
theorem aux_decl_178 [CharZero Ω] [Algebra k Ω] (E : aux_sym_10287 Ω) (h : ∀ c, E (algebraMap k Ω c) = 0) {s : Set Ω} (hs : ∀ a ∈ s, E a = 0)
    {a : Ω} (ha : IsAlgebraic (adjoin k s) a) : E a = 0 := eq_zero_of_alg_hom_lem_12 E (fun ⟨c, hc⟩ => by
  show E c = 0
  induction hc using adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap x => exact h x
  | add x y _ _ a b => simp [a, b]
  | inv x _ a => simp [Derivation.leibniz_inv, a]
  | mul x y _ _ a b => simp [a, b]) ha
def aux_sym_9773 (k₀ : Subfield k) (D : aux_sym_10287 k) : Prop := ∀ c ∈ k₀, D c = 0
theorem AuxNs2883.aux_sym_208 [CharZero k] {k₀ : Subfield k} (h : AuxNs2883 k₀) {c : k} (hc : ∀ D, aux_sym_9773 k₀ D → D c = 0) : c ∈ k₀ :=
  h c (by_contra fun n => by
    obtain ⟨D, hD⟩ := aux_lem_20466 (Polynomial.aeval (R := k₀) c).toRingHom ((Polynomial.aeval c).toLinearMap.comp
      Polynomial.derivative).toAddMonoidHom (fun a b => by simp; ring) fun a e => by simp [transcendental_iff.1 n a e]
    have := hD Polynomial.X
    simp [hc D fun a ha => show D (algebraMap k₀ k ⟨a, ha⟩) = 0 by simpa using hD (Polynomial.C ⟨a, ha⟩)] at this)
theorem mvpoly_coeff_eq_lem_30 (D : aux_sym_10287 k) (τ : Type) : ∃ E : aux_sym_10287 (MvPolynomial τ k), ∀ P α, (E P).coeff α = D (P.coeff α) := by
  classical
  have c : ∀ (P : MvPolynomial τ k) α, (∑ β ∈ P.support, monomial β (D (P.coeff β))).coeff α = D (P.coeff α) := fun P α => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  let f : MvPolynomial τ k →+ MvPolynomial τ k := AddMonoidHom.mk' (fun P => ∑ β ∈ P.support, monomial β (D (P.coeff β)))
    fun a b => MvPolynomial.ext _ _ fun α => by rw [c, MvPolynomial.coeff_add, MvPolynomial.coeff_add, c, c, map_add]
  have c' : ∀ P α, (f P).coeff α = D (P.coeff α) := c
  refine ⟨.mk' f.toIntLinearMap fun a b => MvPolynomial.ext _ _ fun α => ?_, c⟩
  show (f (a * b)).coeff α = (a * f b + b * f a).coeff α
  simp only [mul_comm b, MvPolynomial.coeff_add, coeff_mul, c', map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib,
    mul_comm (D _)]
def aux_decl_368 (D : aux_sym_10287 k) : aux_sym_10287 (MvPolynomial τ k) := (mvpoly_coeff_eq_lem_30 D τ).choose
variable (D : aux_sym_10287 k)
theorem coeff_eq_of_mvpoly_lem_38 (P : MvPolynomial τ k) (α) : (aux_decl_368 D P).coeff α = D (P.coeff α) := (mvpoly_coeff_eq_lem_30 D τ).choose_spec P α
theorem mvpoly_eq_lem_153 (c : k) : aux_decl_368 D (C c : MvPolynomial τ k) = C (D c) := by
  classical
  ext α; simp only [coeff_eq_of_mvpoly_lem_38, coeff_C]; split_ifs <;> simp
theorem mvpoly_eq_zero_lem_49 (i : τ) : aux_decl_368 D (X i : MvPolynomial τ k) = 0 := by
  classical
  ext α; simp only [coeff_eq_of_mvpoly_lem_38, coeff_X]; split_ifs <;> simp
theorem subset_of_mvpoly_lem (P : MvPolynomial τ k) : (aux_decl_368 D P).support ⊆ P.support := fun α h =>
  mem_support_iff.2 fun e => mem_support_iff.1 h (by rw [coeff_eq_of_mvpoly_lem_38, e, map_zero])
theorem of_mvpoly_lem_367 {P : MvPolynomial τ k} {n : ℕ} (h : P.IsHomogeneous n) : (aux_decl_368 D P).IsHomogeneous n := fun _ e =>
  h (mem_support_iff.1 (subset_of_mvpoly_lem D P (mem_support_iff.2 e)))
variable {D} [Algebra k A] {E : aux_sym_10287 A}
theorem aeval_eq_of_mvpoly_alg_hom_lem_8 (h : ∀ c, E (algebraMap k A c) = algebraMap k A (D c)) {y : τ → A} (hy : ∀ i, E (y i) = 0)
    (P : MvPolynomial τ k) : E (aeval y P) = aeval y (aux_decl_368 D P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [mvpoly_eq_lem_153, h]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, hy, mvpoly_eq_zero_lem_49]
theorem aux_decl_49 [Fintype ι] (h : ∀ c, E (algebraMap k A c) = algebraMap k A (D c)) (y : ι → A) (P : MvPolynomial ι k) :
    E (aeval y P) = aeval y (aux_decl_368 D P) + ∑ l, aeval y (pderiv l P) * E (y l) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [mvpoly_eq_lem_153, h]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, mvpoly_eq_zero_lem_49, smul_eq_mul, map_add, pderiv_X, Pi.single_apply, add_mul,
      Finset.sum_add_distrib, mul_ite, apply_ite (aeval y), ite_mul, mul_zero, map_zero, zero_mul, mul_one, map_one,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
    ring
theorem aux_sym_7939.ext [CharZero Ω] [Algebra k Ω] {k₀ : Subfield k} {w : τ → Ω} (h : aux_sym_7939 k₀ w) (hD : aux_sym_9773 k₀ D) :
    ∃ E : aux_sym_10287 Ω, (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ∀ i, E (w i) = 0 := by
  obtain ⟨E, hE⟩ := aux_lem_20466 (aeval (R := k) w).toRingHom ((aeval (R := k) w).toRingHom.toAddMonoidHom.comp
    (aux_decl_368 D).toLinearMap.toAddMonoidHom) (fun a b => by simp) fun P e => by_contra fun n => by
      obtain ⟨a, a1, a2, a3⟩ := h P _ e n
      exact a3 ((aeval_eq_of_mvpoly_alg_hom_lem_8 (E := D) (fun _ => rfl) (fun i => hD _ (a1 i)) P).symm.trans ((congrArg D a2).trans (map_zero D)))
  exact ⟨E, fun c => by simpa [mvpoly_eq_lem_153] using hE (C c), fun i => by simpa [mvpoly_eq_zero_lem_49] using hE (X i)⟩
omit [Algebra k A] in
theorem ne_zero_of_ring_hom_lem_13 {I : Set A} (hI : ∀ a ∈ I, E a ∈ I) (π : A →+* Ω) [CharZero Ω] (h0 : ∀ a ∈ I, π a = 0) {l : A} (hl : π l = 0)
    (m : ℕ) : ∀ s, l ^ m * s ∈ I → π s ≠ 0 → π (E l) = 0 := by
  induction m with
  | zero => exact fun s h n => (n (h0 s (by simpa using h))).elim
  | succ m ih =>
    refine fun s h n => by_contra fun n' => n' (ih ((m + 1 : ℕ) * E l * s + l * E s) ?_ ?_)
    · convert hI _ h using 1
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; ring
    · simp only [map_add, map_mul, hl, zero_mul, add_zero, map_natCast]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m.succ_ne_zero) n') n

end
end aux_sym_10004.AuxNs6173
