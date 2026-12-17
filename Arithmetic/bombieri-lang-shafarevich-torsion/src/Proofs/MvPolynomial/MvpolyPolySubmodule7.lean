import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation23
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq14
set_option autoImplicit false

namespace aux_sym_4033
open aux_sym_5167.AuxNs5459

theorem AuxNs6141 : mvpolyPolyLinIndepDef_3 → aux_sym_309 := by
  intro dom k E _ _ _ _ p M m j r x ξ t Δ Z X S aux_sym_3836 hX ind hS
  obtain ⟨aux_sym_1682, ⟨P, aux_sym_2418, -, ker⟩, -⟩ := id aux_sym_3836
  choose T hT using fun i => AuxNs5726.aux_decl_456 (Module.Basis.ofVectorSpace k ℂ) (S i)
  have aux_sym_1403 : (aux_sym_4501 P).Monic := aux_sym_2418 ▸ Z.monic
  have aux_sym_9098 : ∀ g : MvPolynomial (Fin p) k, auxDef_7241 ξ t (Polynomial.C g) = MvPolynomial.aeval ξ g := fun g => Polynomial.eval₂_C _ _
  have aux_sym_1531 : MvPolynomial.aeval ξ Δ ≠ 0 := fun z => by
    have d : aux_sym_4501 P ∣ aux_sym_4501 (Polynomial.C Δ) := Polynomial.map_dvd _ ((ker _).1 ((aux_sym_9098 Δ).trans z))
    rw [← aux_sym_2418, show aux_sym_4501 (Polynomial.C Δ) = Polynomial.C Z.aux_sym_8326 from (Polynomial.map_C _).trans (congrArg _ aux_sym_1682.symm)] at d
    have := Polynomial.natDegree_le_of_dvd d (Polynomial.C_ne_zero.2 Z.aux_sym_2307)
    rw [Polynomial.natDegree_C] at this
    exact Z.degree_pos.not_ge this
  obtain ⟨f, li⟩ := AuxNs5726.aux_decl_128 (K := ℂ) aux_sym_1403 ξ t (fun U => (ker U).1) ind (fun i => (hS i).1.trans_eq (congrArg _ aux_sym_2418)) (fun a : Σ i, (T i).support => T a.1 a.2) fun i => by
    rw [hT i]
    exact sum_mem fun a m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a, m⟩, rfl⟩)
  refine ⟨_, li, fun a b O hO => ?_⟩
  show ∃ l, O.valuation (auxDef_7241 ξ t (T (f a).1 (f a).2) * x b ^ m) ≤ O.valuation ((Fin.cons 1 ξ : Fin (p + 1) → E) l ^ j)
  generalize f a = u
  obtain ⟨i, a⟩ := u
  obtain ⟨B, hB⟩ := (hS i).2
  obtain ⟨l, h⟩ := dom k E (Fin (p + 1)) (T i).support p ξ t Δ Z (fun a => Module.Basis.ofVectorSpace k ℂ a) (fun a => T i a * X b ^ m)
    (fun l => Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j)) (|B| * (p + 1 : ℕ) ^ j) aux_sym_3836
    ((Module.Basis.ofVectorSpace k ℂ).linearIndependent.comp _ Subtype.val_injective) (fun q hq => by
      have e1 : ∑ a : (T i).support, Module.Basis.ofVectorSpace k ℂ a * aux_sym_636 (aux_sym_4501 (T i a * X b ^ m)) q = aux_sym_636 (S i) q * aux_sym_636 (aux_sym_4501 (X b)) q ^ m := by
        conv_rhs => rw [hT i, Finsupp.sum, ← Finset.sum_coe_sort, aux_sym_636, Polynomial.eval₂_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [AuxNs5726.aux_sym_10448]
        simp only [aux_sym_636, aux_sym_4501, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, MvPolynomial.eval_C, mul_assoc]
      have e2 : ∀ g : MvPolynomial (Fin p) k, aux_sym_636 (aux_sym_4501 (Polynomial.C g : Polynomial (MvPolynomial (Fin p) k))) q = MvPolynomial.aeval q.1 g := fun g => by
        rw [aux_sym_636, aux_sym_4501, Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.eval_map]; rfl
      have aux_sym_7858 : MvPolynomial.aeval q.1 Δ = MvPolynomial.eval q.1 Z.aux_sym_8326 := by rw [aux_sym_1682, MvPolynomial.eval_map]; rfl
      beta_reduce
      rw [e1]
      refine (AuxNs5726.aux_sym_2926 (x := fun b => aux_sym_636 (aux_sym_4501 (X b)) q) hq.2 (hB q hq) b).trans_eq (congrArg _ (Finset.sum_congr rfl fun l _ => ?_))
      beta_reduce
      rw [e2, map_mul, map_pow, map_pow, aux_sym_7858, AuxNs5726.aux_lem_13016]) a O hO
  refine ⟨l, le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 aux_sym_1531)) m)⟩
  have e : auxDef_7241 ξ t (T i a * X b ^ m) = MvPolynomial.aeval ξ Δ ^ m * (auxDef_7241 ξ t (T i a) * x b ^ m) := by
    rw [mul_left_comm, ← mul_pow, ← hX b]
    exact (Polynomial.eval₂_mul _ _).trans (congrArg _ (Polynomial.eval₂_pow _ _ _))
  have h2 : O.valuation (auxDef_7241 ξ t (T i a * X b ^ m)) ≤ O.valuation (auxDef_7241 ξ t (Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j))) := h
  rw [e, aux_sym_9098, map_mul (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), AuxNs5726.aux_lem_13016, map_mul O.valuation (_ ^ m), map_mul O.valuation (_ ^ m), map_pow O.valuation _ m] at h2
  exact h2

end aux_sym_4033
