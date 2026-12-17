import Proofs.MvPolynomial.MvpolyDetLinearMap3

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

section
variable {d n : ℕ}

private theorem aux_injective_lem_373 (l : Fin d) : Function.Injective (aux_sym_6013 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, aux_sym_6589⟩ h
  have hj : j = j' := congrArg (fun v : aux_sym_384 (auxDef_2553 d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem aux_injective_lem_318 (l : Fin d) (b : aux_sym_87 (auxDef_2553 d n)) :
    Function.Injective fun I : aux_sym_87 (auxDef_2553 1 n) => b + mapDomain (aux_sym_6013 l) I :=
  (add_right_injective b).comp (mapDomain_injective (aux_injective_lem_373 l))

private theorem aux_eq_zero_lem_2108 {l : Fin d} (I : aux_sym_87 (auxDef_2553 1 n)) {v : aux_sym_384 (auxDef_2553 d n)} (aux_sym_6589 : v.1.1 ≠ l) :
    mapDomain (aux_sym_6013 l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => aux_sym_6589 (hu ▸ rfl)

private theorem aux_iff_lem_2047 {l : Fin d} {e b : aux_sym_87 (auxDef_2553 d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : aux_sym_87 (auxDef_2553 1 n)} :
    e + mapDomain (aux_sym_6013 l) J = b + mapDomain (aux_sym_6013 l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : aux_sym_87 (auxDef_2553 d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (aux_sym_6013 l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have aux_sym_5952 : J = I := by
    ext u
    have := DFunLike.congr_fun h (aux_sym_6013 l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (aux_injective_lem_373 l)] using this
  subst aux_sym_5952
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem coeff_eq_lem_106 {K : Type} [Field K] {l : Fin d} {e b : aux_sym_87 (auxDef_2553 d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : AuxStruct4 K (auxDef_2553 1 n))
    (I : aux_sym_87 (auxDef_2553 1 n)) :
    (monomial e r * rename (aux_sym_6013 l) R).coeff (b + mapDomain (aux_sym_6013 l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    aux_iff_lem_2047 he hb]
  by_cases h_step_42796 : e = b
  · simp only [h_step_42796, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [h_step_42796]

private theorem aux_ne_lem_34 (l : Fin d) (a : aux_sym_87 (auxDef_2553 d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (aux_sym_6013 l) (comapDomain (aux_sym_6013 l) a (aux_injective_lem_373 l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases aux_sym_6589 : v.1.1 = l
  · let u : aux_sym_384 (auxDef_2553 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : aux_sym_6013 l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at aux_sym_6589
      subst aux_sym_6589
      rfl
    simp only [aux_sym_6589, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (aux_injective_lem_373 l), comapDomain_apply]
  · simp only [aux_sym_6589, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [aux_eq_zero_lem_2108 _ aux_sym_6589, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem aux_eq_lem_3165 {l : Fin d} (z : ℤ) {v : aux_sym_384 (auxDef_2553 d n)} (aux_sym_6589 : v.1.1 ≠ l) :
    aux_sym_79 _ K (wittDef_21 p K (Pi.single l z)) (X v) = X v := by
  rw [aux_sym_79, aux_lem_23598, Pi.add_apply, aux_sym_3628.eq_of_ring_hom_lem_69, wittDef_21, Pi.single_eq_of_ne aux_sym_6589, Int.cast_zero, zero_add, aux_sym_3790,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem aux_eq_lem_11034 {l : Fin d} (z : ℤ) {e : aux_sym_87 (auxDef_2553 d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : aux_sym_79 _ K (wittDef_21 p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v aux_sym_6589 => by rw [map_pow, aux_eq_lem_3165 z (he v aux_sym_6589)]

private theorem aux_lem_24361 (l : Fin d) (z : ℤ) (R : AuxStruct4 K (auxDef_2553 1 n)) :
    aux_sym_79 _ K (wittDef_21 p K (Pi.single l z)) (rename (aux_sym_6013 l) R) =
      rename (aux_sym_6013 l) (aux_sym_79 _ K (wittDef_21 p K fun _ => z) R) := by
  have key : (aux_sym_79 (auxDef_2553 d n) K (wittDef_21 p K (Pi.single l z))).comp (rename (aux_sym_6013 (n := n) l)) =
      (rename (aux_sym_6013 (n := n) l)).comp (aux_sym_79 (auxDef_2553 1 n) K (wittDef_21 p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aux_sym_79, aux_sym_79, aux_lem_23598, aux_lem_23598]
    have hw : WittVector.map (rename (aux_sym_6013 (n := n) l) : AuxStruct4 K (auxDef_2553 1 n) →ₐ[K] AuxStruct4 K (auxDef_2553 d n)).toRingHom
        ((aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_2553 1 n)) (wittDef_21 p K fun _ => z) + aux_sym_3790 p (auxDef_2553 1 n) K : aux_sym_3628 p (Fin 1) _) u.1.1) =
        (aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_2553 d n)) (wittDef_21 p K (Pi.single l z)) + aux_sym_3790 p (auxDef_2553 d n) K : aux_sym_3628 p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, aux_sym_3628.eq_of_ring_hom_lem_69, aux_sym_3628.eq_of_ring_hom_lem_69, wittDef_21, wittDef_21, map_intCast, Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, aux_sym_3790, aux_sym_3790, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (aux_sym_6013 l) _
      · exact map_zero (rename (aux_sym_6013 (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem aux_lem_21810 : linearMapPrimeCoeffDef := by
  intro p _ K _ d n l b hb
  let c : AuxStruct4 K (auxDef_2553 d n) →ₗ[K] AuxStruct4 K (auxDef_2553 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : aux_sym_87 (auxDef_2553 1 n) => b + mapDomain (aux_sym_6013 l) I) (aux_injective_lem_318 l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : aux_sym_87 (auxDef_2553 d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : AuxStruct4 K (auxDef_2553 1 n)),
      c (monomial e r * rename (aux_sym_6013 l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (aux_sym_6013 l) R).coeff (b + mapDomain (aux_sym_6013 l) I) = _
    rw [coeff_eq_lem_106 he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := aux_ne_lem_34 l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v aux_sym_6589
      rw [support_filter, Finset.mem_filter] at aux_sym_6589
      exact aux_sym_6589.2
    have h_step_16576 : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (aux_sym_6013 l) (monomial (comapDomain (aux_sym_6013 l) a (aux_injective_lem_373 l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [h_step_16576, map_mul, aux_eq_lem_11034 z hoff, aux_lem_24361, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end aux_sym_5167.aux_sym_9444
