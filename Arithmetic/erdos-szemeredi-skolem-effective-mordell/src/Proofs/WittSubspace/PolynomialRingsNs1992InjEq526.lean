import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart2

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section
variable {d n : ℕ}

private theorem inj_eq_lem_526 (l : Fin d) : Function.Injective (polynomialRingsDef_672 (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, core_arithmetic_eq_lem_15176⟩ h
  have hj : j = j' := congrArg (fun v : ConvexMeasureNs106 (primeDef_54 d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem inj_prop_of_mvpoly_poly_lem_10 (l : Fin d) (b : CombinatoricsGraphNs4 (primeDef_54 d n)) :
    Function.Injective fun I : CombinatoricsGraphNs4 (primeDef_54 1 n) => b + mapDomain (polynomialRingsDef_672 l) I :=
  (add_right_injective b).comp (mapDomain_injective (inj_eq_lem_526 l))

private theorem witt_subspace_eq_zero_lem_266 {l : Fin d} (I : CombinatoricsGraphNs4 (primeDef_54 1 n)) {v : ConvexMeasureNs106 (primeDef_54 d n)} (core_arithmetic_eq_lem_15176 : v.1.1 ≠ l) :
    mapDomain (polynomialRingsDef_672 l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => core_arithmetic_eq_lem_15176 (hu ▸ rfl)

private theorem witt_subspace_iff_of_supp_lem {l : Fin d} {e b : CombinatoricsGraphNs4 (primeDef_54 d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : CombinatoricsGraphNs4 (primeDef_54 1 n)} :
    e + mapDomain (polynomialRingsDef_672 l) J = b + mapDomain (polynomialRingsDef_672 l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : CombinatoricsGraphNs4 (primeDef_54 d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (polynomialRingsDef_672 l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have matrix_eq_zero_lem_168 : J = I := by
    ext u
    have := DFunLike.congr_fun h (polynomialRingsDef_672 l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (inj_eq_lem_526 l)] using this
  subst matrix_eq_zero_lem_168
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem coeff_eq_of_supp_lem {K : Type} [Field K] {l : Fin d} {e b : CombinatoricsGraphNs4 (primeDef_54 d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : CoreArithmeticNs16 K (primeDef_54 1 n))
    (I : CombinatoricsGraphNs4 (primeDef_54 1 n)) :
    (monomial e r * rename (polynomialRingsDef_672 l) R).coeff (b + mapDomain (polynomialRingsDef_672 l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    witt_subspace_iff_of_supp_lem he hb]
  by_cases h_step_hyp_48370 : e = b
  · simp only [h_step_hyp_48370, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [h_step_hyp_48370]

private theorem witt_subspace_ne_lem_6 (l : Fin d) (a : CombinatoricsGraphNs4 (primeDef_54 d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (polynomialRingsDef_672 l) (comapDomain (polynomialRingsDef_672 l) a (inj_eq_lem_526 l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases core_arithmetic_eq_lem_15176 : v.1.1 = l
  · let u : ConvexMeasureNs106 (primeDef_54 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : polynomialRingsDef_672 l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at core_arithmetic_eq_lem_15176
      subst core_arithmetic_eq_lem_15176
      rfl
    simp only [core_arithmetic_eq_lem_15176, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (inj_eq_lem_526 l), comapDomain_apply]
  · simp only [core_arithmetic_eq_lem_15176, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [witt_subspace_eq_zero_lem_266 _ core_arithmetic_eq_lem_15176, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem witt_subspace_eq_lem_618 {l : Fin d} (z : ℤ) {v : ConvexMeasureNs106 (primeDef_54 d n)} (core_arithmetic_eq_lem_15176 : v.1.1 ≠ l) :
    mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (Pi.single l z)) (X v) = X v := by
  rw [mvpoly_poly_eq_lem_4, ideal_eq_lem_354, Pi.add_apply, ArtinGaloisNs1088.witt_eq_lem_34, wittDef_82, Pi.single_eq_of_ne core_arithmetic_eq_lem_15176, Int.cast_zero, zero_add, threeSiteGhzOrWittVar,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem witt_subspace_eq_of_supp_lem_20 {l : Fin d} (z : ℤ) {e : CombinatoricsGraphNs4 (primeDef_54 d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v core_arithmetic_eq_lem_15176 => by rw [map_pow, witt_subspace_eq_lem_618 z (he v core_arithmetic_eq_lem_15176)]

private theorem witt_subspace_eq_lem_2614 (l : Fin d) (z : ℤ) (R : CoreArithmeticNs16 K (primeDef_54 1 n)) :
    mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (Pi.single l z)) (rename (polynomialRingsDef_672 l) R) =
      rename (polynomialRingsDef_672 l) (mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K fun _ => z) R) := by
  have key : (mvpoly_poly_eq_lem_4 (primeDef_54 d n) K (wittDef_82 p K (Pi.single l z))).comp (rename (polynomialRingsDef_672 (n := n) l)) =
      (rename (polynomialRingsDef_672 (n := n) l)).comp (mvpoly_poly_eq_lem_4 (primeDef_54 1 n) K (wittDef_82 p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, ideal_eq_lem_354, ideal_eq_lem_354]
    have hw : WittVector.map (rename (polynomialRingsDef_672 (n := n) l) : CoreArithmeticNs16 K (primeDef_54 1 n) →ₐ[K] CoreArithmeticNs16 K (primeDef_54 d n)).toRingHom
        ((ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K (primeDef_54 1 n)) (wittDef_82 p K fun _ => z) + threeSiteGhzOrWittVar p (primeDef_54 1 n) K : ArtinGaloisNs1088 p (Fin 1) _) u.1.1) =
        (ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K (primeDef_54 d n)) (wittDef_82 p K (Pi.single l z)) + threeSiteGhzOrWittVar p (primeDef_54 d n) K : ArtinGaloisNs1088 p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, ArtinGaloisNs1088.witt_eq_lem_34, ArtinGaloisNs1088.witt_eq_lem_34, wittDef_82, wittDef_82, map_intCast, Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, threeSiteGhzOrWittVar, threeSiteGhzOrWittVar, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (polynomialRingsDef_672 l) _
      · exact map_zero (rename (polynomialRingsDef_672 (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem witt_subspace_eq_lem_2340 : IsPrimeSuppCoeffExistsPred := by
  intro p _ K _ d n l b hb
  let c : CoreArithmeticNs16 K (primeDef_54 d n) →ₗ[K] CoreArithmeticNs16 K (primeDef_54 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : CombinatoricsGraphNs4 (primeDef_54 1 n) => b + mapDomain (polynomialRingsDef_672 l) I) (inj_prop_of_mvpoly_poly_lem_10 l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : CombinatoricsGraphNs4 (primeDef_54 d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : CoreArithmeticNs16 K (primeDef_54 1 n)),
      c (monomial e r * rename (polynomialRingsDef_672 l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (polynomialRingsDef_672 l) R).coeff (b + mapDomain (polynomialRingsDef_672 l) I) = _
    rw [coeff_eq_of_supp_lem he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := witt_subspace_ne_lem_6 l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v core_arithmetic_eq_lem_15176
      rw [support_filter, Finset.mem_filter] at core_arithmetic_eq_lem_15176
      exact core_arithmetic_eq_lem_15176.2
    have h_step_hyp_18768 : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (polynomialRingsDef_672 l) (monomial (comapDomain (polynomialRingsDef_672 l) a (inj_eq_lem_526 l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [h_step_hyp_18768, map_mul, witt_subspace_eq_of_supp_lem_20 z hoff, witt_subspace_eq_lem_2614, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end Arithmetic2.PolynomialRingsNs1992
