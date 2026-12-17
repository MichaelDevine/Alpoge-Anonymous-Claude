import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {F : Type} [Field F]

def aux_sym_7374 (D : ℕ) (p : F[X]) : AuxStruct153 F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def aux_sym_10904 (D k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma aux_eq_lem_12228 (D k : ℕ) : aux_sym_10904 D k 1 = k := by
  simp [aux_sym_10904]

private lemma aux_injective_lem_124 (D : ℕ) : Function.Injective (aux_sym_10904 D) := fun j k h => by
  simpa [aux_eq_lem_12228] using congrArg (· 1) h

private lemma coeff_eq_of_poly_lem_2 (D : ℕ) (p : F[X]) (k : ℕ) :
    (aux_sym_7374 D p).coeff (aux_sym_10904 D k) = p.coeff k := by
  classical
  rw [aux_sym_7374, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if aux_sym_10904 D j = aux_sym_10904 D k then p.coeff j else 0) = p.coeff k
  simp_rw [(aux_injective_lem_124 D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma coeff_eq_zero_of_poly_lem_5 (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, aux_sym_10904 D k ≠ m) : (aux_sym_7374 D p).coeff m = 0 := by
  classical
  rw [aux_sym_7374, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma eq_of_poly_lem_85 (D : ℕ) (p : F[X]) :
    (aux_sym_7374 D p).support = p.support.map ⟨aux_sym_10904 D, aux_injective_lem_124 D⟩ := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff]
  constructor
  · intro h
    by_contra aux_sym_8036
    simp only [not_exists, not_and] at aux_sym_8036
    refine h (coeff_eq_zero_of_poly_lem_5 D p fun k hk => ?_)
    subst hk
    exact aux_sym_8036 k (by rwa [coeff_eq_of_poly_lem_2] at h) rfl
  · rintro ⟨k, hk, rfl⟩
    rwa [coeff_eq_of_poly_lem_2]

theorem aux_lem_19354 {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (aux_sym_7374 D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

theorem mvpoly_eval_eq_of_poly_lem_5 {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (aux_sym_7374 D p) = p.eval₂ φ t := by
  rw [aux_sym_7374, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

theorem coeff_sum_eq_of_number_field_lem [NumberField F] (D : ℕ) (p : F[X]) :
    mvpolyCoeffSumDef (aux_sym_7374 D p) = ∑ k ∈ p.support, aux_sym_4157.ht (p.coeff k) := by
  rw [mvpolyCoeffSumDef, eq_of_poly_lem_85, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, coeff_eq_of_poly_lem_2]

end aux_sym_4781.AuxNs4211
