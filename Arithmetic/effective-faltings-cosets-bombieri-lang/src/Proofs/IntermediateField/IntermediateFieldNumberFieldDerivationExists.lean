module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs7
public import Proofs.Derivation.DerivationKaehlerMvpoly6
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389

variable {K : Type} [Field K] [CharZero K]
open Module MvPolynomial

private theorem exists_of_intermediate_field_lem_3 (hK : (⊤ : IntermediateField ℚ K).FG) :
    ∃ (n : ℕ) (T : Fin n → K), IsTranscendenceBasis ℚ T := by
  obtain ⟨s, hs⟩ := hK
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set K)
  have : Finite t := (s.finite_toSet.subset aux_sym_1270).to_subtype
  exact ⟨Nat.card t, _, ht.comp_equiv (Finite.equivFin t).symm⟩

private theorem eq_zero_of_intermediate_field_derivation_lem_12 (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

private theorem derivation_nonempty_lem {n : ℕ} {T : Fin n → K}
    (hT : IsTranscendenceBasis ℚ T) : Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := aux_sym_5167.V.AuxNs5957.aux_lem_7385 K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [hD, Finset.sum_ite_eq'] using h
  have aux_sym_2720 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have aux_sym_6647 : d - ∑ i, d (T i) • D i = 0 := by
      refine aux_sym_5167.V.AuxNs5957.aux_lem_4631 K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · simp [eq_zero_of_intermediate_field_derivation_lem_12 _ hx]
      · simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 aux_sym_6647]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli aux_sym_2720⟩

theorem derivation_lem_5 (hK : (⊤ : IntermediateField ℚ K).FG) :
    ∃ (n : ℕ) (_ : Basis (Fin n) K (Derivation ℚ K K)), n = 0 → Algebra.IsAlgebraic ℚ K := by
  obtain ⟨n, T, hT⟩ := exists_of_intermediate_field_lem_3 hK
  obtain ⟨b⟩ := derivation_nonempty_lem hT
  refine ⟨n, b, fun hn => ?_⟩
  subst hn
  exact hT.isEmpty_iff_isAlgebraic.1 inferInstance

theorem eq_zero_of_derivation_lem_113 (D : Derivation ℚ K K) {a : K} (ha : IsAlgebraic ℚ a) :
    D a = 0 := by
  have hint := ha.isIntegral
  have h0 : Polynomial.aeval a (minpoly ℚ a) = 0 := minpoly.aeval ℚ a
  have hD := D.map_aeval (minpoly ℚ a) a
  rw [h0, map_zero, smul_eq_mul] at hD
  have aux_sym_8036 := (minpoly.irreducible hint).separable.aeval_derivative_ne_zero h0
  exact (mul_eq_zero.mp hD.symm).resolve_left aux_sym_8036

theorem alg_hom_eq_zero_of_derivation_lem_3 {k : Type} [Field k] [NumberField k] [Algebra k K]
    (D : Derivation ℚ K K) (c : k) : D (algebraMap k K c) = 0 := by
  have hc : IsAlgebraic ℚ c := Algebra.IsAlgebraic.isAlgebraic c
  exact eq_zero_of_derivation_lem_113 D (hc.algHom (algebraMap k K).toRatAlgHom)

private def intermediateFieldDerivationAlgHomDef_3 (k : Type) [Field k] [Algebra k K] (D : Derivation ℚ K K)
    (hk : ∀ c : k, D (algebraMap k K c) = 0) : IntermediateField k K where
  carrier := {a | D a = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  algebraMap_mem' := hk
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem eq_zero_of_intermediate_field_number_field_lem {k : Type} [Field k] [NumberField k] [Algebra k K]
    {ι : Type} (x : ι → K) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (D : Derivation ℚ K K) (hD : ∀ i, D (x i) = 0) : D = 0 := by
  have hle : IntermediateField.adjoin k (Set.range x) ≤
      intermediateFieldDerivationAlgHomDef_3 k D (alg_hom_eq_zero_of_derivation_lem_3 D) :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hD i)
  rw [hx] at hle
  ext a
  exact hle (IntermediateField.mem_top (x := a))

theorem aeval_eq_of_derivation_lem_3 {k : Type} [Field k] [NumberField k] [Algebra k K] {σ : Type} [Fintype σ]
    (x : σ → K) (d : Derivation ℚ K K) (G : MvPolynomial σ k) :
    d (aeval x G) = ∑ i, d (x i) * aeval x (pderiv i G) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [alg_hom_eq_zero_of_derivation_lem_3]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

end AuxNs3019.AuxNs4389
