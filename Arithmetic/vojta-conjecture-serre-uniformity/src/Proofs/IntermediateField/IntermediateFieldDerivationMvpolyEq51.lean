module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open MvPolynomial Module

namespace AuxNs5794

theorem aeval_eq_of_derivation_lem_3 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (x : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

theorem aeval_sum_eq_zero_of_derivation_lem {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation ℚ K K) (i : ν) : ∑ l, D (x l) * aeval x (pderiv l (ρ i)) = 0 := by
  have h := aeval_eq_of_derivation_lem_3 D x (ρ i)
  rw [hρ i, map_zero] at h
  simpa only [mul_comm] using h.symm

theorem eq_zero_of_derivation_mvpoly_lem_7 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (aux_sym_6395 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) (D : Derivation ℚ K K)
    (hD : ∀ t, D (x (.inl t)) = 0) (j : ν) : D (x (.inr j)) = 0 := by
  have aux_sym_6589 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec (fun j => D (x (.inr j))) = 0 := by
    funext i
    have h := aeval_sum_eq_zero_of_derivation_lem hρ D i
    rw [Fintype.sum_sum_type] at h
    simp only [hD, zero_mul, Finset.sum_const_zero, zero_add] at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 aux_sym_6589) j

theorem intermediate_field_lem_63 {K ι : Type} [Field K] [CharZero K] {v : ι → K}
    (aux_sym_6589 : IsTranscendenceBasis ℚ v) : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp aux_sym_6589

theorem aux_lem_24240 (h_step_13557 : auxDef_12438) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hgen : gen x = ⊤)
    (hρ : ∀ i, aeval x (ρ i) = 0) (aux_sym_6395 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x ∘ .inl)) : IsTranscendenceBasis ℚ (x ∘ .inl) := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
    refine IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin ℚ (Set.range x))
  obtain ⟨u, aux_sym_10045, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (Set.range (x ∘ .inl))
    (Set.range x) (Set.range_comp_subset_range _ _) hind.to_subtype_range
  have : Fintype u := ((Set.finite_range x).subset hut).fintype
  let e := (Fintype.equivFin u).symm
  obtain ⟨D, -, h_step_24382⟩ := h_step_13557 K ⊥ _ _ (intermediate_field_lem_63 (hu.comp_equiv e))
  have hus : u ⊆ Set.range (x ∘ .inl) := by
    intro z hz
    by_contra hzs
    set i := e.symm ⟨z, hz⟩
    have h0 : ∀ t, D i (x (.inl t)) = 0 := by
      intro t
      have hm : x (.inl t) ∈ u := aux_sym_10045 ⟨t, rfl⟩
      have h := h_step_24382 i (e.symm ⟨_, hm⟩)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      rw [h, ite_eq_right_iff]
      intro hij
      exact (hzs ⟨t, by simpa [i] using congrArg Subtype.val (e.symm.injective hij).symm⟩).elim
    obtain ⟨l, rfl⟩ := hut hz
    have hl : D i (x l) = 0 := by
      cases l with
      | inl t => exact h0 t
      | inr j => exact eq_zero_of_derivation_mvpoly_lem_7 hρ aux_sym_6395 (D i) h0 j
    have h1 := h_step_24382 i i
    simp only [Function.comp_apply, i, Equiv.apply_symm_apply, ite_true] at h1
    exact zero_ne_one (hl.symm.trans h1)
  have hb := hu.isAlgebraic
  rw [Subtype.range_coe, Set.Subset.antisymm hus aux_sym_10045] at hb
  exact isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, hb⟩

end AuxNs5794

open AuxNs5794 in
theorem aux_lem_20331 : AuxNs5794 := by
  intro h_step_13557 h_step_14043 σ ν K _ _ _ _ _ _ ρ x hgen hρ aux_sym_6395 hind
  have aux_sym_8993 := intermediate_field_lem_63 (aux_lem_24240 h_step_13557 hgen hρ aux_sym_6395 hind)
  let e := (Fintype.equivFin σ).symm
  obtain ⟨D, -, h_step_24382⟩ := h_step_13557 K ⊥ _ _ (aux_sym_8993.comp_equiv e)
  let φ : Derivation ℚ K K →ₗ[K] σ → K :=
    { toFun := fun d t => d (x (.inl t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun d hd => h_step_14043 K ⊥ K _ _ aux_sym_8993 d ?_ fun t => congrFun hd t
    intro z hz
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact d.map_algebraMap q
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨∑ t, f t • D (e.symm t), funext fun s => ?_⟩
    have h := fun t => h_step_24382 (e.symm t) (e.symm s)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, e.symm.injective.eq_iff] at h
    simp [φ, h]
  let b := Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)
  have hb : ∀ s, φ (b s) = Pi.single s 1 := fun s => by
    simp only [b, Basis.coe_ofEquivFun]
    exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).apply_symm_apply _
  refine ⟨b, hρ, aux_sym_6395, fun s t => ?_, fun s i => aeval_sum_eq_zero_of_derivation_lem hρ (b s) i⟩
  have h := congrFun (hb s) t
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at h
  simpa only [eq_comm] using h

end aux_sym_5167.V.aux_sym_7037.Field
