module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs296
open MvPolynomial

namespace AuxNs5009

variable {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) [I.IsPrime]

abbrev AuxNs418 : Type := FractionRing (MvPolynomial (γ ⊕ σ) ℤ ⧸ I)

theorem aux_sym_8037 {τ L S : Type} [CommRing L] [Algebra ℤ L] [SetLike S L] [SubringClass S L] (A : S) (x : τ → L)
    (hx : ∀ i, x i ∈ A) (p : MvPolynomial τ ℤ) : aeval x p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast (algebraMap ℤ L) a]; exact intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

def aux_sym_296 : γ ⊕ σ → AuxNs418 I :=
  fun i => algebraMap _ _ (Ideal.Quotient.mk I (X i))

theorem aeval_eq_of_mvpoly_lem_57 [Algebra ℤ (AuxNs418 I)] (f : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (aux_sym_296 I) f = algebraMap (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) (AuxNs418 I) (Ideal.Quotient.mk I f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast (algebraMap ℤ (AuxNs418 I)) a]
    exact (eq_intCast (((algebraMap (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) (AuxNs418 I)).comp
      (Ideal.Quotient.mk I)).comp C) a).symm
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X]; rfl

theorem aeval_iff_of_mvpoly_lem_5 [Algebra ℤ (AuxNs418 I)] (f : MvPolynomial (γ ⊕ σ) ℤ) : aeval (aux_sym_296 I) f = 0 ↔ f ∈ I := by
  rw [aeval_eq_of_mvpoly_lem_57, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem aux_lem_25788 (k : AuxNs418 I) :
    ∃ p q : MvPolynomial (γ ⊕ σ) ℤ, k = aeval (aux_sym_296 I) p / aeval (aux_sym_296 I) q := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) k
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨p, q, by rw [aeval_eq_of_mvpoly_lem_57, aeval_eq_of_mvpoly_lem_57]⟩

theorem aux_mem_lem_1784 {S : Type} [SetLike S (AuxNs418 I)] [SubfieldClass S (AuxNs418 I)] (A : S)
    (h : ∀ i, aux_sym_296 I i ∈ A) (k : AuxNs418 I) : k ∈ A := by
  obtain ⟨p, q, rfl⟩ := aux_lem_25788 I k
  exact div_mem (aux_sym_8037 A _ h p) (aux_sym_8037 A _ h q)

theorem mvpoly_aeval_eq_of_intermediate_field_lem_2 {K₀ : Type} [Field K₀] [CharZero K₀] (e : σ → K₀)
    (he : IntermediateField.adjoin ℚ (Set.range e) = ⊤) (z : K₀) :
    ∃ p q : MvPolynomial σ ℤ, z = aeval e p / aeval e q := by
  have hz : z ∈ IntermediateField.adjoin ℚ (Set.range e) := he ▸ IntermediateField.mem_top
  change z ∈ (IntermediateField.adjoin ℚ (Set.range e)).toSubfield at hz
  rw [IntermediateField.adjoin_toSubfield] at hz
  have hle : Subfield.closure (Set.range (algebraMap ℚ K₀) ∪ Set.range e) ≤ Subfield.closure (Set.range e) :=
    Subfield.closure_le.mpr (Set.union_subset (by
      rintro _ ⟨q, rfl⟩
      rw [eq_ratCast (algebraMap ℚ K₀) q]
      exact SubfieldClass.ratCast_mem _ q) Subfield.subset_closure)
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp (hle hz)
  have hS : Subring.closure (Set.range e) ≤ (aeval e : MvPolynomial σ ℤ →ₐ[ℤ] K₀).toRingHom.range :=
    Subring.closure_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_range.mpr ⟨X i, aeval_X e i⟩)
  obtain ⟨p, rfl⟩ := RingHom.mem_range.mp (hS ha)
  obtain ⟨q, rfl⟩ := RingHom.mem_range.mp (hS hb)
  exact ⟨p, q, rfl⟩

end AuxNs5009

open AuxNs5009 in
theorem aux_lem_20494 : auxDef_13618 := by
  intro dual K₀ _ _ γ σ _ _ e he I hI hdom
  haveI := hI
  let f₀ : MvPolynomial σ ℤ →+* K₀ := (aeval e).toRingHom
  let g : MvPolynomial σ ℤ →+* AuxNs418 I := (aeval fun i => aux_sym_296 I (Sum.inr i)).toRingHom
  have hg : ∀ p, g p = 0 ↔ f₀ p = 0 := fun p => by
    change aeval (fun i => aux_sym_296 I (Sum.inr i)) p = 0 ↔ aeval e p = 0
    rw [show (fun i => aux_sym_296 I (Sum.inr i)) = aux_sym_296 I ∘ Sum.inr from rfl, ← aeval_rename, aeval_iff_of_mvpoly_lem_5]
    exact hdom p
  haveI : (RingHom.ker f₀).IsPrime := RingHom.ker_isPrime f₀
  letI : Algebra (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ := (RingHom.kerLift f₀).toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective f₀)
  haveI : IsFractionRing (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨p, q, rfl⟩ := mvpoly_aeval_eq_of_intermediate_field_lem_2 e he z
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by
      rw [RingHom.algebraMap_toAlgebra, RingHom.kerLift_mk, RingHom.kerLift_mk]; rfl⟩
  have aux_sym_5181 : ∀ p ∈ RingHom.ker f₀, g p = 0 := fun p hp => (hg p).mpr (RingHom.mem_ker.mp hp)
  have hφ : Function.Injective (Ideal.Quotient.lift (RingHom.ker f₀) g aux_sym_5181) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
    exact (hg p).mp ((Ideal.Quotient.lift_mk _ _ _).symm.trans ha)
  let ι : K₀ →+* AuxNs418 I := IsFractionRing.lift hφ
  have hι : ∀ i, ι (e i) = aux_sym_296 I (Sum.inr i) := fun i => by
    have h1 : algebraMap (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ (Ideal.Quotient.mk _ (X i)) = e i :=
      (RingHom.kerLift_mk f₀ (X i)).trans (aeval_X e i)
    rw [← h1]
    exact (IsFractionRing.lift_algebraMap hφ _).trans ((Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ i))
  haveI : CharZero (AuxNs418 I) := charZero_of_injective_ringHom ι.injective
  have hx : Sum.elim (fun j => aux_sym_296 I (Sum.inl j)) (ι ∘ e) = aux_sym_296 I := by
    funext i
    rcases i with j | i
    · rfl
    · exact hι i
  let κ : IntermediateField ℚ (AuxNs418 I) := IntermediateField.adjoin ℚ (Set.range fun j => aux_sym_296 I (Sum.inl j))
  have h_step_19231 : κ.FG := ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hfg : (⊤ : IntermediateField κ (AuxNs418 I)).FG := by
    refine ⟨(Set.finite_range (aux_sym_296 I)).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro k _
    exact aux_mem_lem_1784 I (IntermediateField.adjoin κ (Set.range (aux_sym_296 I)))
      (fun i => IntermediateField.subset_adjoin κ (Set.range (aux_sym_296 I)) ⟨i, rfl⟩) k
  have hmem : ∀ i, aux_sym_296 I i ∈ Algebra.adjoin κ (Set.range fun i : σ => aux_sym_296 I (Sum.inr i)) := by
    rintro (j | i)
    · exact Subalgebra.algebraMap_mem _
        (⟨aux_sym_296 I (Sum.inl j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ : κ)
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range fun i : σ => aux_sym_296 I (Sum.inr i)))
      (AuxNs418 I) := by
    refine ⟨fun k => ?_⟩
    obtain ⟨p, q, rfl⟩ := aux_lem_25788 I k
    have ha := aux_sym_8037 _ _ hmem p
    have hb := aux_sym_8037 _ _ hmem q
    by_cases hq : aeval (aux_sym_296 I) q = 0
    · rw [hq, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨_, hb⟩ * Polynomial.X - Polynomial.C ⟨_, ha⟩, fun h0 => hq ?_, ?_⟩
      · have h1 := Polynomial.ext_iff.mp h0 1
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero,
          if_true, one_ne_zero, if_false, sub_zero] at h1
        exact congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change aeval (aux_sym_296 I) q * (aeval (aux_sym_296 I) p / aeval (aux_sym_296 I) q) - aeval (aux_sym_296 I) p = 0
        rw [mul_comm, div_mul_cancel₀ _ hq, sub_self]
  obtain ⟨t, aux_sym_1270, hbasis⟩ := exists_isTranscendenceBasis_subset (R := κ)
    (Set.range fun i : σ => aux_sym_296 I (Sum.inr i))
  haveI : Finite t := ((Set.finite_range _).subset aux_sym_1270).to_subtype
  have hpre : ∀ j : Fin (Nat.card t), ∃ i : σ,
      aux_sym_296 I (Sum.inr i) = ((Finite.equivFin t).symm j : AuxNs418 I) :=
    fun j => aux_sym_1270 ((Finite.equivFin t).symm j).2
  choose T hT using hpre
  have h_step_11139 : IsTranscendenceBasis κ fun j => aux_sym_296 I (Sum.inr (T j)) := by
    have h2 : (fun j => aux_sym_296 I (Sum.inr (T j))) = Subtype.val ∘ (Finite.equivFin t).symm := funext hT
    rw [h2]
    exact IsTranscendenceBasis.comp_equiv (Finite.equivFin t).symm hbasis
  obtain ⟨D, h_step_20501, h_step_35907⟩ := dual (AuxNs418 I) κ (Nat.card t) _ h_step_11139
  let X : AuxStruct16 :=
    { K := AuxNs418 I
      field := inferInstance
      charZero := inferInstance
      κ := κ
      fld_2344 := h_step_19231
      fg := hfg
      s := Nat.card t
      T := fun j => aux_sym_296 I (Sum.inr (T j))
      basis := h_step_11139
      D := D
      vertical := h_step_20501
      dual := h_step_35907 }
  refine ⟨X, fun j => aux_sym_296 I (Sum.inl j), ι, T, rfl, ?_, ?_, ?_⟩
  · funext j
    exact (hι (T j)).symm
  · rw [hx, eq_top_iff]
    intro k _
    exact aux_mem_lem_1784 I (IntermediateField.adjoin ℚ (Set.range (aux_sym_296 I)))
      (fun i => IntermediateField.subset_adjoin ℚ (Set.range (aux_sym_296 I)) ⟨i, rfl⟩) k
  · intro f
    rw [hx]
    exact @aeval_iff_of_mvpoly_lem_5 _ _ I _ (Ring.toIntAlgebra _) f

end aux_sym_5167.V.AuxNs296
