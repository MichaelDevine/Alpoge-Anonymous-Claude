module
public import Proofs.WittSubspace.ArtinGaloisNs60Frames2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs60
open MvPolynomial

namespace PolynomialRingsNs1698

variable {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) [I.IsPrime]

abbrev ArtinGaloisNs84 : Type := FractionRing (MvPolynomial (γ ⊕ σ) ℤ ⧸ I)

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {τ L S : Type} [CommRing L] [Algebra ℤ L] [SetLike S L] [SubringClass S L] (A : S) (x : τ → L)
    (hx : ∀ i, x i ∈ A) (p : MvPolynomial τ ℤ) : aeval x p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast (algebraMap ℤ L) a]; exact intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

def core_arithmetic_nonempty_lem : γ ⊕ σ → ArtinGaloisNs84 I :=
  fun i => algebraMap _ _ (Ideal.Quotient.mk I (X i))

theorem mvpoly_poly_ideal_eq_lem_38 [Algebra ℤ (ArtinGaloisNs84 I)] (f : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (core_arithmetic_nonempty_lem I) f = algebraMap (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) (ArtinGaloisNs84 I) (Ideal.Quotient.mk I f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast (algebraMap ℤ (ArtinGaloisNs84 I)) a]
    exact (eq_intCast (((algebraMap (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) (ArtinGaloisNs84 I)).comp
      (Ideal.Quotient.mk I)).comp C) a).symm
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X]; rfl

theorem mvpoly_poly_ideal_iff_lem_4 [Algebra ℤ (ArtinGaloisNs84 I)] (f : MvPolynomial (γ ⊕ σ) ℤ) : aeval (core_arithmetic_nonempty_lem I) f = 0 ↔ f ∈ I := by
  rw [mvpoly_poly_ideal_eq_lem_38, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem mvpoly_poly_eq_lem_2038 (k : ArtinGaloisNs84 I) :
    ∃ p q : MvPolynomial (γ ⊕ σ) ℤ, k = aeval (core_arithmetic_nonempty_lem I) p / aeval (core_arithmetic_nonempty_lem I) q := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) k
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨p, q, by rw [mvpoly_poly_ideal_eq_lem_38, mvpoly_poly_ideal_eq_lem_38]⟩

theorem polynomial_rings_mem_lem_402 {S : Type} [SetLike S (ArtinGaloisNs84 I)] [SubfieldClass S (ArtinGaloisNs84 I)] (A : S)
    (h : ∀ i, core_arithmetic_nonempty_lem I i ∈ A) (k : ArtinGaloisNs84 I) : k ∈ A := by
  obtain ⟨p, q, rfl⟩ := mvpoly_poly_eq_lem_2038 I k
  exact div_mem (artin_galois_mem_of_mvpoly_poly_lem_90 A _ h p) (artin_galois_mem_of_mvpoly_poly_lem_90 A _ h q)

theorem mvpoly_poly_eq_lem_1954 {K₀ : Type} [Field K₀] [CharZero K₀] (e : σ → K₀)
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

end PolynomialRingsNs1698

open PolynomialRingsNs1698 in
theorem polynomial_rings_eq_lem_4518 : IsWittSubspaceEqPred1528 := by
  intro dual K₀ _ _ γ σ _ _ e he I hI hdom
  haveI := hI
  let f₀ : MvPolynomial σ ℤ →+* K₀ := (aeval e).toRingHom
  let g : MvPolynomial σ ℤ →+* ArtinGaloisNs84 I := (aeval fun i => core_arithmetic_nonempty_lem I (Sum.inr i)).toRingHom
  have hg : ∀ p, g p = 0 ↔ f₀ p = 0 := fun p => by
    change aeval (fun i => core_arithmetic_nonempty_lem I (Sum.inr i)) p = 0 ↔ aeval e p = 0
    rw [show (fun i => core_arithmetic_nonempty_lem I (Sum.inr i)) = core_arithmetic_nonempty_lem I ∘ Sum.inr from rfl, ← aeval_rename, mvpoly_poly_ideal_iff_lem_4]
    exact hdom p
  haveI : (RingHom.ker f₀).IsPrime := RingHom.ker_isPrime f₀
  letI : Algebra (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ := (RingHom.kerLift f₀).toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective f₀)
  haveI : IsFractionRing (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨p, q, rfl⟩ := mvpoly_poly_eq_lem_1954 e he z
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by
      rw [RingHom.algebraMap_toAlgebra, RingHom.kerLift_mk, RingHom.kerLift_mk]; rfl⟩
  have det_exists_lem_30 : ∀ p ∈ RingHom.ker f₀, g p = 0 := fun p hp => (hg p).mpr (RingHom.mem_ker.mp hp)
  have hφ : Function.Injective (Ideal.Quotient.lift (RingHom.ker f₀) g det_exists_lem_30) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
    exact (hg p).mp ((Ideal.Quotient.lift_mk _ _ _).symm.trans ha)
  let ι : K₀ →+* ArtinGaloisNs84 I := IsFractionRing.lift hφ
  have hι : ∀ i, ι (e i) = core_arithmetic_nonempty_lem I (Sum.inr i) := fun i => by
    have h1 : algebraMap (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ (Ideal.Quotient.mk _ (X i)) = e i :=
      (RingHom.kerLift_mk f₀ (X i)).trans (aeval_X e i)
    rw [← h1]
    exact (IsFractionRing.lift_algebraMap hφ _).trans ((Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ i))
  haveI : CharZero (ArtinGaloisNs84 I) := charZero_of_injective_ringHom ι.injective
  have hx : Sum.elim (fun j => core_arithmetic_nonempty_lem I (Sum.inl j)) (ι ∘ e) = core_arithmetic_nonempty_lem I := by
    funext i
    rcases i with j | i
    · rfl
    · exact hι i
  let κ : IntermediateField ℚ (ArtinGaloisNs84 I) := IntermediateField.adjoin ℚ (Set.range fun j => core_arithmetic_nonempty_lem I (Sum.inl j))
  have h_step_hyp_21730 : κ.FG := ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hfg : (⊤ : IntermediateField κ (ArtinGaloisNs84 I)).FG := by
    refine ⟨(Set.finite_range (core_arithmetic_nonempty_lem I)).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro k _
    exact polynomial_rings_mem_lem_402 I (IntermediateField.adjoin κ (Set.range (core_arithmetic_nonempty_lem I)))
      (fun i => IntermediateField.subset_adjoin κ (Set.range (core_arithmetic_nonempty_lem I)) ⟨i, rfl⟩) k
  have hmem : ∀ i, core_arithmetic_nonempty_lem I i ∈ Algebra.adjoin κ (Set.range fun i : σ => core_arithmetic_nonempty_lem I (Sum.inr i)) := by
    rintro (j | i)
    · exact Subalgebra.algebraMap_mem _
        (⟨core_arithmetic_nonempty_lem I (Sum.inl j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ : κ)
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range fun i : σ => core_arithmetic_nonempty_lem I (Sum.inr i)))
      (ArtinGaloisNs84 I) := by
    refine ⟨fun k => ?_⟩
    obtain ⟨p, q, rfl⟩ := mvpoly_poly_eq_lem_2038 I k
    have ha := artin_galois_mem_of_mvpoly_poly_lem_90 _ _ hmem p
    have hb := artin_galois_mem_of_mvpoly_poly_lem_90 _ _ hmem q
    by_cases hq : aeval (core_arithmetic_nonempty_lem I) q = 0
    · rw [hq, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨_, hb⟩ * Polynomial.X - Polynomial.C ⟨_, ha⟩, fun h0 => hq ?_, ?_⟩
      · have h1 := Polynomial.ext_iff.mp h0 1
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero,
          if_true, one_ne_zero, if_false, sub_zero] at h1
        exact congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change aeval (core_arithmetic_nonempty_lem I) q * (aeval (core_arithmetic_nonempty_lem I) p / aeval (core_arithmetic_nonempty_lem I) q) - aeval (core_arithmetic_nonempty_lem I) p = 0
        rw [mul_comm, div_mul_cancel₀ _ hq, sub_self]
  obtain ⟨t, primeSpectrumIdealPrimeDef, hbasis⟩ := exists_isTranscendenceBasis_subset (R := κ)
    (Set.range fun i : σ => core_arithmetic_nonempty_lem I (Sum.inr i))
  haveI : Finite t := ((Set.finite_range _).subset primeSpectrumIdealPrimeDef).to_subtype
  have hpre : ∀ j : Fin (Nat.card t), ∃ i : σ,
      core_arithmetic_nonempty_lem I (Sum.inr i) = ((Finite.equivFin t).symm j : ArtinGaloisNs84 I) :=
    fun j => primeSpectrumIdealPrimeDef ((Finite.equivFin t).symm j).2
  choose T hT using hpre
  have h_step_hyp_12610 : IsTranscendenceBasis κ fun j => core_arithmetic_nonempty_lem I (Sum.inr (T j)) := by
    have h2 : (fun j => core_arithmetic_nonempty_lem I (Sum.inr (T j))) = Subtype.val ∘ (Finite.equivFin t).symm := funext hT
    rw [h2]
    exact IsTranscendenceBasis.comp_equiv (Finite.equivFin t).symm hbasis
  obtain ⟨D, h_step_hyp_23160, h_sum_hyp_218⟩ := dual (ArtinGaloisNs84 I) κ (Nat.card t) _ h_step_hyp_12610
  let X : PolynomialRingsNs44 :=
    { K := ArtinGaloisNs84 I
      field := inferInstance
      charZero := inferInstance
      κ := κ
      val_fld_5326 := h_step_hyp_21730
      fg := hfg
      s := Nat.card t
      T := fun j => core_arithmetic_nonempty_lem I (Sum.inr (T j))
      basis := h_step_hyp_12610
      D := D
      vertical := h_step_hyp_23160
      dual := h_sum_hyp_218 }
  refine ⟨X, fun j => core_arithmetic_nonempty_lem I (Sum.inl j), ι, T, rfl, ?_, ?_, ?_⟩
  · funext j
    exact (hι (T j)).symm
  · rw [hx, eq_top_iff]
    intro k _
    exact polynomial_rings_mem_lem_402 I (IntermediateField.adjoin ℚ (Set.range (core_arithmetic_nonempty_lem I)))
      (fun i => IntermediateField.subset_adjoin ℚ (Set.range (core_arithmetic_nonempty_lem I)) ⟨i, rfl⟩) k
  · intro f
    rw [hx]
    exact @mvpoly_poly_ideal_iff_lem_4 _ _ I _ (Ring.toIntAlgebra _) f

end Arithmetic2.V.ArtinGaloisNs60
