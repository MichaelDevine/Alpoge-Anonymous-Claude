module
public import Proofs.ArtinGalois.CoreArithmeticNs2408ArtinGaloisStruct306

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal

namespace ArtinGaloisNs626

theorem supp_prod_mem_of_lin_indep_lem {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A] {z : ι → A}
    (hz : AlgebraicIndependent R z) :
    LinearIndependent R fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i := by
  have h := (MvPolynomial.basisMonomials ι R).linearIndependent.map' (MvPolynomial.aeval z).toLinearMap
    (LinearMap.ker_eq_bot.2 hz)
  convert h using 1
  funext d
  simp [MvPolynomial.aeval_monomial, Finsupp.prod]

variable {F Ω : Type} [Field F] [Algebra ArtinGaloisStruct462 F] [Field Ω] [Algebra ArtinGaloisStruct462 Ω]

theorem artin_galois_prop_of_lin_indep_lem_2 (f : F →ₐ[ArtinGaloisStruct462] Ω) (L' : IntermediateField ArtinGaloisStruct462 Ω)
    (hf : ∀ (n : ℕ) (x : Fin n → F), LinearIndependent ArtinGaloisStruct462 x → LinearIndependent L' (f ∘ x))
    (A : Subalgebra ArtinGaloisStruct462 Ω) (hA : ∀ a ∈ A, a ∈ L') {ι : Type} {z : ι → F}
    (hz : AlgebraicIndependent ArtinGaloisStruct462 z) : AlgebraicIndependent A (f ∘ z) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  have hmono := supp_prod_mem_of_lin_indep_lem hz
  have hL : LinearIndependent L' (f ∘ fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hf s.card ((fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) ∘ Subtype.val ∘ s.equivFin.symm)
      (hmono.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    exact (linearIndependent_equiv s.equivFin.symm).1 this
  rw [linearIndependent_iff'] at hL
  have hsum : ∑ d ∈ p.support, (⟨(p.coeff d : Ω), hA _ (p.coeff d).2⟩ : L') •
      (f ∘ fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) d = 0 := by
    rw [← hp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Algebra.smul_def, map_prod, map_pow]
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ p.support
  · have h0 := congrArg Subtype.val (hL p.support _ hsum d hd)
    exact Subtype.ext h0
  · exact MvPolynomial.notMem_support_iff.1 hd

theorem artin_galois_prop_lem_536 {g : ℕ} (a : F →ₐ[ArtinGaloisStruct462] Ω) (T : Fin g → F) (K0 : IntermediateField ArtinGaloisStruct462 Ω)
    (hT : ∀ k, a (T k) ∈ K0) [FiniteDimensional (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)) F] (m : F) :
    IsIntegral K0 (a m) := by
  have hM : ∀ y ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T), a y ∈ K0 := by
    have hle : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T) ≤ K0.comap a := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact hT k
    exact fun y hy => hle hy
  let ρ : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T) →+* K0 :=
    { toFun := fun y => ⟨a (y : F), hM y y.2⟩
      map_one' := Subtype.ext (map_one a)
      map_mul' := fun y y' => Subtype.ext (map_mul a (y : F) y')
      map_zero' := Subtype.ext (map_zero a)
      map_add' := fun y y' => Subtype.ext (map_add a (y : F) y') }
  exact IsIntegral.map_of_comp_eq ρ (a : F →+* Ω) (RingHom.ext fun y => rfl) (IsIntegral.of_finite _ m)

theorem artin_galois_mem_lem_1254 {g : ℕ} {ι : Type} [Fintype ι] (a : F →ₐ[ArtinGaloisStruct462] Ω) (T : Fin g → F)
    (K0 : IntermediateField ArtinGaloisStruct462 Ω) (hT : ∀ k, a (T k) ∈ K0)
    (β : Module.Basis ι (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)) F) (X : IntermediateField K0 Ω)
    (hX : ∀ k, a (β k) ∈ X) (m : F) : a m ∈ X := by
  have hle : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T) ≤ K0.comap a := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    exact hT k
  rw [← β.sum_repr m, map_sum]
  refine sum_mem fun k _ => ?_
  rw [Algebra.smul_def, map_mul]
  exact mul_mem (IntermediateField.algebraMap_mem X ⟨_, hle (β.repr m k).2⟩) (hX k)

public theorem artin_galois_eq_lem_5430 : ArtinGaloisStruct306 := by
  intro F E Ω _ _ _ _ _ _ a b g g' T T' mvpoly_poly_tot_deg_le_lem_206 hT hT'
  classical
  obtain ⟨_, hind, htop⟩ := mvpoly_poly_tot_deg_le_lem_206
  have hb : AlgebraicIndependent ArtinGaloisStruct462 (b ∘ T') := hT'.1.map' (b : E →+* Ω).injective
  have hL : ∀ (n : ℕ) (x : Fin n → F), LinearIndependent ArtinGaloisStruct462 x → LinearIndependent b.fieldRange (a ∘ x) := by
    intro n x hx
    letI : Algebra E Ω := (b : E →+* Ω).toAlgebra
    have hq : (algebraMap ArtinGaloisStruct462 F).toAlgebra = ‹Algebra ArtinGaloisStruct462 F› := Algebra.algebra_ext _ _ fun _ => rfl
    have h := hind n x (by rw [hq]; exact hx)
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro l hl i
    choose e he using fun j => AlgHom.mem_fieldRange.1 (l j).2
    have h0 := h e (by
      simp only [Function.comp_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hl ⊢
      simpa [he] using hl)
    exact Subtype.ext (by simp [← he i, h0 i])
  have ha : AlgebraicIndependent (Algebra.adjoin ArtinGaloisStruct462 (Set.range (b ∘ T'))) (a ∘ T) :=
    artin_galois_prop_of_lin_indep_lem_2 a b.fieldRange hL _
      (fun y hy => Algebra.adjoin_le (S := b.fieldRange.toSubalgebra)
        (by rintro _ ⟨i, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨T' i, rfl⟩) hy) hT.1
  have happ : Fin.append (a ∘ T) (b ∘ T') = Sum.elim (a ∘ T) (b ∘ T') ∘ finSumFinEquiv.symm := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h_inj_hyp_40 : AlgebraicIndependent ArtinGaloisStruct462 (Fin.append (a ∘ T) (b ∘ T')) := by
    rw [happ]
    exact (hb.sumElim ha).comp _ finSumFinEquiv.symm.injective
  refine ⟨h_inj_hyp_40, ?_⟩
  set K0 := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (Fin.append (a ∘ T) (b ∘ T')))
  have h_step_hyp_40784 : ∀ k, a (T k) ∈ K0 := fun k =>
    IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd g' k, by simp⟩
  have h_step_hyp_39754 : ∀ k, b (T' k) ∈ K0 := fun k =>
    IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd g k, by simp⟩
  haveI := hT.2
  haveI := hT'.2
  let h_eq_hyp_1286 := Module.finBasis (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)) F
  let h_eq_hyp_1116 := Module.finBasis (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T')) E
  let S : Set Ω := Set.range (fun k => a (h_eq_hyp_1286 k)) ∪ Set.range (fun k => b (h_eq_hyp_1116 k))
  haveI : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  have hint : ∀ z ∈ S, IsIntegral K0 z := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact artin_galois_prop_lem_536 a T K0 h_step_hyp_40784 _
    · exact artin_galois_prop_lem_536 b T' K0 h_step_hyp_39754 _
  set X := IntermediateField.adjoin K0 S
  haveI hX : FiniteDimensional K0 X := IntermediateField.finiteDimensional_adjoin hint
  have h_step_hyp_25086 : X = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : Subfield.closure (Set.range (b : E →+* Ω) ∪ Set.range (a : F →+* Ω)) ≤
        (X.restrictScalars ArtinGaloisStruct462).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).2 (artin_galois_mem_lem_1254 b T' K0 h_step_hyp_39754 h_eq_hyp_1116 X
          (fun k => IntermediateField.subset_adjoin K0 S (Or.inr ⟨k, rfl⟩)) m)
      · exact (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).2 (artin_galois_mem_lem_1254 a T K0 h_step_hyp_40784 h_eq_hyp_1286 X
          (fun k => IntermediateField.subset_adjoin K0 S (Or.inl ⟨k, rfl⟩)) m)
    have hz : z ∈ Subfield.closure (Set.range (b : E →+* Ω) ∪ Set.range (a : F →+* Ω)) := by
      rw [htop]
      exact Subfield.mem_top z
    exact (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).1 (hle hz)
  rw [h_step_hyp_25086] at hX
  exact (IntermediateField.topEquiv (F := K0) (E := Ω)).toLinearEquiv.finiteDimensional

end ArtinGaloisNs626
end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
