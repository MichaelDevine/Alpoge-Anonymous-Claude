module
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open aux_sym_5167.V.aux_sym_7037

namespace AuxNs6488

namespace MvpolyPolyNs71

theorem of_alg_hom_lem_105 {Ω C ι : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω]
    (w : ι → Ω) (h : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen w) x) : IsAlgClosed C := by
  let A := algebraicClosure (gen w) Ω
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed (gen w)
  have hmem : ∀ c : C, algebraMap C Ω c ∈ A := fun c => mem_algebraicClosure_iff.2 ((h _).1 ⟨c, rfl⟩)
  let e : C →+* A := (algebraMap C Ω).codRestrict A hmem
  have hbij : Function.Bijective e := by
    refine ⟨fun a b hab => (algebraMap C Ω).injective (congrArg Subtype.val hab), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (h z).2 (mem_algebraicClosure_iff.1 z.2)
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv A C (RingEquiv.ofBijective e hbij).symm

def auxDef_8393 (C σ : Type) [Field C] [DecidableEq σ] (i₀ : σ) : MvPolynomial σ C ≃ₐ[C] MvPolynomial σ C :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i => MvPolynomial.X i + if i = i₀ then 1 else 0)
    (MvPolynomial.aeval fun i => MvPolynomial.X i - if i = i₀ then 1 else 0)
    (MvPolynomial.algHom_ext fun i => by by_cases h : i = i₀ <;> simp [h])
    (MvPolynomial.algHom_ext fun i => by by_cases h : i = i₀ <;> simp [h])

theorem alg_hom_eq_lem_10 {Ω C : Type} [Field Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω] {x : Ω}
    (hx : Transcendental C x) : ∃ φ : Ω ≃ₐ[C] Ω, φ x = x + 1 := by
  classical
  have hs : AlgebraicIndepOn C id ({x} : Set Ω) :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set Ω))).2 hx
  obtain ⟨t, hxt, hb⟩ := exists_isTranscendenceBasis_superset hs
  let i₀ : t := ⟨x, hxt rfl⟩
  let A := Algebra.adjoin C (Set.range ((↑) : t → Ω))
  haveI : IsAlgClosure A Ω := ⟨inferInstance, hb.isAlgebraic⟩
  let τ : A ≃ₐ[C] A := hb.1.aevalEquiv.symm.trans ((auxDef_8393 C t i₀).trans hb.1.aevalEquiv)
  let Φ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω τ.toRingEquiv
  have hΦ : ∀ a : A, Φ (algebraMap A Ω a) = algebraMap A Ω (τ a) := fun a =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω τ.toRingEquiv a
  refine ⟨AlgEquiv.ofRingEquiv (f := Φ) fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply C A Ω, hΦ, AlgEquiv.commutes]
  · have hX : hb.1.aevalEquiv (MvPolynomial.X i₀) = (⟨x, Algebra.subset_adjoin ⟨i₀, rfl⟩⟩ : A) :=
      Subtype.ext (by simpa [i₀] using hb.1.algebraMap_aevalEquiv (MvPolynomial.X i₀))
    have h1 : x = algebraMap A Ω (hb.1.aevalEquiv (MvPolynomial.X i₀)) := by rw [hX]; rfl
    change Φ x = x + 1
    conv_lhs => rw [h1]
    rw [hΦ]
    simp only [τ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rw [AlgebraicIndependent.algebraMap_aevalEquiv]
    simp [auxDef_8393, i₀]

theorem alg_hom_lem_8 {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω] {x : Ω}
    (hx : Transcendental C x) : (Set.range fun φ : Ω ≃ₐ[C] Ω => φ x).Infinite := by
  obtain ⟨φ, hφ⟩ := alg_hom_eq_lem_10 hx
  have aux_sym_5406 : ∀ n : ℕ, (φ ^ n) x = x + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_natCast, hφ]; push_cast; ring
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + n) (fun m n h => ?_) fun n => ⟨φ ^ n, aux_sym_5406 n⟩
  simpa using h

end MvpolyPolyNs71

open MvpolyPolyNs71 in
theorem aux_mem_lem_906 {Ω C ι : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω]
    (u : ι → C) (aux_sym_446 : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x)
    (x : Ω) (hx : (Set.range fun φ : Ω ≃ₐ[C] Ω => φ x).Finite) : x ∈ (algebraMap C Ω).range := by
  haveI := of_alg_hom_lem_105 _ aux_sym_446
  have halg : IsAlgebraic C x := by
    by_contra h
    exact alg_hom_lem_8 h hx
  rw [← minpoly.natDegree_eq_one_iff]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible halg.isIntegral))

end AuxNs6488

end AuxNs3019.AuxNs3294
