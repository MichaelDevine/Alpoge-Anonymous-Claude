import Mathlib
import Reductions.Derivation.DerivationMvpolyFinrank
import Reductions.MvPolynomial.MvpolyIdealLocalRing
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem local_ring_iff_of_scheme_lem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    X.presheaf.germ U x hx s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      s ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let h_step_23848 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_step_26072 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h := IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal s
  exact h

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem ideal_local_ring_eq_of_finset_lem (hU : IsAffineOpen U)
    (c : AuxNs4495 p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (d : ℕ) (f : Fin d → Γ(X, U)),
      (∀ i, X.presheaf.germ U x hx (f i) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ∧
      (∀ j ∈ J₀, ∃ i, f i = c.aux_sym_271 j) ∧
      Ideal.span (Set.range fun i => X.presheaf.germ U x hx (f i)) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      (d : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) := by
  let h_step_33530 : Algebra (mvpolyDef_194 k m) Γ(X, U) := c.algebra
  have h_step_19020 : Algebra.Etale (mvpolyDef_194 k m) Γ(X, U) := c.mvpoly_lem_101 hU
  let h_step_23848 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_step_26072 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have halg : ∀ t : Γ(X, U),
      algebraMap Γ(X, U) (X.presheaf.stalk x) t = X.presheaf.germ U x hx t := fun _ => rfl
  have h_step_40667 : ∀ j : Fin m, mvpolyAlgHomDef_22 k m Γ(X, U) j = c.aux_sym_271 j := by
    intro j
    show c.ringHomDef_81 (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.aux_sym_271 j
    exact c.mvpoly_eq_lem_43 j
  have hq : ∀ j ∈ J₀, mvpolyAlgHomDef_22 k m Γ(X, U) j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    rw [h_step_40667 j]
    exact (local_ring_iff_of_scheme_lem hU x hx (c.aux_sym_271 j)).mp (hJ₀ j hj)
  obtain ⟨d, f, hf1, hf2, h_step_39363, h_step_56128⟩ :=
    ideal_local_ring_eq_of_localization_lem_2 k m Γ(X, U)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal (X.presheaf.stalk x) J₀ hq
  refine ⟨d, f, ?_, ?_, ?_, h_step_56128⟩
  · intro i
    exact (local_ring_iff_of_scheme_lem hU x hx (f i)).mpr (hf1 i)
  · intro j hj
    obtain ⟨i, hi⟩ := hf2 j hj
    exact ⟨i, by rw [hi, h_step_40667 j]⟩
  · simpa only [halg] using h_step_39363

theorem eq_of_finset_lem_50 (hU : IsAffineOpen U)
    (c : AuxNs4495 p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, c.aux_sym_271 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.aux_sym_271 j) ∧
      idealLocalRingDef (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨d, f, -, h2, h3, h4⟩ :=
    ideal_local_ring_eq_of_finset_lem hU c x hx J₀
      (fun j hj => (local_ring_iff_of_scheme_lem hU x hx (c.aux_sym_271 j)).mpr (hJ₀ j hj))
  exact ⟨d, f, h2, h3, h4⟩

theorem eq_of_local_ring_finset_lem
    (hU : IsAffineOpen U) (c : AuxNs4495 p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.aux_sym_271 j) ∧
      idealLocalRingDef (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) :=
  eq_of_finset_lem_50 hU c x hx J₀
    (fun j hj => (local_ring_iff_of_scheme_lem hU x hx (c.aux_sym_271 j)).mp (hJ₀ j hj))

theorem aux_exists_lem_485 (hU : IsAffineOpen U)
    (c : AuxNs4495 p U m) (x : X) (hx : x ∈ U) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      idealLocalRingDef (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨n, f, -, hf⟩ :=
    eq_of_finset_lem_50 hU c x hx ∅ (by simp)
  exact ⟨n, f, hf⟩

end AuxNs6572
