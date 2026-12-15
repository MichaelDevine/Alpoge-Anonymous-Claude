import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal136
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyStruct218
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem ideal_iff_of_scheme_lem_4 {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    X.presheaf.germ U x hx s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      s ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let h_step_hyp_26966 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_prime_hyp_12 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h := IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal s
  exact h

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem ideal_exists_lem_46 (hU : IsAffineOpen U)
    (c : SchemesCurvesNs632 p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (d : ℕ) (f : Fin d → Γ(X, U)),
      (∀ i, X.presheaf.germ U x hx (f i) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ∧
      (∀ j ∈ J₀, ∃ i, f i = c.artinGaloisDef_50 j) ∧
      Ideal.span (Set.range fun i => X.presheaf.germ U x hx (f i)) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      (d : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) := by
  let h_step_hyp_37966 : Algebra (MvpolyPolyStruct218 k m) Γ(X, U) := c.algebra
  have h_step_hyp_21506 : Algebra.Etale (MvpolyPolyStruct218 k m) Γ(X, U) := c.mvpoly_poly_prop_lem_136 hU
  let h_step_hyp_26966 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_prime_hyp_12 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have halg : ∀ t : Γ(X, U),
      algebraMap Γ(X, U) (X.presheaf.stalk x) t = X.presheaf.germ U x hx t := fun _ => rfl
  have h_step_hyp_46074 : ∀ j : Fin m, schemesCurvesDef_648 k m Γ(X, U) j = c.artinGaloisDef_50 j := by
    intro j
    show c.idealDef_158 (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.artinGaloisDef_50 j
    exact c.mvpoly_poly_eq_lem_468 j
  have hq : ∀ j ∈ J₀, schemesCurvesDef_648 k m Γ(X, U) j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    rw [h_step_hyp_46074 j]
    exact (ideal_iff_of_scheme_lem_4 hU x hx (c.artinGaloisDef_50 j)).mp (hJ₀ j hj)
  obtain ⟨d, f, hf1, hf2, h_step_hyp_44570, h_step_hyp_63382⟩ :=
    ideal_exists_of_prime_lem_10 k m Γ(X, U)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal (X.presheaf.stalk x) J₀ hq
  refine ⟨d, f, ?_, ?_, ?_, h_step_hyp_63382⟩
  · intro i
    exact (ideal_iff_of_scheme_lem_4 hU x hx (f i)).mpr (hf1 i)
  · intro j hj
    obtain ⟨i, hi⟩ := hf2 j hj
    exact ⟨i, by rw [hi, h_step_hyp_46074 j]⟩
  · simpa only [halg] using h_step_hyp_44570

theorem schemes_curves_exists_of_ideal_lem_4 (hU : IsAffineOpen U)
    (c : SchemesCurvesNs632 p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, c.artinGaloisDef_50 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.artinGaloisDef_50 j) ∧
      IsSchemesCurvesPropPred (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨d, f, -, h2, h3, h4⟩ :=
    ideal_exists_lem_46 hU c x hx J₀
      (fun j hj => (ideal_iff_of_scheme_lem_4 hU x hx (c.artinGaloisDef_50 j)).mpr (hJ₀ j hj))
  exact ⟨d, f, h2, h3, h4⟩

theorem schemes_curves_exists_of_ideal_lem_14
    (hU : IsAffineOpen U) (c : SchemesCurvesNs632 p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.artinGaloisDef_50 j) ∧
      IsSchemesCurvesPropPred (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) :=
  schemes_curves_exists_of_ideal_lem_4 hU c x hx J₀
    (fun j hj => (ideal_iff_of_scheme_lem_4 hU x hx (c.artinGaloisDef_50 j)).mp (hJ₀ j hj))

theorem schemes_curves_exists_lem_266 (hU : IsAffineOpen U)
    (c : SchemesCurvesNs632 p U m) (x : X) (hx : x ∈ U) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      IsSchemesCurvesPropPred (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨n, f, -, hf⟩ :=
    schemes_curves_exists_of_ideal_lem_4 hU c x hx ∅ (by simp)
  exact ⟨n, f, hf⟩

end SchemesCurvesNs936
