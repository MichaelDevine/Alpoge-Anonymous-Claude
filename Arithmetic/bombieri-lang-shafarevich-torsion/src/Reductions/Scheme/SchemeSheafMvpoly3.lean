import Mathlib
import Reductions.Scheme.SchemeMvpolyIdealIff
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

private theorem aux_lem_11404 (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    Nontrivial Γ(X, U) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  have := hs
  have h1 : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [Subsingleton.elim (1 : Γ(X, U)) 0]
    exact Ideal.zero_mem _
  exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private theorem le_of_sheaf_lem_19 (I : X.IdealSheafData)
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (hxI : x ∈ I.support) :
    I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨U, hU⟩) hx).mp hxI
  rw [Scheme.mem_zeroLocus_iff] at h1
  intro f hf
  rw [← local_ring_iff_of_scheme_lem hU x hx f, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact h1 f hf ((X.mem_basicOpen f x hx).mpr hu)

private theorem aux_sym_10295 (hU : IsAffineOpen U) (c : AuxNs4495 p U m)
    (x : X) (hx : x ∈ U) : Function.Injective c.aux_sym_271 := by
  let inst : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.mvpoly_lem_101 hU
  have : Nontrivial Γ(X, U) := aux_lem_11404 hU x hx
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := inferInstance
  have := Module.Flat.isTorsionFree (R := MvPolynomial (ULift.{u} (Fin m)) k) (M := Γ(X, U))
  have h_step_4274 : Function.Injective
      (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hinj : Function.Injective ⇑c.ringHomDef_81 := h_step_4274
  intro a b hab
  have h1 : (MvPolynomial.X (ULift.up a) : MvPolynomial (ULift.{u} (Fin m)) k)
      = MvPolynomial.X (ULift.up b) := by
    apply hinj
    rw [AuxNs4495.mvpoly_eq_lem_43, AuxNs4495.mvpoly_eq_lem_43, hab]
  have h2 : (ULift.up a : ULift.{u} (Fin m)) = ULift.up b := MvPolynomial.X_injective h1
  exact congrArg ULift.down h2

theorem card_le_of_finset_lem_52 (hU : IsAffineOpen U) (c : AuxNs4495 p U m)
    (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (aux_sym_5952 : ∀ j ∈ J, c.aux_sym_271 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  classical
  obtain ⟨d, f, -, hf2, -, hd⟩ :=
    ideal_local_ring_eq_of_finset_lem hU c x hx J
      (fun j hj => (local_ring_iff_of_scheme_lem hU x hx (c.aux_sym_271 j)).mpr (aux_sym_5952 j hj))
  rw [← hd]
  rcases Finset.eq_empty_or_nonempty J with rfl | h_step_9750
  · simp only [Finset.card_empty]
    exact_mod_cast Nat.zero_le d
  · obtain ⟨j₀, aux_sym_1391⟩ := h_step_9750
    obtain ⟨i₀, -⟩ := hf2 j₀ aux_sym_1391
    have hch : ∀ j : Fin m, ∃ i : Fin d, j ∈ J → f i = c.aux_sym_271 j := by
      intro j
      by_cases hj : j ∈ J
      · obtain ⟨i, hi⟩ := hf2 j hj
        exact ⟨i, fun _ => hi⟩
      · exact ⟨i₀, fun h => absurd h hj⟩
    choose g hg using hch
    have aux_sym_5060 : ∀ a ∈ J, g a ∈ (Finset.univ : Finset (Fin d)) := fun a _ => Finset.mem_univ _
    have h_step_43602 : Set.InjOn g (J : Set (Fin m)) := by
      intro a ha b hb hab
      have h1 : c.aux_sym_271 a = c.aux_sym_271 b := by
        rw [← hg a (Finset.mem_coe.mp ha), ← hg b (Finset.mem_coe.mp hb), hab]
      exact aux_sym_10295 hU c x hx h1
    have hcard : J.card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_card_of_injOn g aux_sym_5060 h_step_43602
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact_mod_cast hcard

theorem card_le_of_local_ring_finset_lem (hU : IsAffineOpen U)
    (c : AuxNs4495 p U m) (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (aux_sym_5952 : ∀ j ∈ J, X.presheaf.germ U x hx (c.aux_sym_271 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) :=
  card_le_of_finset_lem_52 hU c x hx J
    (fun j hj => (local_ring_iff_of_scheme_lem hU x hx (c.aux_sym_271 j)).mp (aux_sym_5952 j hj))

theorem mem_of_sheaf_lem_10
    (hU : IsAffineOpen U) (c : AuxNs4495 p U m)
    (j : Fin m) (D : X.IdealSheafData) (hD : schemeSheafComapDef_13 D U = c.finsetDef_119 {j})
    (x : X) (hx : x ∈ U) (hxD : x ∈ D.support) :
    c.aux_sym_271 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : D.ideal ⟨U, hU⟩ = Ideal.span (c.aux_sym_271 '' ((({j} : Finset (Fin m))) : Set (Fin m))) :=
    AuxNs4495.ideal_eq_of_sheaf_finset_lem c hU D {j} hD
  have h2 : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    le_of_sheaf_lem_19 D hU hx hxD
  refine h2 ?_
  rw [h1]
  exact Ideal.subset_span ⟨j, by simp, rfl⟩

end AuxNs6572
