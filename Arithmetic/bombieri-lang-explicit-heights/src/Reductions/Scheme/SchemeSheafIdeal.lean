import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafIdealEq9
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq2
import Reductions.Scheme.SchemeSheafDerivationEq2
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafMvpolyEq8
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafIdealIff3
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafKaehlerEq
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

section auxDef_8931

variable (k : Type u) [Field k] {P₁ : Scheme.{u}} (q : P₁ ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType q]

def sheafDef_26 (A₁ : P₁.IdealSheafData) (m : ℕ) (H₁ : P₁.IdealSheafData) (x : P₁) : Prop :=
  ∃ U : P₁.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (aux_sym_2398 A₁ m) (U : Set ↥P₁) ∧ schemeSheafComapDef_13 H₁ U = ⊤) ∨
      (∃ (n : ℕ) (c : AuxNs4495 q U n) (j : Fin n),
        schemeSheafComapDef_13 H₁ U = c.finsetDef_119 {j} ∧ sheafDef_23 k q A₁ m c j))

theorem iff_of_sheaf_lem_8 (A₁ : P₁.IdealSheafData) (m : ℕ)
    (H₁ : P₁.IdealSheafData) :
    AuxNs4589 k q A₁ m H₁ ↔ ∀ x : P₁, sheafDef_26 k q A₁ m H₁ x :=
  Iff.rfl

end auxDef_8931

section Transport

private theorem eq_of_scheme_sheaf_lem_142 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ V : Y.affineOpens, A.ideal V = B.ideal V) : A = B :=
  Scheme.IdealSheafData.ext (funext h)

private theorem le_of_scheme_sheaf_lem_97 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [iff_of_scheme_sheaf_lem_8]
  intro x
  rw [eq_of_sheaf_lem_50]
  exact Ideal.mul_le.2 fun r _ s hs => Ideal.mul_mem_left _ _ hs

private theorem le_of_scheme_sheaf_lem_12 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ I := by
  rw [iff_of_scheme_sheaf_lem_8]
  intro x
  rw [eq_of_sheaf_lem_50]
  exact Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem le_of_scheme_sheaf_lem_34 {X : Scheme.{u}} {I J : X.IdealSheafData}
    {U V : X.Opens} (hVU : V ≤ U) (h : schemeSheafComapDef_13 I U ≤ schemeSheafComapDef_13 J U) :
    schemeSheafComapDef_13 I V ≤ schemeSheafComapDef_13 J V := by
  have hI : ∀ K : X.IdealSheafData,
      schemeSheafComapDef_13 K V = (schemeSheafComapDef_13 K U).comap (X.homOfLE hVU) := by
    intro K
    rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
      Scheme.homOfLE_ι]
  rw [hI I, hI J]
  exact Scheme.IdealSheafData.comap_mono _ h

private theorem eq_of_scheme_sheaf_lem_259 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (hqc : QuasiCompact (schemeSheafDef_15 F T)) (hF : F = ⊤) :
    auxDef_72 F T = T := by
  have := hqc
  refine eq_of_scheme_sheaf_lem_142 (fun V => ?_)
  refine eq_of_scheme_sheaf_lem_310 F T V 1 ?_ isUnit_one
  rw [hF]
  simp

private theorem comap_eq_of_scheme_sheaf_lem_59 {P P₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z H : P.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z H)] (V : P.Opens)
    (h_step_26268 : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤) :
    schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) (π ⁻¹ᵁ V) = schemeSheafComapDef_13 (H.comap π) (π ⁻¹ᵁ V) := by
  have hqc : QuasiCompact (schemeSheafDef_15 (Z.comap ((π ⁻¹ᵁ V).ι ≫ π))
      (H.comap ((π ⁻¹ᵁ V).ι ≫ π))) := by
    rw [← comap_eq_of_scheme_sheaf_lem_200]
    exact of_scheme_sheaf_lem_129 π Z H (π ⁻¹ᵁ V)
  have h_step_32556 : schemeSheafDef_9 ((π ⁻¹ᵁ V).ι ≫ π) Z H = H.comap ((π ⁻¹ᵁ V).ι ≫ π) := by
    rw [comap_eq_of_scheme_sheaf_lem_8]
    exact eq_of_scheme_sheaf_lem_259 _ _ hqc h_step_26268
  rw [eq_of_scheme_sheaf_lem_172 π Z H (π ⁻¹ᵁ V), h_step_32556, comap_eq_of_scheme_sheaf_lem_196,
    Scheme.IdealSheafData.comap_comp]

private noncomputable def schemeDef_10 {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : AuxNs4495 p V n) [IsIso (π ∣_ V)] : AuxNs4495 (π ≫ p) (π ⁻¹ᵁ V) n where
  map := (π ∣_ V) ≫ c.map
  fld_2632 := by
    rw [Category.assoc, c.fld_2632, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  fld_2378 := by
    have := c.fld_2378
    infer_instance

private theorem comap_eq_of_scheme_finset_lem_8 {P P₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : P ⟶ Spec (CommRingCat.of k)} (π : P₁ ⟶ P) {V : P.Opens} {n : ℕ}
    (c : AuxNs4495 p V n) [IsIso (π ∣_ V)] (T : Finset (Fin n)) :
    (schemeDef_10 π c).finsetDef_119 T = (c.finsetDef_119 T).comap (π ∣_ V) := by
  rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.comap_eq_of_scheme_finset_lem_2]
  show (schemeSheafIdealDef k n T).comap ((π ∣_ V) ≫ c.map) = _
  rw [Scheme.IdealSheafData.comap_comp]

private theorem eq_of_scheme_sheaf_lem_298 {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : AuxNs4589 k p A μ H) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 p U n),
      schemeSheafComapDef_13 H U = ⊤ ∨ ∃ j, schemeSheafComapDef_13 H U = c.finsetDef_119 {j} := by
  obtain ⟨U, hU, hxU, h_step_49023⟩ := hH x
  rcases h_step_49023 with ⟨-, htop⟩ | ⟨n, c, j, h_step_5967, -⟩
  · obtain ⟨V, h_step_50721, hxV, hVU, h_step_24819, ⟨aux_sym_3048⟩⟩ := le_of_scheme_lem_46 p x U hxU
    exact ⟨V, hxV, h_step_50721, aux_sym_3048, Or.inl (eq_of_scheme_sheaf_lem_278 H hVU htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, h_step_5967⟩⟩

private theorem of_scheme_sheaf_lem_184 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]
    (A : X.IdealSheafData) (μ : ℕ) (H : X.IdealSheafData)
    (hH : AuxNs4589 k p A μ H) :
    AuxNs918 p [H] := by
  rw [iff_of_scheme_sheaf_lem_39]
  constructor
  · intro D hD
    simp only [List.mem_singleton] at hD
    subst hD
    exact of_sheaf_lem_19 D
      (fun x => eq_of_scheme_sheaf_lem_298 p A μ D hH x)
  · intro x
    refine of_scheme_sheaf_lem_128 ?_
    obtain ⟨U, hxU, n, c, h_step_49023⟩ := eq_of_scheme_sheaf_lem_298 p A μ H hH x
    rcases h_step_49023 with htop | ⟨j, hj⟩
    · refine ⟨U, hxU, n, c, (fun _ => none), ?_, ?_, ?_⟩
      · intro i _ i' _ t h1 _
        simp at h1
      · intro i hi _
        have aux_sym_8999 : i = 0 := Nat.lt_one_iff.mp hi
        subst aux_sym_8999
        simpa using htop
      · intro i _ t h
        simp at h
    · refine ⟨U, hxU, n, c, (fun i => match i with | 0 => some j | _ => none), ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        have e1 : i = 0 := Nat.lt_one_iff.mp hi
        have e2 : i' = 0 := Nat.lt_one_iff.mp hi'
        omega
      · intro i hi h
        have aux_sym_8999 : i = 0 := Nat.lt_one_iff.mp hi
        subst aux_sym_8999
        exact absurd (show (some j : Option (Fin n)) = none from h) (by simp)
      · intro i hi t h
        have aux_sym_8999 : i = 0 := Nat.lt_one_iff.mp hi
        subst aux_sym_8999
        have h_step_15035 : j = t := Option.some.inj (show (some j : Option (Fin n)) = some t from h)
        subst h_step_15035
        simpa using hj

theorem comap_le_of_scheme_sheaf_lem_8 (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [AlgebraicGeometry.Smooth (π ≫ p)]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData)
    (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (aux_sym_6778 : schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π) :
    (sheafDef_2 k p A μ).comap π ≤
      schemeSheafComapDef_21 π Z * sheafDef_2 k (π ≫ p) A₁ μ := by
  have hA1 : sheafComapDef_6 π Z A μ hπ hA = A₁ :=
    (eq_of_sheaf_comap_lem π Z A μ hπ hA A₁ aux_sym_6778).symm
  have h : (schemeSheafDef_58 k p (μ - 1) A).comap π ≤
      schemeSheafComapDef_21 π Z ^ (μ - (μ - 1)) *
        schemeSheafDef_58 k (π ≫ p) (μ - 1) (sheafComapDef_6 π Z A μ hπ hA) :=
    of_scheme_sheaf_lem_293 k p π Z E aux_sym_5944 hπ A μ hA (μ - 1)
      (Nat.sub_le μ 1)
  rw [hA1] at h
  have hμ1 : μ - (μ - 1) = 1 := by omega
  rw [hμ1, pow_one] at h
  rw [eq_of_sheaf_lem_46, eq_of_sheaf_lem_46]
  exact h

theorem mem_of_scheme_sheaf_lem_20 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (aux_sym_6778 : schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π) (y : P₁) (hy : y ∈ aux_sym_2398 A₁ μ) :
    π.base y ∈ aux_sym_2398 A μ := by
  by_contra hcon
  have hsucc : μ - 1 + 1 = μ := by omega
  have hz : aux_sym_9990 A (π.base y) ≤ ((μ - 1 : ℕ) : ℕ∞) := by
    rw [iff_of_scheme_sheaf_lem_35, hsucc]
    exact hcon
  have hA' : A ≤ Z ^ (μ - 1) := by
    refine le_trans hA ?_
    have aux_sym_5406 : Z ^ μ = Z ^ (μ - 1) * Z := by
      rw [← pow_succ]
      congr 1
      omega
    rw [aux_sym_5406]
    exact le_of_scheme_sheaf_lem_12 _ _
  have h_step_7257 : schemeSheafComapDef_21 π Z * A₁ = sheafComapDef_6 π Z A (μ - 1) hπ hA' := by
    refine eq_of_sheaf_comap_lem π Z A (μ - 1) hπ hA' _ ?_
    calc schemeSheafComapDef_21 π Z ^ (μ - 1) * (schemeSheafComapDef_21 π Z * A₁)
        = schemeSheafComapDef_21 π Z ^ (μ - 1 + 1) * A₁ := by rw [pow_succ, mul_assoc]
      _ = A.comap π := by rw [hsucc]; exact aux_sym_6778
  have h1 := le_of_scheme_sheaf_lem_101 k p π Z E aux_sym_5944 hπ A (μ - 1) hA' (π.base y) hz y rfl
  rw [← h_step_7257] at h1
  have hle : schemeSheafComapDef_21 π Z * A₁ ≤ A₁ := le_of_scheme_sheaf_lem_97 _ _
  have h2 : aux_sym_9990 A₁ y ≤ ((μ - 1 : ℕ) : ℕ∞) := le_trans (le_of_sheaf_lem_17 hle y) h1
  rw [iff_of_scheme_sheaf_lem_35, hsucc] at h2
  exact h2 hy

theorem le_of_scheme_sheaf_lem_37 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ aux_sym_2398 A μ) (H : P.IdealSheafData)
    (hH : AuxNs4589 k p A μ H) :
    H ≤ Z := by
  have h1 : (Z.support : Set ↥P) ⊆ (H.support : Set ↥P) :=
    hsupp.trans (hH.subset_of_sheaf_lem hμ)
  have h2 : (Z.support : Set ↥P) ⊆ aux_sym_2398 H 1 := by
    intro x hx
    rw [iff_of_sheaf_lem_5]
    exact h1 hx
  have h3 := le_of_scheme_sheaf_lem_56 p Z H E aux_sym_5944 1 h2
  rwa [pow_one] at h3

theorem of_scheme_sheaf_lem_25 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (aux_sym_6778 : schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π Z H)] {U' : P.Opens} (hU' : IsAffineOpen U')
    {m : ℕ} (c : AuxNs4495 p U' m) (S : Finset (Fin m)) (j₀ : Fin m) (aux_sym_1391 : j₀ ∈ S)
    (hZU : schemeSheafComapDef_13 Z U' = c.finsetDef_119 S)
    (h_step_5967 : schemeSheafComapDef_13 H U' = c.finsetDef_119 {j₀})
    (h_step_40667 : c.aux_sym_271 j₀ ∈ (sheafDef_2 k p A μ).ideal ⟨U', hU'⟩)
    (x₁ : P₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ U') :
    sheafDef_26 k (π ≫ p) A₁ μ (schemeSheafDef_9 π Z H) x₁ := by
  classical
  obtain ⟨s, hs, h_step_44510⟩ := mem_of_scheme_sheaf_lem_11 π c S hπ hZU x₁ hx₁
  set B := schemeSheafFinsetDef_5 π c S hπ hZU s hs with h_step_18648
  obtain ⟨V, _, hxV, h_step_23407, h_step_24819, -⟩ :=
    le_of_scheme_lem_46 (π ≫ p) x₁ B.domain h_step_44510
  have hE : schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) B.domain = B.aux_sym_7565.finsetDef_119 {s} :=
    B.eq_of_sheaf_lem_3 Z hs hZU
  have h_step_47782 : AuxNs5008 (B.aux_sym_7565.finsetDef_119 {s}) := by
    refine of_sheaf_lem_14 (p := B.domain.ι ≫ (π ≫ p)) _ (fun x => ?_)
    exact ⟨⊤, trivial, m, B.aux_sym_7565.schemeDef_75 ⊤,
      Or.inr ⟨s, B.aux_sym_7565.eq_of_scheme_finset_lem_5 ⊤ {s}⟩⟩
  have key : schemeSheafComapDef_13 (H.comap π) B.domain ≤
      B.aux_sym_7565.finsetDef_119 {s} * schemeSheafComapDef_13 (sheafDef_2 k (π ≫ p) A₁ μ) B.domain := by
    have h1 : schemeSheafComapDef_13 (H.comap π) B.domain
        ≤ schemeSheafComapDef_13 ((sheafDef_2 k p A μ).comap π) B.domain := by
      rw [B.comap_of_sheaf_lem_11 H, B.comap_of_sheaf_lem_11 (sheafDef_2 k p A μ)]
      refine Scheme.IdealSheafData.comap_mono _ ?_
      rw [h_step_5967]
      exact (iff_of_sheaf_lem_4 k p hU' c j₀
        (sheafDef_2 k p A μ)).2 h_step_40667
    have h2 : schemeSheafComapDef_13 ((sheafDef_2 k p A μ).comap π) B.domain ≤
        schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z * sheafDef_2 k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.comap_mono _
        (comap_le_of_scheme_sheaf_lem_8 k p π Z E aux_sym_5944 hπ A A₁ μ hμ hA aux_sym_6778)
    have hmul : schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z * sheafDef_2 k (π ≫ p) A₁ μ) B.domain =
        schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) B.domain *
          schemeSheafComapDef_13 (sheafDef_2 k (π ≫ p) A₁ μ) B.domain :=
      Scheme.IdealSheafData.aux_sym_10190 _ _ _
    rw [hmul, hE] at h2
    exact h1.trans h2
  by_cases hj : j₀ = s
  · have h_step_14330 : schemeSheafComapDef_13 H U' = c.finsetDef_119 {s} := by rw [h_step_5967, hj]
    have hcomap : schemeSheafComapDef_13 (H.comap π) B.domain = B.aux_sym_7565.finsetDef_119 {s} :=
      B.comap_eq_of_sheaf_lem_23 H h_step_14330
    have hST : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) B.domain        = ⊤ :=
      B.eq_of_sheaf_lem_29 Z H hs hZU h_step_14330
    have htop : schemeSheafComapDef_13 (sheafDef_2 k (π ≫ p) A₁ μ)       B.domain = ⊤ := by
      refine top_le_iff.1 (h_step_47782.le_of_sheaf_lem_25 ?_)
      rw [Scheme.IdealSheafData.mul_top]
      exact le_trans (le_of_eq hcomap.symm) key
    have hdisj : Disjoint (aux_sym_2398 A₁ μ) ((V : Set ↥P₁)) := by
      rw [Set.disjoint_left]
      intro x hxc hxV
      have hx1 : x ∈ (sheafDef_2 k (π ≫ p) A₁ μ).support  :=
        mem_of_sheaf_lem_2 k (π ≫ p)                              A₁ hμ hxc
      exact of_scheme_sheaf_lem_19 _ B.domain                         htop x (h_step_23407 hxV) hx1
    exact ⟨V, h_step_24819, hxV, Or.inl ⟨hdisj, eq_of_scheme_sheaf_lem_278     _ h_step_23407 hST⟩⟩
  · have hcomap : schemeSheafComapDef_13 (H.comap π) B.domain =
        B.aux_sym_7565.finsetDef_119 {j₀} * B.aux_sym_7565.finsetDef_119 {s} :=
      B.comap_of_sheaf_lem_13 H j₀ aux_sym_1391 hj h_step_5967
    have hST : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) B.domain = B.aux_sym_7565.finsetDef_119 {j₀} :=
      B.eq_of_sheaf_lem_14 Z H hs hZU j₀ aux_sym_1391 hj h_step_5967
    have aux_sym_2239 : B.aux_sym_7565.finsetDef_119 {j₀} ≤
        schemeSheafComapDef_13 (sheafDef_2 k (π ≫ p) A₁ μ) B.domain := by
      refine h_step_47782.le_of_sheaf_lem_25 ?_
      rw [mul_comm (B.aux_sym_7565.finsetDef_119 {s}) (B.aux_sym_7565.finsetDef_119 {j₀})]
      exact le_trans (le_of_eq hcomap.symm) key
    have h_step_19105 : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) V =
        (B.aux_sym_7565.aux_decl_105 h_step_23407).finsetDef_119 {j₀} :=
      eq_of_sheaf_finset_lem_3 h_step_23407 B.aux_sym_7565 (schemeSheafDef_9 π Z H) {j₀} hST
    refine ⟨V, h_step_24819, hxV, Or.inr ⟨m, B.aux_sym_7565.aux_decl_105 h_step_23407, j₀, h_step_19105, ?_⟩⟩
    show (B.aux_sym_7565.aux_decl_105 h_step_23407).finsetDef_119 {j₀} ≤
      schemeSheafComapDef_13 (sheafDef_2 k (π ≫ p) A₁ μ) V
    have h4 : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) B.domain ≤
        schemeSheafComapDef_13 (sheafDef_2 k (π ≫ p) A₁ μ) B.domain := by
      rw [hST]; exact aux_sym_2239
    have h5 := le_of_scheme_sheaf_lem_34 h_step_23407 h4
    rw [← h_step_19105]
    exact h5

theorem of_scheme_sheaf_lem_182 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ aux_sym_2398 A μ) (hA : A ≤ Z ^ μ)
    (aux_sym_6778 : schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π Z H)]
    (hH : AuxNs4589 k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∈ Z.support) :
    sheafDef_26 k (π ≫ p) A₁ μ (schemeSheafDef_9 π Z H) x₁ := by
  classical
  have h_step_19002 : π.base x₁ ∈ aux_sym_2398 A μ := hsupp hx₁
  have aux_sym_4595 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    of_sheaf_list_lem_17 Z E aux_sym_5944
  have h_step_52396 : AuxNs3933 p Z ([] : List P.IdealSheafData) := of_scheme_sheaf_lem_91 p Z
  have h_step_29535 : H ≤ Z := le_of_scheme_sheaf_lem_37 k p Z E aux_sym_5944 A μ hμ hsupp H hH
  have h_step_52795 : AuxNs918 p (H :: ([] : List P.IdealSheafData)) :=
    of_scheme_sheaf_lem_184 p A μ H hH
  obtain ⟨U, hU, h_step_25586, m, c, aux_sym_5829, S, m', c', aux_sym_3336, aux_sym_10838, hZU, h_step_5967, aux_sym_9320, _, h_step_10034, hj0⟩ :=
    finset_option_lt_of_scheme_lem p Z H [] h_step_52795 h_step_52396 h_step_29535 (π.base x₁) hx₁
  have h_step_33434 : ∀ i ∈ S, c.aux_sym_271 i ∈ (hU.primeIdealOf ⟨π.base x₁, h_step_25586⟩).asIdeal := by
    intro i hi
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.aux_sym_271 '' (S : Set (Fin m))) :=
      c.ideal_eq_of_sheaf_finset_lem hU Z S hZU
    have h2 : c.aux_sym_271 i ∈ Z.ideal ⟨U, hU⟩ := by
      rw [h1]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    exact le_of_scheme_sheaf_lem_61 Z hU h_step_25586 hx₁ h2
  obtain ⟨a, hcoeff, j, h_step_47315, haj, -⟩ :=
    sum_lt_of_scheme_sheaf_lem p hU h_step_25586 c aux_sym_5829 S c' aux_sym_3336 aux_sym_10838 Z H [] hx₁ aux_sym_9320 hZU h_step_5967 h_step_10034
      hj0 h_step_29535
  obtain ⟨V, hV, hVU, hzV, aux_sym_3048, h_step_4310, hcj, h_step_32457⟩ :=
    sum_le_of_scheme_finset_lem p hU c h_step_25586 S a j h_step_47315 h_step_33434 haj
  have h_step_14523 : schemeSheafComapDef_13 Z V = aux_sym_3048.finsetDef_119 S := by
    refine eq_of_scheme_sheaf_lem_72 hV aux_sym_3048 Z S ?_
    have h1 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.aux_sym_271 '' (S : Set (Fin m))) :=
      c.ideal_eq_of_sheaf_finset_lem hU Z S hZU
    have h2 := ideal_eq_of_scheme_sheaf_lem_8 Z hU hV hVU (c.aux_sym_271 '' (S : Set (Fin m))) h1
    rw [h2, Set.image_image]
    rw [← ideal_sum_mem_of_finset_lem
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (c.aux_sym_271 i)) S
      (fun i => (P.presheaf.map (homOfLE hVU).op).hom (a i)) j h_step_47315 h_step_32457]
    congr 1
    refine Set.image_congr ?_
    intro i hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, hcj, map_sum]
      exact Finset.sum_congr rfl (fun t _ => (map_mul _ _ _).symm)
    · rw [Function.update_of_ne hij, h_step_4310 i hij]
  have aux_sym_8532 : schemeSheafComapDef_13 H V = aux_sym_3048.finsetDef_119 {j} := by
    refine eq_of_scheme_sheaf_lem_72 hV aux_sym_3048 H {j} ?_
    have h1 : H.ideal ⟨U, hU⟩ =
        Ideal.span (c'.aux_sym_271 '' ((({aux_sym_3336} : Finset (Fin m')) : Set (Fin m')))) :=
      c'.ideal_eq_of_sheaf_finset_lem hU H {aux_sym_3336} h_step_5967
    have h2 := ideal_eq_of_scheme_sheaf_lem_8 H hU hV hVU _ h1
    have aux_sym_3753 : (P.presheaf.map (homOfLE hVU).op).hom (c'.aux_sym_271 aux_sym_3336) = aux_sym_3048.aux_sym_271 j := by
      rw [hcoeff, hcj]
    rw [h2]
    simp only [Finset.coe_singleton, Set.image_singleton, aux_sym_3753]
  obtain ⟨W, hW, h_step_52143, h_step_49023⟩ := hH (π.base x₁)
  have h_step_32490 : schemeSheafComapDef_13 H W ≤ schemeSheafComapDef_13 (sheafDef_2 k p A μ) W := by
    rcases h_step_49023 with ⟨hdisj, -⟩ | ⟨h_step_46635, aux_sym_3954, aux_sym_2693, h_step_29359, h_step_49519⟩
    · exact absurd h_step_52143 (Set.disjoint_left.mp hdisj h_step_19002)
    · rw [h_step_29359]
      exact h_step_49519
  obtain ⟨V', _, h_step_3792, h_step_19424, h_step_19233, -⟩ :=
    le_of_scheme_lem_46 p (π.base x₁) (V ⊓ W) ⟨hzV, h_step_52143⟩
  have h_step_29783 : V' ≤ V := fun y hy => (h_step_19424 hy).1
  have h_step_18624 : V' ≤ W := fun y hy => (h_step_19424 hy).2
  have h_step_20399 : schemeSheafComapDef_13 Z V' = (aux_sym_3048.aux_decl_105 h_step_29783).finsetDef_119 S :=
    eq_of_sheaf_finset_lem_3 h_step_29783 aux_sym_3048 Z S h_step_14523
  have h_step_49120 : schemeSheafComapDef_13 H V' = (aux_sym_3048.aux_decl_105 h_step_29783).finsetDef_119 {j} :=
    eq_of_sheaf_finset_lem_3 h_step_29783 aux_sym_3048 H {j} aux_sym_8532
  have h_step_52215 : (aux_sym_3048.aux_decl_105 h_step_29783).aux_sym_271 j ∈ (sheafDef_2 k p A μ).ideal ⟨V', h_step_19233⟩ := by
    refine (iff_of_sheaf_lem_4 k p h_step_19233 (aux_sym_3048.aux_decl_105 h_step_29783) j
      (sheafDef_2 k p A μ)).1 ?_
    rw [← h_step_49120]
    exact le_of_scheme_sheaf_lem_34 h_step_18624 h_step_32490
  exact of_scheme_sheaf_lem_25 k p π Z E aux_sym_5944 hπ A A₁ μ hμ hA aux_sym_6778 H
    h_step_19233 (aux_sym_3048.aux_decl_105 h_step_29783) S j h_step_47315 h_step_20399 h_step_49120 h_step_52215 x₁ h_step_3792

theorem of_scheme_sheaf_lem_226 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [AlgebraicGeometry.Smooth (π ≫ p)] [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData)
    (E : List P.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z)
    (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) (hA : A ≤ Z ^ μ)
    (aux_sym_6778 : schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π Z H)]
    (hH : AuxNs4589 k p A μ H) (x₁ : P₁) (hx₁ : π.base x₁ ∉ Z.support) :
    sheafDef_26 k (π ≫ p) A₁ μ (schemeSheafDef_9 π Z H) x₁ := by
  classical
  obtain ⟨U, hU, hxU, h_step_49023⟩ := hH (π.base x₁)
  have hxc : π.base x₁ ∈ Z.support.compl := hx₁
  obtain ⟨V, _, hxV, h_step_29619, h_step_24819, -⟩ :=
    le_of_scheme_lem_46 p (π.base x₁) (U ⊓ Z.support.compl) ⟨hxU, hxc⟩
  have hVU : V ≤ U := fun y hy => (h_step_29619 hy).1
  have h_step_7647 : x₁ ∈ π ⁻¹ᵁ V := hxV
  have h_step_25978 : ∀ K : P.IdealSheafData,
      schemeSheafComapDef_13 (K.comap π) (π ⁻¹ᵁ V) = (schemeSheafComapDef_13 K V).comap (π ∣_ V) := by
    intro K
    rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  have h_step_26268 : Z.comap ((π ⁻¹ᵁ V).ι ≫ π) = ⊤ := by
    rw [Scheme.IdealSheafData.comap_comp]
    refine comap_eq_of_scheme_sheaf_lem_177 _ (Z.comap π) (fun y => ?_)
    show (y.1 : ↥P₁) ∉ (Z.comap π).support
    have hy : π.base y.1 ∈ V := y.2
    rw [Scheme.IdealSheafData.support_comap]
    exact (h_step_29619 hy).2
  have hST : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) (π ⁻¹ᵁ V) =
      schemeSheafComapDef_13 (H.comap π) (π ⁻¹ᵁ V) :=
    comap_eq_of_scheme_sheaf_lem_59 π Z H V h_step_26268
  rcases h_step_49023 with ⟨hdisj, h_step_49384⟩ | ⟨n, c, j₀, h_step_5967, aux_sym_2239⟩
  · obtain ⟨V₁, _, h_step_19226, h_step_25998, h_step_1088, -⟩ :=
      le_of_scheme_lem_46 (π ≫ p) x₁ (π ⁻¹ᵁ V) h_step_7647
    refine ⟨V₁, h_step_1088, h_step_19226, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro y hy hyV
      have h1 : π.base y ∈ aux_sym_2398 A μ :=
        mem_of_scheme_sheaf_lem_20 k p π Z E aux_sym_5944 hπ A A₁ μ hμ hA aux_sym_6778 y hy
      have h2 : π.base y ∈ V := h_step_25998 hyV
      exact (Set.disjoint_left.mp hdisj h1) (hVU h2)
    · have h3 : schemeSheafComapDef_13 (H.comap π) (π ⁻¹ᵁ V) = ⊤ :=
        comap_eq_of_scheme_sheaf_lem_114 π V H (eq_of_scheme_sheaf_lem_278 H hVU h_step_49384)
      have h4 : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) (π ⁻¹ᵁ V) = ⊤ := by rw [hST, h3]
      exact eq_of_scheme_sheaf_lem_278 _ h_step_25998 h4
  · have aux_sym_8532 : schemeSheafComapDef_13 H V = (c.aux_decl_105 hVU).finsetDef_119 {j₀} :=
      eq_of_sheaf_finset_lem_3 hVU c H {j₀} h_step_5967
    have h_step_14523 : Z.comap V.ι = ⊤ := by
      refine comap_eq_of_scheme_sheaf_lem_177 V.ι Z (fun y => ?_)
      show (y.1 : ↥P) ∉ Z.support
      exact (h_step_29619 y.2).2
    have h_step_35109 : IsIso (π ∣_ V) := by
      have hb := hπ.aux_decl_105 V
      rw [h_step_14523] at hb
      exact hb.of_scheme_sheaf_lem_145
    have h_step_19105 : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) (π ⁻¹ᵁ V) =
        (schemeDef_10 π (c.aux_decl_105 hVU)).finsetDef_119 {j₀} := by
      rw [hST, h_step_25978 H, aux_sym_8532, comap_eq_of_scheme_finset_lem_8]
    have h_step_35168 : (schemeDef_10 π (c.aux_decl_105 hVU)).finsetDef_119 {j₀} ≤
        schemeSheafComapDef_13 (sheafDef_2 k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      have h1 : schemeSheafComapDef_13 H V ≤ schemeSheafComapDef_13 (sheafDef_2 k p A μ) V := by
        refine le_of_scheme_sheaf_lem_34 hVU ?_
        rw [h_step_5967]
        exact aux_sym_2239
      have h2 : (schemeDef_10 π (c.aux_decl_105 hVU)).finsetDef_119 {j₀} ≤
          schemeSheafComapDef_13 ((sheafDef_2 k p A μ).comap π) (π ⁻¹ᵁ V) := by
        rw [comap_eq_of_scheme_finset_lem_8, h_step_25978 (sheafDef_2 k p A μ), ← aux_sym_8532]
        exact Scheme.IdealSheafData.comap_mono _ h1
      refine h2.trans ?_
      refine Scheme.IdealSheafData.comap_mono _ ?_
      refine le_trans (comap_le_of_scheme_sheaf_lem_8 k p π Z E aux_sym_5944 hπ A A₁ μ hμ hA aux_sym_6778) ?_
      exact le_of_scheme_sheaf_lem_97 _ _
    obtain ⟨V₁, _, h_step_19226, h_step_25998, h_step_1088, -⟩ :=
      le_of_scheme_lem_46 (π ≫ p) x₁ (π ⁻¹ᵁ V) h_step_7647
    have h_step_18044 : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) V₁ =
        ((schemeDef_10 π (c.aux_decl_105 hVU)).aux_decl_105 h_step_25998).finsetDef_119 {j₀} :=
      eq_of_sheaf_finset_lem_3 h_step_25998 (schemeDef_10 π (c.aux_decl_105 hVU))
        (schemeSheafDef_9 π Z H) {j₀} h_step_19105
    refine ⟨V₁, h_step_1088, h_step_19226,
      Or.inr ⟨n, (schemeDef_10 π (c.aux_decl_105 hVU)).aux_decl_105 h_step_25998, j₀, h_step_18044, ?_⟩⟩
    show ((schemeDef_10 π (c.aux_decl_105 hVU)).aux_decl_105 h_step_25998).finsetDef_119 {j₀} ≤
      schemeSheafComapDef_13 (sheafDef_2 k (π ≫ p) A₁ μ) V₁
    have h4 : schemeSheafComapDef_13 (schemeSheafDef_9 π Z H) (π ⁻¹ᵁ V) ≤
        schemeSheafComapDef_13 (sheafDef_2 k (π ≫ p) A₁ μ) (π ⁻¹ᵁ V) := by
      rw [h_step_19105]
      exact h_step_35168
    have h5 := le_of_scheme_sheaf_lem_34 h_step_25998 h4
    rw [← h_step_18044]
    exact h5

theorem of_scheme_sheaf_lem_131 (k : Type u) [Field k]
    [CharZero k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁]
    [LocallyOfFiniteType (π ≫ p)] (Z : P.IdealSheafData) (E : List P.IdealSheafData)
    (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) (A : P.IdealSheafData)
    (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hsupp : (Z.support : Set ↥P) ⊆ aux_sym_2398 A μ)
    (aux_sym_6778 : schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π Z H)]
    (hH : AuxNs4589 k p A μ H) :
    AuxNs4589 k (π ≫ p) A₁ μ (schemeSheafDef_9 π Z H) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 aux_sym_5944 hπ
  have hA : A ≤ Z ^ μ := le_of_scheme_sheaf_lem_56 p Z A E aux_sym_5944 μ hsupp
  intro x₁
  by_cases hx : π.base x₁ ∈ Z.support
  · exact of_scheme_sheaf_lem_182 k p π Z E aux_sym_5944 hπ A A₁ μ hμ hsupp hA
      aux_sym_6778 H hH x₁ hx
  · exact of_scheme_sheaf_lem_226 k p π Z E aux_sym_5944 hπ A A₁ μ hμ hA
      aux_sym_6778 H hH x₁ hx

theorem of_scheme_sheaf_lem_117 (k : Type u) [Field k] [CharZero k]
    {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (π : P₁ ⟶ P) [IsLocallyNoetherian P₁] [LocallyOfFiniteType (π ≫ p)]
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E)
    (hπ : AuxNs5124 π Z) (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (h_step_37313 : ∀ x : P, aux_sym_9990 A x ≤ (μ : ℕ∞))
    (hsupp : (Z.support : Set ↥P) ⊆ aux_sym_2398 A μ)
    (aux_sym_6778 : schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π) (H : P.IdealSheafData) :
    AuxNs4589 k p A μ H →
      AuxNs4589 k (π ≫ p) A₁ μ (schemeSheafDef_9 π Z H) := by
  intro hH
  exact of_scheme_sheaf_lem_131 k p π Z E aux_sym_5944 hπ A A₁ μ hμ
    hsupp aux_sym_6778 H hH

end Transport

end AuxNs6572
