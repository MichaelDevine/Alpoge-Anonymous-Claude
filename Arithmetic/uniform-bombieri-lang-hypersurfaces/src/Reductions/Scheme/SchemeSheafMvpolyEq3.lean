import Mathlib
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafIdealEq9
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafIdeal23
import Reductions.Scheme.SchemeSheafSubmoduleSurjective
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq8
import Reductions.MvPolynomial.MvpolySubmoduleIdealLe
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Derivation.DerivationSubmoduleIdeal3
import Reductions.Scheme.SchemeSheafKaehler
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

private theorem sheaf_eq_lem_9 {Y : Scheme.{u}} (U : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal U = ⊤ := by
  simp [Scheme.IdealSheafData.ideal_top]

private theorem eq_of_scheme_sheaf_lem_62 {Y : Scheme.{u}} (A : Y.IdealSheafData)
    (U : Y.affineOpens) : ∀ j : ℕ, (A ^ j).ideal U = A.ideal U ^ j :=
  fun j => congrFun (Scheme.IdealSheafData.ideal_pow A j) U

private theorem sheaf_eq_of_scheme_lem_2 {Y : Scheme.{u}} (U : Y.Opens) :
    schemeSheafComapDef_13 (⊤ : Y.IdealSheafData) U = ⊤ := by
  simp [comap_eq_of_scheme_sheaf_lem_196]

private theorem eq_of_scheme_sheaf_lem_330 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : schemeSheafComapDef_13 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have h2 : schemeSheafComapDef_13 D V = schemeSheafComapDef_13 (⊤ : Y.IdealSheafData) V := by
    rw [sheaf_eq_of_scheme_lem_2]
    exact h
  rw [eq_of_scheme_sheaf_lem_309 D ⊤ ⟨V, hV⟩ h2, sheaf_eq_lem_9]

theorem of_scheme_sheaf_lem_174
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_52795 : AuxNs3933 p Z (H :: E)) (h_step_29535 : H ≤ Z) (hπ : AuxNs5124 π Z)
    [QuasiCompact (schemeSheafComapDef_18 π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      schemeSheafComapDef_21 π Z ^ (m - l) * L l = (schemeSheafDef_58 k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (schemeSheafDef_58 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l) (L l)).ideal V := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
  show ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (schemeSheafDef_58 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l) (L l)).ideal V
  obtain ⟨U, hxU, mm, c, S, aH, a, hZU, h_step_49384, h_step_15445, -, -, -, -⟩ :=
    h_step_52795.finset_option_lt_of_scheme_lem_2 hx₁
  obtain ⟨U', h_step_19000, h_step_10222, h_step_46941, h_step_37134, -⟩ := le_of_scheme_lem_46 p (π.base x₁) U hxU
  obtain ⟨h_step_24890, h_step_55862, h_step_14330⟩ : ∃ h_step_24890 : AuxNs4495 p U' mm, schemeSheafComapDef_13 Z U' = h_step_24890.finsetDef_119 S ∧
      (schemeSheafComapDef_13 H U' = ⊤ ∨ ∃ t : Fin mm, schemeSheafComapDef_13 H U' = h_step_24890.finsetDef_119 {t}) := by
    refine ⟨c.aux_decl_105 h_step_46941, eq_of_sheaf_finset_lem_3 h_step_46941 c Z S hZU, ?_⟩
    cases h_step_52633 : aH with
    | none => exact Or.inl (AuxNs6572.eq_of_scheme_sheaf_lem_278 H h_step_46941 (h_step_49384 h_step_52633))
    | some t =>
        exact Or.inr ⟨t, eq_of_sheaf_finset_lem_3 h_step_46941 c H {t} (h_step_15445 t h_step_52633)⟩
  have h_step_18193 : x₁ ∈ π ⁻¹ᵁ U' := h_step_10222
  obtain ⟨s, hs, h_step_33613⟩ := mem_of_scheme_sheaf_lem_11 π h_step_24890 S hπ h_step_55862 x₁ h_step_18193
  obtain ⟨B, h_step_51200, h_step_27773⟩ : ∃ B : AuxNs2135 π h_step_24890 S s, IsAffineOpen B.domain ∧ x₁ ∈ B.domain := by
    obtain ⟨V, h_step_29619, h_step_24819, hxV⟩ :=
      (schemeSheafFinsetDef_5 π h_step_24890 S hπ h_step_55862 s hs).aux_le_lem_1489 x₁ h_step_33613
    refine ⟨(schemeSheafFinsetDef_5 π h_step_24890 S hπ h_step_55862 s hs).aux_sym_50 V h_step_29619, ?_, ?_⟩
    · rw [AuxNs2135.aux_eq_lem_14993]
      exact h_step_24819
    · rw [AuxNs2135.aux_eq_lem_14993]
      exact hxV
  have h_step_49023 : (schemeSheafDef_9 π Z H).ideal ⟨B.domain, h_step_51200⟩ = ⊤ ∨
      ∃ t : Fin mm, (schemeSheafDef_9 π Z H).ideal ⟨B.domain, h_step_51200⟩
          = Ideal.span {B.aux_sym_7565.aux_sym_271 t} ∧ t ≠ s ∧ t ∈ S := by
    rcases h_step_14330 with h_step_643 | ⟨t, h_step_42719⟩
    · exact Or.inl (eq_of_scheme_sheaf_lem_330 _ h_step_51200
        (B.eq_of_sheaf_lem_60 Z H h_step_643))
    · by_cases aux_sym_1270 : t = s
      · subst aux_sym_1270
        exact Or.inl (eq_of_scheme_sheaf_lem_330 _ h_step_51200
          (B.eq_of_sheaf_lem_29 Z H hs h_step_55862 h_step_42719))
      · have htS : t ∈ S :=
          mem_of_scheme_sheaf_lem_10 h_step_37134 h_step_24890 Z H S t h_step_29535 h_step_42719 h_step_55862
            (π.base x₁) h_step_10222 hx₁
        refine Or.inr ⟨t, ?_, aux_sym_1270, htS⟩
        rw [B.aux_sym_7565.ideal_eq_of_sheaf_finset_lem h_step_51200 _ {t}
          (B.eq_of_sheaf_lem_14 Z H hs h_step_55862 t htS aux_sym_1270 h_step_42719)]
        simp
  rcases h_step_49023 with hP | ⟨t, hP, aux_sym_1270, htS⟩
  · refine ⟨⟨B.domain, h_step_51200⟩, h_step_27773, ?_⟩
    refine le_trans ?_ (Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l) (L l)) 0
      (Nat.zero_le n)) _)
    rw [of_scheme_sheaf_lem_181, of_scheme_sheaf_lem_153, hP,
      ideal_eq_lem_58, Nat.sub_zero]
  · refine ⟨⟨B.domain, h_step_51200⟩, h_step_27773, ?_⟩
    let h_step_2701 : Algebra k Γ(X, U') := schemeDef_172 k p U'
    let h_step_40004 : Algebra k Γ(X₁, B.domain) := schemeDef_172 k (π ≫ p) B.domain
    let h_step_26220 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') := h_step_24890.algebra
    let h_step_48156 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.aux_sym_7565.algebra
    have h_step_19092 : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      h_step_24890.aux_lem_406
    have h_step_46798 : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.aux_sym_7565.aux_lem_406
    have h_step_34294 : Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      h_step_24890.mvpoly_lem_263 h_step_37134
    have h_step_5557 :
        Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.aux_sym_7565.mvpoly_lem_263 h_step_51200
    let h_step_28442 : DecidableEq (ULift.{u, 0} (Fin mm)) := Classical.decEq _
    have h_step_50712 : ∀ j : Fin mm,
        AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X, U') ⟨j⟩ = h_step_24890.aux_sym_271 j :=
      fun j => h_step_24890.aux_eq_lem_10288 j
    have h_step_55809 : ∀ j : Fin mm,
        AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨j⟩ = B.aux_sym_7565.aux_sym_271 j :=
      fun j => B.aux_sym_7565.aux_eq_lem_10288 j
    have h_step_50523 : B.domain ≤ π ⁻¹ᵁ U' := B.fld_2425
    let φ : Γ(X, U') →ₐ[k] Γ(X₁, B.domain) :=
      { ((π.appLE U' B.domain h_step_50523).hom) with
        commutes' := fun x => eq_of_scheme_lem_78 k p π U' B.domain h_step_50523 x }
    obtain ⟨T, h_step_51829⟩ : ∃ T : Finset (ULift.{u, 0} (Fin mm)),
        ∀ i : ULift.{u, 0} (Fin mm), i ∈ T ↔ i.down ∈ S := by
      refine ⟨S.map ⟨ULift.up, fun x y hxy => by simpa using hxy⟩, fun i => ?_⟩
      constructor
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 hi
        rw [← hji]
        exact hj
      · intro hi
        exact Finset.mem_map.2 ⟨i.down, hi, rfl⟩
    have h_step_53037 : (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (h_step_51829 ⟨s⟩).2 hs
    have h_step_36435 : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (h_step_51829 ⟨t⟩).2 htS
    have h_step_7629 : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ≠ ⟨s⟩ := fun hh => aux_sym_1270 (congrArg ULift.down hh)
    have aux_sym_7472 : ∀ i ∈ T, i ≠ (⟨s⟩ : ULift.{u, 0} (Fin mm)) →
        φ (AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i *
            AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rintro ⟨i⟩ h_step_53039 h_step_108
      rw [h_step_50712, h_step_55809, h_step_55809]
      exact B.aux_lem_7075 i ((h_step_51829 ⟨i⟩).1 h_step_53039) (fun hh => h_step_108 (congrArg ULift.up hh))
    have aux_sym_9897 : φ (AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X, U')
          (⟨s⟩ : ULift.{u, 0} (Fin mm))) =
        AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rw [h_step_50712, h_step_55809]
      exact B.aux_eq_lem_12226
    have hout : ∀ i ∉ T,
        φ (AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i := by
      rintro ⟨i⟩ h_step_53039
      rw [h_step_50712, h_step_55809]
      exact B.aux_eq_lem_10953 i (fun hh => h_step_53039 ((h_step_51829 ⟨i⟩).2 hh))
    have hnzd : AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
        (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
      rw [h_step_55809]
      exact aux_mem_lem_652 h_step_51200 B.aux_sym_7565 s
    have hE : (schemeSheafComapDef_21 π Z).ideal ⟨B.domain, h_step_51200⟩
        = Ideal.span {B.aux_sym_7565.aux_sym_271 s} := by
      rw [B.aux_sym_7565.ideal_eq_of_sheaf_finset_lem h_step_51200 _ {s} (B.eq_of_sheaf_lem_3 Z hs h_step_55862)]
      simp
    have hL' : ∀ i ≤ m,
        Ideal.span {AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨s⟩ : ULift.{u, 0} (Fin mm)) ^ (m - i)} * (L i).ideal ⟨B.domain, h_step_51200⟩ =
          Ideal.map φ (idealDef_43 k i (A.ideal ⟨U', h_step_37134⟩)) := by
      intro i hi
      have hmul : (schemeSheafComapDef_21 π Z ^ (m - i) * L i).ideal ⟨B.domain, h_step_51200⟩ =
          (schemeSheafComapDef_21 π Z ^ (m - i)).ideal ⟨B.domain, h_step_51200⟩ *
            (L i).ideal ⟨B.domain, h_step_51200⟩ := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [h_step_55809, ← Ideal.span_singleton_pow, ← hE, ← eq_of_scheme_sheaf_lem_62, ← hmul,
        hL i hi,
        Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 _ π ⟨U', h_step_37134⟩ ⟨B.domain, h_step_51200⟩ h_step_50523,
        of_scheme_sheaf_lem_181]
      rfl
    have key : idealDef_43 k n ((L 0).ideal ⟨B.domain, h_step_51200⟩) ≤
        ⨆ i, ⨆ _ : i ≤ n, idealDef_24 k
          (Ideal.span {AuxNs1605.aux_sym_271 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨t⟩ : ULift.{u, 0} (Fin mm))}) (n - i) ((L i).ideal ⟨B.domain, h_step_51200⟩) :=
      AuxNs1605.ideal_i_sup_le_lem
        k (ULift.{u, 0} (Fin mm)) Γ(X, U') Γ(X₁, B.domain) φ T ⟨s⟩ ⟨t⟩
        h_step_53037 aux_sym_7472 aux_sym_9897 hout hnzd h_step_36435 h_step_7629 (A.ideal ⟨U', h_step_37134⟩)
        (fun i => (L i).ideal ⟨B.domain, h_step_51200⟩) m hL' n hn
    rw [h_step_55809] at key
    rw [of_scheme_sheaf_lem_181]
    refine le_trans key ?_
    refine iSup_le fun i => ?_
    refine iSup_le fun hi => ?_
    have aux_sym_8919 : idealDef_24 k (Ideal.span {B.aux_sym_7565.aux_sym_271 t}) (n - i)
          ((L i).ideal ⟨B.domain, h_step_51200⟩) =
        (schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - i) (L i)).ideal
          ⟨B.domain, h_step_51200⟩ := by
      rw [of_scheme_sheaf_lem_153, hP]
    rw [aux_sym_8919]
    exact Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l) (L l)) i hi) _

theorem of_scheme_sheaf_lem_7
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_52795 : AuxNs3933 p Z (H :: E)) (h_step_29535 : H ≤ Z) (hπ : AuxNs5124 π Z)
    [QuasiCompact (schemeSheafComapDef_18 π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      schemeSheafComapDef_21 π Z ^ (m - l) * L l = (schemeSheafDef_58 k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
    schemeSheafDef_58 k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l) (L l) := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := aux_lem_11688 h_step_52795 hπ
  show schemeSheafDef_58 k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l) (L l)
  have main : ∀ y : ↥X₁, ∃ V : X₁.affineOpens, y ∈ V.1 ∧
      (schemeSheafDef_58 k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l) (L l)).ideal V := by
    intro y
    by_cases hy : π.base y ∈ Z.support
    · exact of_scheme_sheaf_lem_174
        k p π Z H E h_step_52795 h_step_29535 hπ A m L hL n hn y hy
    · have h_step_4077 : y ∈ π ⁻¹ᵁ (Z.support.compl) := hy
      have : IsIso (π ∣_ (Z.support.compl)) :=
        of_scheme_sheaf_lem_254 hπ (Z.support.compl) (fun x hx => hx)
      obtain ⟨V, hyV, hVW, heq⟩ :=
        comap_le_of_scheme_sheaf_lem_21 k p π (Z.support.compl) y h_step_4077 n A
      refine ⟨V, hyV, ?_⟩
      have h_step_41553 : (schemeSheafComapDef_21 π Z).ideal V = ⊤ :=
        eq_of_scheme_sheaf_lem_330 _ V.2
          (eq_of_scheme_sheaf_lem_377 π Z (V : X₁.Opens) hVW)
      have h_step_47016 : ∀ l, l ≤ m →
          (L l).ideal V = ((schemeSheafDef_58 k p l A).comap π).ideal V := by
        intro l hl
        have hx : (schemeSheafComapDef_21 π Z ^ (m - l) * L l).ideal V
            = ((schemeSheafDef_58 k p l A).comap π).ideal V := by rw [hL l hl]
        have hmul : (schemeSheafComapDef_21 π Z ^ (m - l) * L l).ideal V
            = (schemeSheafComapDef_21 π Z ^ (m - l)).ideal V * (L l).ideal V := by
          simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
        rw [hmul, eq_of_scheme_sheaf_lem_62, h_step_41553, Ideal.top_pow, Ideal.top_mul] at hx
        exact hx
      have h0 : (L 0).ideal V = (A.comap π).ideal V := by
        have h_step_44196 := h_step_47016 0 (Nat.zero_le m)
        rwa [eq_of_scheme_sheaf_lem_14] at h_step_44196
      have aux_sym_5024 : (schemeSheafDef_58 k (π ≫ p) n (L 0)).ideal V = (L n).ideal V := by
        rw [of_scheme_sheaf_lem_181, h0,
          ← of_scheme_sheaf_lem_181 k (π ≫ p) n (A.comap π) V, ← heq, ← h_step_47016 n hn]
      rw [aux_sym_5024]
      have hmono := Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
        schemeSheafDef_30 k (π ≫ p) (schemeSheafDef_9 π Z H) (n - l) (L l)) n
        (le_refl n)) V
      rwa [Nat.sub_self, eq_of_scheme_sheaf_lem_139] at hmono
  exact le_of_scheme_sheaf_lem_88 main

end AuxNs6572
