import Mathlib
import Reductions.MatrixLinear.SchemesCurvesNs936IdealAbsIdeal
import Reductions.SchemesCurves.SchemeSchemesCurvesMem

namespace SchemesCurvesNs936

open AlgebraicGeometry TopologicalSpace

universe u

variable {X : Scheme.{u}}

noncomputable def IsIdealPrimeAbsExistsPred4 (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ U : {U : X.affineOpens // x ∈ U.1.1},
    Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)

private theorem ideal_eq_of_scheme_lem_66 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (W W' : X.affineOpens) (h : W = W') (hW : x ∈ W.1) (hW' : x ∈ W'.1) :
    Ideal.map (X.presheaf.germ W.1 x hW).hom (I.ideal W)
      = Ideal.map (X.presheaf.germ W'.1 x hW').hom (I.ideal W') := by
  subst h
  rfl

open CategoryTheory in
private theorem ideal_eq_of_scheme_lem_60 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : X.affineOpens) (f : Γ(X, U.1)) (hxU : x ∈ U.1)
    (hxf : x ∈ (X.affineBasicOpen f).1) :
    Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U)
      = Ideal.map (X.presheaf.germ (X.affineBasicOpen f).1 x hxf).hom
          (I.ideal (X.affineBasicOpen f)) := by
  have hxf' : x ∈ X.basicOpen f := hxf
  have h_step_hyp_46676 : (X.presheaf.germ (X.basicOpen f) x hxf').hom.comp
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
      = (X.presheaf.germ U.1 x hxU).hom := by
    rw [← CommRingCat.hom_comp, X.presheaf.germ_res]
  have h1 : Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom
      (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U))
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
    rw [Ideal.map_map, h_step_hyp_46676]
  rw [← h1]
  exact congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom J) (I.map_ideal_basicOpen U f)

private theorem ideal_eq_of_scheme_lem_8 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (V U : X.affineOpens) (hxV : x ∈ V.1) (hxU : x ∈ U.1) :
    Ideal.map (X.presheaf.germ V.1 x hxV).hom (I.ideal V)
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
  obtain ⟨f, g, hfg, hxf⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter V.2 U.2 x ⟨hxV, hxU⟩
  have hxg : x ∈ X.basicOpen g := by rw [← hfg]; exact hxf
  have hW : X.affineBasicOpen f = X.affineBasicOpen g := Subtype.ext hfg
  rw [ideal_eq_of_scheme_lem_60 I x V f hxV hxf,
    ideal_eq_of_scheme_lem_60 I x U g hxU hxg]
  exact ideal_eq_of_scheme_lem_66 I x (X.affineBasicOpen f) (X.affineBasicOpen g) hW hxf hxg

theorem ideal_eq_lem_140 (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) :
    IsIdealPrimeAbsExistsPred4 I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  have h : IsIdealPrimeAbsExistsPred4 I x = ⨆ V : {V : X.affineOpens // x ∈ V.1.1},
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1) := rfl
  rw [h]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨V, hxV⟩
    exact le_of_eq (ideal_eq_of_scheme_lem_8 I x V U hxV hx)
  · exact le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) ⟨U, hx⟩

theorem schemes_curves_mem_of_ideal_lem_86 (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hx : x ∈ U.1)
    {s : Γ(X, U.1)} (hs : s ∈ I.ideal U) :
    (X.presheaf.germ U.1 x hx).hom s ∈ IsIdealPrimeAbsExistsPred4 I x := by
  have h : Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) ≤ IsIdealPrimeAbsExistsPred4 I x :=
    le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) ⟨U, hx⟩
  exact SetLike.le_def.mp h (Ideal.mem_map_of_mem _ hs)

theorem ideal_eq_lem_360 (x : X) : IsIdealPrimeAbsExistsPred4 (⊤ : X.IdealSheafData) x = ⊤ := by
  obtain ⟨U, hxU⟩ := X.schemes_curves_mem_of_scheme_lem_12 x
  have h1 : (1 : Γ(X, U.1)) ∈ (⊤ : X.IdealSheafData).ideal U := by simp
  have h3 : Ideal.map (X.presheaf.germ U.1 x hxU).hom ((⊤ : X.IdealSheafData).ideal U) ≤
      IsIdealPrimeAbsExistsPred4 (⊤ : X.IdealSheafData) x :=
    le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom ((⊤ : X.IdealSheafData).ideal V.1)) ⟨U, hxU⟩
  have h2 := Ideal.mem_map_of_mem (X.presheaf.germ U.1 x hxU).hom h1
  rw [map_one] at h2
  exact (Ideal.eq_top_iff_one _).mpr (SetLike.le_def.mp h3 h2)

theorem ideal_eq_of_scheme_lem_90 (x : X) : IsIdealPrimeAbsExistsPred4 (⊥ : X.IdealSheafData) x = ⊥ := by
  have h : ∀ U : X.affineOpens, (⊥ : X.IdealSheafData).ideal U = ⊥ := fun U => by simp
  simp only [IsIdealPrimeAbsExistsPred4, h, Ideal.map_bot, iSup_bot]

theorem schemes_curves_le_of_ideal_lem_36 {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    IsIdealPrimeAbsExistsPred4 I x ≤ IsIdealPrimeAbsExistsPred4 J x := by
  show (⨆ U : {U : X.affineOpens // x ∈ U.1.1},
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)) ≤
      ⨆ U : {U : X.affineOpens // x ∈ U.1.1},
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1)
  exact iSup_mono fun U => Ideal.map_mono (h U.1)

private theorem ideal_le_of_scheme_lem {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : {U : X.affineOpens // x ∈ U.1.1}) :
    Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1) ≤ IsIdealPrimeAbsExistsPred4 I x :=
  le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
    Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) U

private theorem schemes_curves_le_of_ideal_scheme_lem_122 {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    IsIdealPrimeAbsExistsPred4 (I ⊔ J) x ≤ IsIdealPrimeAbsExistsPred4 I x ⊔ IsIdealPrimeAbsExistsPred4 J x := by
  show (⨆ U : {U : X.affineOpens // x ∈ U.1.1},
      Ideal.map (X.presheaf.germ U.1.1 x U.2).hom ((I ⊔ J).ideal U.1)) ≤
      IsIdealPrimeAbsExistsPred4 I x ⊔ IsIdealPrimeAbsExistsPred4 J x
  refine iSup_le fun U => ?_
  have h1 : (I ⊔ J).ideal U.1 = I.ideal U.1 ⊔ J.ideal U.1 := rfl
  rw [h1, Ideal.map_sup]
  exact sup_le (le_sup_of_le_left (ideal_le_of_scheme_lem I x U))
    (le_sup_of_le_right (ideal_le_of_scheme_lem J x U))

theorem schemes_curves_eq_of_ideal_lem_468 (I J : X.IdealSheafData) (x : X) :
    IsIdealPrimeAbsExistsPred4 (I ⊔ J) x = IsIdealPrimeAbsExistsPred4 I x ⊔ IsIdealPrimeAbsExistsPred4 J x :=
  le_antisymm (schemes_curves_le_of_ideal_scheme_lem_122 I J x)
    (sup_le (schemes_curves_le_of_ideal_lem_36 le_sup_left x) (schemes_curves_le_of_ideal_lem_36 le_sup_right x))

theorem schemes_curves_eq_of_ideal_lem_438 (I J : X.IdealSheafData) (x : X) :
    IsIdealPrimeAbsExistsPred4 (I * J) x = IsIdealPrimeAbsExistsPred4 I x * IsIdealPrimeAbsExistsPred4 J x := by
  obtain ⟨U, hxU⟩ := X.schemes_curves_mem_of_scheme_lem_12 x
  have hmul : (I * J).ideal U = I.ideal U * J.ideal U :=
    congrFun (Scheme.IdealSheafData.ideal_mul ..) U
  rw [ideal_eq_lem_140 (I * J) x U hxU, ideal_eq_lem_140 I x U hxU,
    ideal_eq_lem_140 J x U hxU, hmul, Ideal.map_mul]

private theorem ideal_eq_of_scheme_lem_22 {X : Scheme.{u}} :
    (1 : X.IdealSheafData) = ⊤ := rfl

theorem schemes_curves_eq_of_ideal_lem_284 (I : X.IdealSheafData) (n : ℕ) (x : X) :
    IsIdealPrimeAbsExistsPred4 (I ^ n) x = IsIdealPrimeAbsExistsPred4 I x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ideal_eq_of_scheme_lem_22, ideal_eq_lem_360, Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, pow_succ, schemes_curves_eq_of_ideal_lem_438, ih]

private theorem ideal_iff_of_scheme_lem_4 {X : Scheme.{u}} (x : X) (U : X.Opens) (hxU : x ∈ U)
    (f : Γ(X, U)) :
    (X.presheaf.germ U x hxU).hom f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      x ∉ X.basicOpen f := by
  have h := AlgebraicGeometry.Scheme.mem_basicOpen X f x hxU
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hn hx
    exact hn (h.mp hx)
  · intro hn hu
    exact hn (h.mpr hu)

private theorem ideal_supp_iff_of_scheme_lem_10 {X : Scheme.{u}}
    (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hxU : x ∈ U.1) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal U,
      (X.presheaf.germ U.1 x hxU).hom f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hxU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    exact (ideal_iff_of_scheme_lem_4 x U.1 hxU f).mpr (h f hf)
  · intro h f hf
    exact (ideal_iff_of_scheme_lem_4 x U.1 hxU f).mp (h f hf)

theorem ideal_supp_iff_lem (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ IsIdealPrimeAbsExistsPred4 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨U, h_mem_hyp_3344⟩ := X.schemes_curves_mem_of_scheme_lem_12 x
  have hxU : x ∈ U.1 := h_mem_hyp_3344
  rw [ideal_eq_lem_140 I x U hxU, Ideal.map_le_iff_le_comap,
    ideal_supp_iff_of_scheme_lem_10 I x U hxU]
  constructor
  · intro h f hf
    exact h f hf
  · intro h f hf
    exact h hf

theorem supp_iff_of_ideal_lem_14 (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ IsIdealPrimeAbsExistsPred4 I x ≠ ⊤ := by
  rw [ideal_supp_iff_lem]
  refine ⟨fun h htop => ?_, fun h => IsLocalRing.le_maximalIdeal h⟩
  rw [htop, top_le_iff] at h
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top h

noncomputable def idealIdealDef_62 (I : X.IdealSheafData) (x : X) : ℕ∞ :=
  IsIdealAbsIdealIffPred4 (IsIdealPrimeAbsExistsPred4 I x)

theorem schemes_curves_eq_of_ideal_lem_52 (I : X.IdealSheafData) (x : X) :
    idealIdealDef_62 I x = IsIdealAbsIdealIffPred4 (IsIdealPrimeAbsExistsPred4 I x) := rfl

theorem ideal_iff_lem_20 (I : X.IdealSheafData) (x : X) (n : ℕ) :
    (n : ℕ∞) ≤ idealIdealDef_62 I x ↔
      IsIdealPrimeAbsExistsPred4 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n :=
  ideal_iff_lem_92 (IsIdealPrimeAbsExistsPred4 I x) n

theorem ideal_eq_zero_lem_46 (x : X) : idealIdealDef_62 (⊤ : X.IdealSheafData) x = 0 := by
  rw [schemes_curves_eq_of_ideal_lem_52, ideal_eq_lem_360, ideal_eq_zero_lem_22]

theorem ideal_le_lem_32 (x : X) : idealIdealDef_62 (⊥ : X.IdealSheafData) x = ⊤ := by
  rw [schemes_curves_eq_of_ideal_lem_52, ideal_eq_of_scheme_lem_90, ideal_iff_lem_74]

theorem schemes_curves_le_of_ideal_lem_88 {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    idealIdealDef_62 J x ≤ idealIdealDef_62 I x :=
  ideal_abs_le_lem (schemes_curves_le_of_ideal_lem_36 h x)

theorem schemes_curves_eq_of_ideal_lem_458 (I J : X.IdealSheafData) (x : X) :
    idealIdealDef_62 (I ⊔ J) x = min (idealIdealDef_62 I x) (idealIdealDef_62 J x) := by
  rw [schemes_curves_eq_of_ideal_lem_52, schemes_curves_eq_of_ideal_lem_468, matrix_linear_eq_of_ideal_lem_58]
  rfl

theorem schemes_curves_le_of_ideal_lem_152 (I J : X.IdealSheafData) (x : X) :
    idealIdealDef_62 I x + idealIdealDef_62 J x ≤ idealIdealDef_62 (I * J) x := by
  rw [schemes_curves_eq_of_ideal_lem_52 (I * J), schemes_curves_eq_of_ideal_lem_438]
  exact matrix_linear_le_of_ideal_lem_50 (IsIdealPrimeAbsExistsPred4 I x) (IsIdealPrimeAbsExistsPred4 J x)

theorem schemes_curves_le_of_ideal_lem_80 (I : X.IdealSheafData) (c : ℕ) (x : X) :
    (c : ℕ∞) * idealIdealDef_62 I x ≤ idealIdealDef_62 (I ^ c) x := by
  rw [schemes_curves_eq_of_ideal_lem_52 (I ^ c), schemes_curves_eq_of_ideal_lem_284]
  exact matrix_linear_le_of_ideal_lem_68 (IsIdealPrimeAbsExistsPred4 I x) c

theorem supp_iff_of_ideal_lem_12 (I : X.IdealSheafData) (x : X) :
    1 ≤ idealIdealDef_62 I x ↔ x ∈ I.support := by
  rw [schemes_curves_eq_of_ideal_lem_52, ideal_iff_lem_72, ideal_supp_iff_lem]

theorem supp_iff_of_ideal_lem_4 (I : X.IdealSheafData) (x : X) :
    idealIdealDef_62 I x = 0 ↔ x ∉ I.support := by
  rw [schemes_curves_eq_of_ideal_lem_52, ideal_iff_lem_52,
    ideal_supp_iff_lem]

theorem schemes_curves_ne_of_ideal_lem_4 [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (x : X) (h : IsIdealPrimeAbsExistsPred4 I x ≠ ⊥) : idealIdealDef_62 I x ≠ ⊤ := by
  obtain ⟨U, hxU⟩ := X.schemes_curves_mem_of_scheme_lem_12 x
  have h_eq_hyp_1782 : x ∈ U.1 := hxU
  have h_step_hyp_18930 : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let h_step_hyp_59194 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x h_eq_hyp_1782).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, h_eq_hyp_1782⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, h_eq_hyp_1782⟩
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (U.2.primeIdealOf ⟨x, h_eq_hyp_1782⟩).asIdeal.primeCompl _ h_step_hyp_18930
  rw [schemes_curves_eq_of_ideal_lem_52]
  exact matrix_linear_ne_of_ideal_lem h

theorem schemes_curves_iff_of_ideal_lem_16 [IsLocallyNoetherian X] (I : X.IdealSheafData) (x : X) :
    idealIdealDef_62 I x = ⊤ ↔ IsIdealPrimeAbsExistsPred4 I x = ⊥ := by
  constructor
  · intro h
    by_contra coeff_ne_zero_of_val_lem
    exact schemes_curves_ne_of_ideal_lem_4 I x coeff_ne_zero_of_val_lem h
  · intro h
    rw [schemes_curves_eq_of_ideal_lem_52, h, ideal_iff_lem_74]

theorem schemes_curves_eq_of_ideal_lem_354 {I J : X.IdealSheafData} {x : X}
    (h : IsIdealPrimeAbsExistsPred4 I x = IsIdealPrimeAbsExistsPred4 J x) : idealIdealDef_62 I x = idealIdealDef_62 J x := by
  rw [schemes_curves_eq_of_ideal_lem_52, schemes_curves_eq_of_ideal_lem_52, h]

theorem ideal_iff_lem_56 (I : X.IdealSheafData) (x : X) :
    idealIdealDef_62 I x = 1 ↔
      IsIdealPrimeAbsExistsPred4 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
        ¬ IsIdealPrimeAbsExistsPred4 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  constructor
  · intro h
    constructor
    · have ha : ((1 : ℕ) : ℕ∞) ≤ idealIdealDef_62 I x := by rw [h]; simp
      simpa using (ideal_iff_lem_20 I x 1).mp ha
    · intro hle
      have h2 := (ideal_iff_lem_20 I x 2).mpr hle
      rw [h] at h2
      have h3 : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
      omega
  · rintro ⟨ha, hb⟩
    have ha' : ((1 : ℕ) : ℕ∞) ≤ idealIdealDef_62 I x := (ideal_iff_lem_20 I x 1).mpr (by simpa using ha)
    have hb' : ¬ ((2 : ℕ) : ℕ∞) ≤ idealIdealDef_62 I x := fun hc => hb ((ideal_iff_lem_20 I x 2).mp hc)
    rcases eq_or_ne (idealIdealDef_62 I x) ⊤ with htop | hfin
    · exact absurd (htop ▸ le_top) hb'
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hn] at ha' hb' ⊢
      have hn1 : 1 ≤ n := by exact_mod_cast ha'
      have hn2 : ¬ (2 ≤ n) := fun hc => hb' (by exact_mod_cast hc)
      have hn3 : n = 1 := by omega
      rw [hn3, Nat.cast_one]

private theorem ideal_le_lem_110 {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : IsLocalRing.maximalIdeal R ≠ ⊥) :
    ¬ IsLocalRing.maximalIdeal R ≤ IsLocalRing.maximalIdeal R ^ 2 := by
  intro hle
  refine h (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal R) (IsNoetherian.noetherian _) ?_ ?_)
  · rw [Ideal.smul_eq_mul, ← pow_two]
    exact hle
  · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge

theorem schemes_curves_eq_of_ideal_lem_308 [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (x : X)
    (h : IsIdealPrimeAbsExistsPred4 I x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (coeff_ne_zero_of_val_lem : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≠ ⊥) :
    idealIdealDef_62 I x = 1 := by
  obtain ⟨U, hxU⟩ := X.schemes_curves_mem_of_scheme_lem_12 x
  have h_eq_hyp_1782 : x ∈ U.1 := hxU
  have h_step_hyp_18930 : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let h_step_hyp_59194 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x h_eq_hyp_1782).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, h_eq_hyp_1782⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, h_eq_hyp_1782⟩
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (U.2.primeIdealOf ⟨x, h_eq_hyp_1782⟩).asIdeal.primeCompl _ h_step_hyp_18930
  rw [ideal_iff_lem_56]
  refine ⟨h.le, ?_⟩
  rw [h]
  exact ideal_le_lem_110 coeff_ne_zero_of_val_lem

private theorem schemes_curves_mem_of_ideal_closed_lem {R : Type*} [CommRing R]
    (W : Set (PrimeSpectrum R)) (hW : IsClosed W) (q : PrimeSpectrum R)
    (h : PrimeSpectrum.vanishingIdeal W ≤ q.asIdeal) : q ∈ W := by
  have h0 : q ∈ PrimeSpectrum.zeroLocus
      ((PrimeSpectrum.vanishingIdeal W : Ideal R) : Set R) :=
    (PrimeSpectrum.mem_zeroLocus _ _).mpr (fun y hy => h hy)
  rwa [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hW.closure_eq] at h0

private theorem ideal_eq_of_prime_lem_2 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing S] (p : Ideal R) [p.IsPrime] [IsLocalization p.primeCompl S]
    (J : Ideal R) (matrix_eq_zero_lem_168 : J.IsRadical) (h_step_hyp_17242 : J ≤ p)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ q : Ideal R, q.IsPrime → J ≤ q → q ≤ p → q = p) :
    Ideal.map (algebraMap R S) J = IsLocalRing.maximalIdeal S := by
  have mvpoly_poly_coeff_eq_lem_106 : Ideal.map (algebraMap R S) p = IsLocalRing.maximalIdeal S :=
    IsLocalization.AtPrime.map_eq_maximalIdeal ..
  have h_ideal_hyp_44 : Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) ≤ p := by
    intro r hr
    by_contra hrp
    rw [Ideal.mem_comap] at hr
    have h_step_hyp_37496 : r ∈ p.primeCompl := hrp
    have hunit : IsUnit (algebraMap R S r) := IsLocalization.map_units S ⟨r, h_step_hyp_37496⟩
    have h_eq_hyp_2426 := (IsLocalRing.mem_maximalIdeal _).mp hr
    rw [mem_nonunits_iff] at h_eq_hyp_2426
    exact h_eq_hyp_2426 hunit
  refine le_antisymm (le_trans (Ideal.map_mono h_step_hyp_17242) (le_of_eq mvpoly_poly_coeff_eq_lem_106)) ?_
  have hle : IsLocalRing.maximalIdeal S ≤ (Ideal.map (algebraMap R S) J).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨h_abs_le_hyp_186, hPprime⟩
    have : P.IsPrime := hPprime
    have h_step_hyp_2918 : P ≤ IsLocalRing.maximalIdeal S := IsLocalRing.le_maximalIdeal hPprime.ne_top
    have h1 : Ideal.comap (algebraMap R S) P = p := by
      refine artin_galois_exists_of_submodule_matrix_lem _ (Ideal.comap_isPrime (algebraMap R S) P) ?_ ?_
      · rw [← Ideal.map_le_iff_le_comap]
        exact h_abs_le_hyp_186
      · exact le_trans (Ideal.comap_mono h_step_hyp_2918) h_ideal_hyp_44
    have heq : IsLocalRing.maximalIdeal S = P := by
      rw [← mvpoly_poly_coeff_eq_lem_106, ← h1]
      exact IsLocalization.map_under p.primeCompl S P
    exact heq.le
  refine hle.trans ?_
  rw [← IsLocalization.map_radical p.primeCompl S J]
  exact Ideal.map_mono matrix_eq_zero_lem_168

theorem ideal_scheme_eq_of_irred_lem_2 (Z : TopologicalSpace.Closeds X) (ξ : X)
    (T : Set X) (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T) :
    IsIdealPrimeAbsExistsPred4 (Scheme.IdealSheafData.vanishingIdeal Z) ξ
      = IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) := by
  obtain ⟨U, h_mem_hyp_3344⟩ := X.schemes_curves_mem_of_scheme_lem_12 ξ
  have hxU : ξ ∈ U.1 := h_mem_hyp_3344
  have hU : IsAffineOpen U.1 := U.2
  have h_step_hyp_25990 : IsClosed (Z : Set X) := Z.2
  have hcont : Continuous (⇑(hU.fromSpec)) := (hU.fromSpec).continuous
  have h_mem_hyp_2226 : ξ ∈ T := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have h_mem_hyp_1574 : ξ ∈ (Z : Set X) := hT.1.2 h_mem_hyp_2226
  have h_closed_hyp_56 : IsClosed ((⇑hU.fromSpec ⁻¹' (Z : Set X)) : Set (PrimeSpectrum Γ(X, U.1))) :=
    h_step_hyp_25990.preimage hcont
  have h_log_height_sum_hyp_2 : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
      = PrimeSpectrum.vanishingIdeal (⇑hU.fromSpec ⁻¹' (Z : Set X)) := rfl
  have hfp : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) = ξ :=
    hU.fromSpec_primeIdealOf ⟨ξ, hxU⟩
  have h_iff_hyp_44 : hU.primeIdealOf ⟨ξ, hxU⟩ ∈ (⇑(hU.fromSpec) ⁻¹' (Z : Set X)) := by
    show (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) ∈ (Z : Set X)
    rw [hfp]
    exact h_mem_hyp_1574
  rw [ideal_eq_lem_140 _ ξ U hxU, h_log_height_sum_hyp_2]
  let h_step_hyp_59194 : Algebra Γ(X, U.1) (X.presheaf.stalk ξ) :=
    (X.presheaf.germ U.1 ξ hxU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk ξ) := hU.isLocalization_stalk ⟨ξ, hxU⟩
  have halg : (X.presheaf.germ U.1 ξ hxU).hom
      = algebraMap Γ(X, U.1) (X.presheaf.stalk ξ) := rfl
  rw [halg]
  refine ideal_eq_of_prime_lem_2 (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal _
    (PrimeSpectrum.isRadical_vanishingIdeal _) ?_ ?_
  · intro f hf
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hf _ h_iff_hyp_44
  · intro q hq h_le_hyp_14648 hqp
    have hQW : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈
        ((⇑hU.fromSpec ⁻¹' (Z : Set X)) : Set (PrimeSpectrum Γ(X, U.1))) :=
      schemes_curves_mem_of_ideal_closed_lem _ h_closed_hyp_56 ⟨q, hq⟩ h_le_hyp_14648
    have hQP : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ⤳ hU.primeIdealOf ⟨ξ, hxU⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact fun y hy => hqp hy
    have h_prime_eq_hyp_4 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ⤳ ξ := by
      have h_eq_hyp_8970 := hQP.map hcont
      rwa [hfp] at h_eq_hyp_8970
    have h_eq_hyp_194 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ (Z : Set X) := hQW
    have hirr : IsIrreducible
        (closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))}) :=
      isIrreducible_singleton.closure
    have h_step_hyp_41332 : closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} ⊆ (Z : Set X) :=
      h_step_hyp_25990.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_eq_hyp_194)
    have h_ideal_mem_hyp_60 : T ⊆ closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} := by
      rw [← hξ]
      exact closure_minimal
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_prime_eq_hyp_4)) isClosed_closure
    have hmax := hT.2 ⟨hirr, h_step_hyp_41332⟩ h_ideal_mem_hyp_60
    have h_eq_hyp_6356 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ T :=
      hmax (subset_closure (Set.mem_singleton _))
    have h_step_hyp_63212 : ξ ⤳ (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) :=
      specializes_iff_mem_closure.mpr (by rw [hξ]; exact h_eq_hyp_6356)
    have hind : Topology.IsInducing (⇑(hU.fromSpec)) :=
      (hU.fromSpec).isOpenEmbedding.toIsEmbedding.toIsInducing
    have h3 : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) ⤳
        (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) := by
      rw [hfp]
      exact h_step_hyp_63212
    have hPQ : hU.primeIdealOf ⟨ξ, hxU⟩ ⤳ (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) :=
      hind.specializes_iff.mp h3
    have hpq : (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal ≤ q := by
      have h2 := specializes_iff_mem_closure.mp hPQ
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at h2
      exact fun y hy => h2 hy
    exact le_antisymm hqp hpq

theorem ideal_scheme_eq_of_irred_lem [IsLocallyNoetherian X] (Z : TopologicalSpace.Closeds X)
    (ξ : X) (T : Set X) (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T)
    (coeff_ne_zero_of_val_lem : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ≠ ⊥) :
    idealIdealDef_62 (Scheme.IdealSheafData.vanishingIdeal Z) ξ = 1 :=
  schemes_curves_eq_of_ideal_lem_308 _ ξ
    (ideal_scheme_eq_of_irred_lem_2 Z ξ T hT hξ) coeff_ne_zero_of_val_lem

private theorem ideal_ne_lem_6 {R : Type*} [CommRing R] [IsLocalRing R]
    (h : ¬ IsField R) : IsLocalRing.maximalIdeal R ≠ ⊥ :=
  fun hb => h (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hb)

theorem ideal_scheme_eq_of_irred_lem_4 [IsLocallyNoetherian X]
    (Z : TopologicalSpace.Closeds X) (ξ : X) (T : Set X)
    (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T)
    (h_step_hyp_18522 : ¬ IsField (X.presheaf.stalk ξ)) :
    idealIdealDef_62 (Scheme.IdealSheafData.vanishingIdeal Z) ξ = 1 :=
  ideal_scheme_eq_of_irred_lem Z ξ T hT hξ (ideal_ne_lem_6 h_step_hyp_18522)

private theorem ideal_eq_lem_296 {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) :
    Ideal.map f (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal S := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hx
    have h2 := hu.map g
    rwa [hgf] at h2
  · intro z hz
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz
    have h_ne_zero_hyp_186 : g z ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      apply hz
      have h2 := hu.map f
      rwa [hfg] at h2
    have h3 : f (g z) ∈ Ideal.map f (IsLocalRing.maximalIdeal R) := Ideal.mem_map_of_mem _ h_ne_zero_hyp_186
    rwa [hfg] at h3

private theorem ideal_eq_lem_452 {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) (J : Ideal R) :
    IsIdealAbsIdealIffPred4 (Ideal.map f J) = IsIdealAbsIdealIffPred4 J := by
  have hf := ideal_eq_lem_296 f g hgf hfg
  have hg := ideal_eq_lem_296 g f hfg hgf
  have h1 : IsIdealAbsIdealIffPred4 J ≤ IsIdealAbsIdealIffPred4 (Ideal.map f J) :=
    matrix_linear_le_of_ideal_lem_56 f hf.le J
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have h2 : Ideal.map g (Ideal.map f J) = J := by
    rw [Ideal.map_map, hcomp, Ideal.map_id]
  have h3 : IsIdealAbsIdealIffPred4 (Ideal.map f J) ≤ IsIdealAbsIdealIffPred4 (Ideal.map g (Ideal.map f J)) :=
    matrix_linear_le_of_ideal_lem_56 g hg.le (Ideal.map f J)
  rw [h2] at h3
  exact le_antisymm h3 h1

open CategoryTheory in
private theorem schemes_curves_eq_lem_3264 {A B C : CommRingCat} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (x : A) : g.hom (f.hom x) = k.hom x := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

open CategoryTheory in
theorem schemes_curves_eq_of_ideal_scheme_lem_672 {Y : Scheme.{u}} (h : Y ⟶ X) [IsOpenImmersion h]
    (I : X.IdealSheafData) (y : Y) :
    idealIdealDef_62 (I.comap h) y = idealIdealDef_62 I (h.base y) := by
  obtain ⟨U, h_step_hyp_33412⟩ := Y.schemes_curves_mem_of_scheme_lem_12 y
  have hyU : y ∈ U.1 := h_step_hyp_33412
  have h_step_hyp_28078 : IsAffineOpen (h ''ᵁ U.1) := U.2.image_of_isOpenImmersion h
  have hxV : h.base y ∈ (h ''ᵁ U.1) := ⟨y, hyU, rfl⟩
  let h_step_hyp_38310 : Γ(X, h ''ᵁ U.1) ≃+* Γ(Y, U.1) := (h.appIso U.1).commRingCatIsoToRingEquiv
  have coreArithmeticDef_2274 : (I.comap h).ideal U
      = Ideal.map ((h.appIso U.1).hom).hom (I.ideal ⟨h ''ᵁ U.1, h_step_hyp_28078⟩) := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I h U]
    exact Ideal.comap_symm h_step_hyp_38310 ..
  have key : (h.appIso U.1).inv ≫
        (h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV)
      = Y.presheaf.germ U.1 y hyU := by
    rw [← Category.assoc, Scheme.Hom.appIso_inv_app]
    exact Y.presheaf.germ_res _ y hxV
  have h_mem_hyp_4010 : (h.appIso U.1).hom ≫ Y.presheaf.germ U.1 y hyU
      = X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV ≫ h.stalkMap y := by
    calc (h.appIso U.1).hom ≫ Y.presheaf.germ U.1 y hyU
        = (h.appIso U.1).hom ≫ ((h.appIso U.1).inv ≫
            (h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV)) := by rw [key]
      _ = h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      _ = X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV ≫ h.stalkMap y :=
          (Scheme.Hom.germ_stalkMap h (h ''ᵁ U.1) y hxV).symm
  have hcomp : (Y.presheaf.germ U.1 y hyU).hom.comp ((h.appIso U.1).hom).hom
      = ((h.stalkMap y).hom).comp (X.presheaf.germ (h ''ᵁ U.1) (h.base y) hxV).hom := by
    have h4 := congrArg CommRingCat.Hom.hom h_mem_hyp_4010
    rwa [CommRingCat.hom_comp, CommRingCat.hom_comp] at h4
  have h_step_hyp_11998 : ∀ x, ((inv (h.stalkMap y)).hom) ((h.stalkMap y).hom x) = x := fun x => by
    rw [schemes_curves_eq_lem_3264 _ _ _ (IsIso.hom_inv_id (h.stalkMap y)) x, CommRingCat.hom_id]
    rfl
  have h_step_hyp_16602 : ∀ x, ((h.stalkMap y).hom) ((inv (h.stalkMap y)).hom x) = x := fun x => by
    rw [schemes_curves_eq_lem_3264 _ _ _ (IsIso.inv_hom_id (h.stalkMap y)) x, CommRingCat.hom_id]
    rfl
  rw [schemes_curves_eq_of_ideal_lem_52, schemes_curves_eq_of_ideal_lem_52,
    ideal_eq_lem_140 (I.comap h) y U hyU,
    ideal_eq_lem_140 I (h.base y) ⟨h ''ᵁ U.1, h_step_hyp_28078⟩ hxV, coreArithmeticDef_2274, Ideal.map_map, hcomp,
    ← Ideal.map_map]
  exact ideal_eq_lem_452 (h.stalkMap y).hom (inv (h.stalkMap y)).hom h_step_hyp_11998 h_step_hyp_16602 _

open CategoryTheory in
theorem schemes_curves_eq_of_ideal_scheme_lem_1114 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (J : B.IdealSheafData)
    (x : ↥A) : idealIdealDef_62 (J.comap f) x = idealIdealDef_62 J (f.base x) :=
  schemes_curves_eq_of_ideal_scheme_lem_672 f J x

noncomputable def IsIdealAbsIdealIffPred2 (I : X.IdealSheafData) (m : ℕ) : Set X :=
  {x : X | (m : ℕ∞) ≤ idealIdealDef_62 I x}

theorem schemes_curves_iff_of_ideal_lem_38 (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∈ IsIdealAbsIdealIffPred2 I m ↔ (m : ℕ∞) ≤ idealIdealDef_62 I x := Iff.rfl

theorem ideal_iff_lem_34 (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    x ∈ IsIdealAbsIdealIffPred2 I m ↔
      IsIdealPrimeAbsExistsPred4 I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ m := by
  rw [schemes_curves_iff_of_ideal_lem_38, ideal_iff_lem_20]

theorem ideal_supp_iff_lem_2 (I : X.IdealSheafData) : IsIdealAbsIdealIffPred2 I 0 = Set.univ := by
  ext x
  simp [schemes_curves_iff_of_ideal_lem_38]

theorem supp_iff_of_ideal_lem_2 (I : X.IdealSheafData) (x : X) :
    x ∈ IsIdealAbsIdealIffPred2 I 1 ↔ x ∈ I.support := by
  rw [schemes_curves_iff_of_ideal_lem_38, Nat.cast_one, supp_iff_of_ideal_lem_12]

theorem ideal_supp_abs_le_lem (I : X.IdealSheafData) : IsIdealAbsIdealIffPred2 I 1 = {x : X | x ∈ I.support} := by
  ext x
  exact supp_iff_of_ideal_lem_2 I x

theorem ideal_eq_lem_438 (m : ℕ) (hm : 1 ≤ m) :
    IsIdealAbsIdealIffPred2 (⊤ : X.IdealSheafData) m = ∅ := by
  ext x
  simp only [schemes_curves_iff_of_ideal_lem_38, Set.mem_empty_iff_false, iff_false, not_le, ideal_eq_zero_lem_46]
  have h : 0 < m := hm
  exact_mod_cast h

theorem schemes_curves_subset_of_ideal_lem (I : X.IdealSheafData) {m m' : ℕ} (h : m ≤ m') :
    IsIdealAbsIdealIffPred2 I m' ⊆ IsIdealAbsIdealIffPred2 I m := by
  intro x hx
  rw [schemes_curves_iff_of_ideal_lem_38] at hx ⊢
  refine le_trans ?_ hx
  exact_mod_cast h

theorem schemes_curves_subset_of_ideal_lem_2 {I J : X.IdealSheafData} (h : I ≤ J) (m : ℕ) :
    IsIdealAbsIdealIffPred2 J m ⊆ IsIdealAbsIdealIffPred2 I m := by
  intro x hx
  rw [schemes_curves_iff_of_ideal_lem_38] at hx ⊢
  exact le_trans hx (schemes_curves_le_of_ideal_lem_88 h x)

theorem schemes_curves_subset_of_ideal_lem_8 (I J : X.IdealSheafData) (m m' : ℕ) :
    IsIdealAbsIdealIffPred2 I m ∩ IsIdealAbsIdealIffPred2 J m' ⊆ IsIdealAbsIdealIffPred2 (I * J) (m + m') := by
  rintro x ⟨hx, hx'⟩
  rw [schemes_curves_iff_of_ideal_lem_38] at hx hx' ⊢
  calc ((m + m' : ℕ) : ℕ∞) = (m : ℕ∞) + (m' : ℕ∞) := by push_cast; ring
    _ ≤ idealIdealDef_62 I x + idealIdealDef_62 J x := add_le_add hx hx'
    _ ≤ idealIdealDef_62 (I * J) x := schemes_curves_le_of_ideal_lem_152 I                   J x

theorem schemes_curves_subset_of_ideal_lem_6 (I : X.IdealSheafData) (c m : ℕ) :
    IsIdealAbsIdealIffPred2 I m ⊆ IsIdealAbsIdealIffPred2 (I ^ c) (c * m) := by
  intro x hx
  rw [schemes_curves_iff_of_ideal_lem_38] at hx ⊢
  calc ((c * m : ℕ) : ℕ∞) = (c : ℕ∞) * (m : ℕ∞) := by push_cast; ring
    _ ≤ (c : ℕ∞) * idealIdealDef_62 I x := by gcongr
    _ ≤ idealIdealDef_62 (I ^ c) x := schemes_curves_le_of_ideal_lem_80                   I c x

end SchemesCurvesNs936
