import Mathlib
import Reductions.Submodule.SubmoduleIdealLocalRing
import Reductions.Scheme.SchemeISupMem

namespace AuxNs6572

open AlgebraicGeometry TopologicalSpace

universe u

variable {X : Scheme.{u}}

noncomputable def sheafIdealDef (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ U : {U : X.affineOpens // x ∈ U.1.1},
    Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)

private theorem ideal_eq_of_scheme_sheaf_lem_10 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (W W' : X.affineOpens) (h : W = W') (hW : x ∈ W.1) (hW' : x ∈ W'.1) :
    Ideal.map (X.presheaf.germ W.1 x hW).hom (I.ideal W)
      = Ideal.map (X.presheaf.germ W'.1 x hW').hom (I.ideal W') := by
  subst h
  rfl

open CategoryTheory in
private theorem ideal_eq_of_scheme_sheaf_lem_9 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : X.affineOpens) (f : Γ(X, U.1)) (hxU : x ∈ U.1)
    (hxf : x ∈ (X.affineBasicOpen f).1) :
    Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U)
      = Ideal.map (X.presheaf.germ (X.affineBasicOpen f).1 x hxf).hom
          (I.ideal (X.affineBasicOpen f)) := by
  have hxf' : x ∈ X.basicOpen f := hxf
  have h_step_41252 : (X.presheaf.germ (X.basicOpen f) x hxf').hom.comp
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
      = (X.presheaf.germ U.1 x hxU).hom := by
    rw [← CommRingCat.hom_comp, X.presheaf.germ_res]
  have h1 : Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom
      (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U))
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
    rw [Ideal.map_map, h_step_41252]
  rw [← h1]
  exact congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    Ideal.map (X.presheaf.germ (X.basicOpen f) x hxf').hom J) (I.map_ideal_basicOpen U f)

private theorem of_scheme_sheaf_lem_26 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (V U : X.affineOpens) (hxV : x ∈ V.1) (hxU : x ∈ U.1) :
    Ideal.map (X.presheaf.germ V.1 x hxV).hom (I.ideal V)
      = Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) := by
  obtain ⟨f, g, hfg, hxf⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter V.2 U.2 x ⟨hxV, hxU⟩
  have hxg : x ∈ X.basicOpen g := by rw [← hfg]; exact hxf
  have hW : X.affineBasicOpen f = X.affineBasicOpen g := Subtype.ext hfg
  rw [ideal_eq_of_scheme_sheaf_lem_9 I x V f hxV hxf,
    ideal_eq_of_scheme_sheaf_lem_9 I x U g hxU hxg]
  exact ideal_eq_of_scheme_sheaf_lem_10 I x (X.affineBasicOpen f) (X.affineBasicOpen g) hW hxf hxg

theorem ideal_eq_of_sheaf_lem_2 (I : X.IdealSheafData) (x : X) (U : X.affineOpens)
    (hx : x ∈ U.1) :
    sheafIdealDef I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  have h : sheafIdealDef I x = ⨆ V : {V : X.affineOpens // x ∈ V.1.1},
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1) := rfl
  rw [h]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨V, hxV⟩
    exact le_of_eq (of_scheme_sheaf_lem_26 I x V U hxV hx)
  · exact le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) ⟨U, hx⟩

theorem mem_of_sheaf_lem_7 (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hx : x ∈ U.1)
    {s : Γ(X, U.1)} (hs : s ∈ I.ideal U) :
    (X.presheaf.germ U.1 x hx).hom s ∈ sheafIdealDef I x := by
  have h : Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) ≤ sheafIdealDef I x :=
    le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) ⟨U, hx⟩
  exact SetLike.le_def.mp h (Ideal.mem_map_of_mem _ hs)

theorem sheaf_eq_lem_6 (x : X) : sheafIdealDef (⊤ : X.IdealSheafData) x = ⊤ := by
  obtain ⟨U, hxU⟩ := X.mem_of_scheme_lem_11 x
  have h1 : (1 : Γ(X, U.1)) ∈ (⊤ : X.IdealSheafData).ideal U := by simp
  have h3 : Ideal.map (X.presheaf.germ U.1 x hxU).hom ((⊤ : X.IdealSheafData).ideal U) ≤
      sheafIdealDef (⊤ : X.IdealSheafData) x :=
    le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
      Ideal.map (X.presheaf.germ V.1.1 x V.2).hom ((⊤ : X.IdealSheafData).ideal V.1)) ⟨U, hxU⟩
  have h2 := Ideal.mem_map_of_mem (X.presheaf.germ U.1 x hxU).hom h1
  rw [map_one] at h2
  exact (Ideal.eq_top_iff_one _).mpr (SetLike.le_def.mp h3 h2)

theorem sheaf_eq_lem_7 (x : X) : sheafIdealDef (⊥ : X.IdealSheafData) x = ⊥ := by
  have h : ∀ U : X.affineOpens, (⊥ : X.IdealSheafData).ideal U = ⊥ := fun U => by simp
  simp only [sheafIdealDef, h, Ideal.map_bot, iSup_bot]

theorem le_of_sheaf_lem_7 {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    sheafIdealDef I x ≤ sheafIdealDef J x := by
  show (⨆ U : {U : X.affineOpens // x ∈ U.1.1},
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1)) ≤
      ⨆ U : {U : X.affineOpens // x ∈ U.1.1},
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1)
  exact iSup_mono fun U => Ideal.map_mono (h U.1)

private theorem ideal_le_of_scheme_sheaf_lem_2 {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : {U : X.affineOpens // x ∈ U.1.1}) :
    Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (I.ideal U.1) ≤ sheafIdealDef I x :=
  le_iSup (fun V : {V : X.affineOpens // x ∈ V.1.1} =>
    Ideal.map (X.presheaf.germ V.1.1 x V.2).hom (I.ideal V.1)) U

private theorem le_of_scheme_sheaf_lem_67 {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    sheafIdealDef (I ⊔ J) x ≤ sheafIdealDef I x ⊔ sheafIdealDef J x := by
  show (⨆ U : {U : X.affineOpens // x ∈ U.1.1},
      Ideal.map (X.presheaf.germ U.1.1 x U.2).hom ((I ⊔ J).ideal U.1)) ≤
      sheafIdealDef I x ⊔ sheafIdealDef J x
  refine iSup_le fun U => ?_
  have h1 : (I ⊔ J).ideal U.1 = I.ideal U.1 ⊔ J.ideal U.1 := rfl
  rw [h1, Ideal.map_sup]
  exact sup_le (le_sup_of_le_left (ideal_le_of_scheme_sheaf_lem_2 I x U))
    (le_sup_of_le_right (ideal_le_of_scheme_sheaf_lem_2 J x U))

theorem eq_of_sheaf_lem_57 (I J : X.IdealSheafData) (x : X) :
    sheafIdealDef (I ⊔ J) x = sheafIdealDef I x ⊔ sheafIdealDef J x :=
  le_antisymm (le_of_scheme_sheaf_lem_67 I J x)
    (sup_le (le_of_sheaf_lem_7 le_sup_left x) (le_of_sheaf_lem_7 le_sup_right x))

theorem eq_of_sheaf_lem_50 (I J : X.IdealSheafData) (x : X) :
    sheafIdealDef (I * J) x = sheafIdealDef I x * sheafIdealDef J x := by
  obtain ⟨U, hxU⟩ := X.mem_of_scheme_lem_11 x
  have hmul : (I * J).ideal U = I.ideal U * J.ideal U :=
    congrFun (Scheme.IdealSheafData.ideal_mul ..) U
  rw [ideal_eq_of_sheaf_lem_2 (I * J) x U hxU, ideal_eq_of_sheaf_lem_2 I x U hxU,
    ideal_eq_of_sheaf_lem_2 J x U hxU, hmul, Ideal.map_mul]

private theorem sheaf_eq_of_scheme_lem_3 {X : Scheme.{u}} :
    (1 : X.IdealSheafData) = ⊤ := rfl

theorem eq_of_sheaf_lem_35 (I : X.IdealSheafData) (n : ℕ) (x : X) :
    sheafIdealDef (I ^ n) x = sheafIdealDef I x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, sheaf_eq_of_scheme_lem_3, sheaf_eq_lem_6, Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, pow_succ, eq_of_sheaf_lem_50, ih]

private theorem local_ring_iff_of_scheme_lem {X : Scheme.{u}} (x : X) (U : X.Opens) (hxU : x ∈ U)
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

private theorem local_ring_iff_of_scheme_sheaf_lem {X : Scheme.{u}}
    (I : X.IdealSheafData) (x : X) (U : X.affineOpens) (hxU : x ∈ U.1) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal U,
      (X.presheaf.germ U.1 x hxU).hom f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hxU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    exact (local_ring_iff_of_scheme_lem x U.1 hxU f).mpr (h f hf)
  · intro h f hf
    exact (local_ring_iff_of_scheme_lem x U.1 hxU f).mp (h f hf)

theorem local_ring_iff_of_sheaf_lem (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ sheafIdealDef I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨U, h_step_43544⟩ := X.mem_of_scheme_lem_11 x
  have hxU : x ∈ U.1 := h_step_43544
  rw [ideal_eq_of_sheaf_lem_2 I x U hxU, Ideal.map_le_iff_le_comap,
    local_ring_iff_of_scheme_sheaf_lem I x U hxU]
  constructor
  · intro h f hf
    exact h f hf
  · intro h f hf
    exact h hf

theorem iff_of_sheaf_lem_13 (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ sheafIdealDef I x ≠ ⊤ := by
  rw [local_ring_iff_of_sheaf_lem]
  refine ⟨fun h htop => ?_, fun h => IsLocalRing.le_maximalIdeal h⟩
  rw [htop, top_le_iff] at h
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top h

noncomputable def aux_sym_9990 (I : X.IdealSheafData) (x : X) : ℕ∞ :=
  aux_sym_8641 (sheafIdealDef I x)

theorem eq_of_sheaf_lem_11 (I : X.IdealSheafData) (x : X) :
    aux_sym_9990 I x = aux_sym_8641 (sheafIdealDef I x) := rfl

theorem local_ring_iff_of_sheaf_lem_2 (I : X.IdealSheafData) (x : X) (n : ℕ) :
    (n : ℕ∞) ≤ aux_sym_9990 I x ↔
      sheafIdealDef I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n :=
  local_ring_iff_of_ideal_lem_4 (sheafIdealDef I x) n

theorem sheaf_eq_zero_lem (x : X) : aux_sym_9990 (⊤ : X.IdealSheafData) x = 0 := by
  rw [eq_of_sheaf_lem_11, sheaf_eq_lem_6, ideal_eq_zero_lem]

theorem sheaf_eq_lem_2 (x : X) : aux_sym_9990 (⊥ : X.IdealSheafData) x = ⊤ := by
  rw [eq_of_sheaf_lem_11, sheaf_eq_lem_7, ideal_eq_lem_40]

theorem le_of_sheaf_lem_17 {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    aux_sym_9990 J x ≤ aux_sym_9990 I x :=
  le_of_ideal_lem_14 (le_of_sheaf_lem_7 h x)

theorem eq_of_sheaf_lem_55 (I J : X.IdealSheafData) (x : X) :
    aux_sym_9990 (I ⊔ J) x = min (aux_sym_9990 I x) (aux_sym_9990 J x) := by
  rw [eq_of_sheaf_lem_11, eq_of_sheaf_lem_57, eq_of_ideal_lem_60]
  rfl

theorem le_of_sheaf_lem_30 (I J : X.IdealSheafData) (x : X) :
    aux_sym_9990 I x + aux_sym_9990 J x ≤ aux_sym_9990 (I * J) x := by
  rw [eq_of_sheaf_lem_11 (I * J), eq_of_sheaf_lem_50]
  exact le_of_ideal_lem_67 (sheafIdealDef I x) (sheafIdealDef J x)

theorem le_of_sheaf_lem_15 (I : X.IdealSheafData) (c : ℕ) (x : X) :
    (c : ℕ∞) * aux_sym_9990 I x ≤ aux_sym_9990 (I ^ c) x := by
  rw [eq_of_sheaf_lem_11 (I ^ c), eq_of_sheaf_lem_35]
  exact le_of_ideal_lem_87 (sheafIdealDef I x) c

theorem iff_of_sheaf_lem_11 (I : X.IdealSheafData) (x : X) :
    1 ≤ aux_sym_9990 I x ↔ x ∈ I.support := by
  rw [eq_of_sheaf_lem_11, local_ring_iff_of_ideal_lem_3, local_ring_iff_of_sheaf_lem]

theorem iff_of_sheaf_lem_6 (I : X.IdealSheafData) (x : X) :
    aux_sym_9990 I x = 0 ↔ x ∉ I.support := by
  rw [eq_of_sheaf_lem_11, local_ring_iff_of_ideal_lem_2,
    local_ring_iff_of_sheaf_lem]

theorem ne_of_sheaf_lem [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (x : X) (h : sheafIdealDef I x ≠ ⊥) : aux_sym_9990 I x ≠ ⊤ := by
  obtain ⟨U, hxU⟩ := X.mem_of_scheme_lem_11 x
  have h_step_10222 : x ∈ U.1 := hxU
  have h_step_16721 : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let h_step_52379 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x h_step_10222).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, h_step_10222⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, h_step_10222⟩
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (U.2.primeIdealOf ⟨x, h_step_10222⟩).asIdeal.primeCompl _ h_step_16721
  rw [eq_of_sheaf_lem_11]
  exact ne_of_ideal_lem_10 h

theorem iff_of_sheaf_lem_9 [IsLocallyNoetherian X] (I : X.IdealSheafData) (x : X) :
    aux_sym_9990 I x = ⊤ ↔ sheafIdealDef I x = ⊥ := by
  constructor
  · intro h
    by_contra aux_sym_8036
    exact ne_of_sheaf_lem I x aux_sym_8036 h
  · intro h
    rw [eq_of_sheaf_lem_11, h, ideal_eq_lem_40]

theorem eq_of_sheaf_lem_41 {I J : X.IdealSheafData} {x : X}
    (h : sheafIdealDef I x = sheafIdealDef J x) : aux_sym_9990 I x = aux_sym_9990 J x := by
  rw [eq_of_sheaf_lem_11, eq_of_sheaf_lem_11, h]

theorem local_ring_iff_of_sheaf_lem_4 (I : X.IdealSheafData) (x : X) :
    aux_sym_9990 I x = 1 ↔
      sheafIdealDef I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
        ¬ sheafIdealDef I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  constructor
  · intro h
    constructor
    · have ha : ((1 : ℕ) : ℕ∞) ≤ aux_sym_9990 I x := by rw [h]; simp
      simpa using (local_ring_iff_of_sheaf_lem_2 I x 1).mp ha
    · intro hle
      have h2 := (local_ring_iff_of_sheaf_lem_2 I x 2).mpr hle
      rw [h] at h2
      have h3 : (2 : ℕ) ≤ 1 := by exact_mod_cast h2
      omega
  · rintro ⟨ha, hb⟩
    have ha' : ((1 : ℕ) : ℕ∞) ≤ aux_sym_9990 I x := (local_ring_iff_of_sheaf_lem_2 I x 1).mpr (by simpa using ha)
    have hb' : ¬ ((2 : ℕ) : ℕ∞) ≤ aux_sym_9990 I x := fun hc => hb ((local_ring_iff_of_sheaf_lem_2 I x 2).mp hc)
    rcases eq_or_ne (aux_sym_9990 I x) ⊤ with htop | hfin
    · exact absurd (htop ▸ le_top) hb'
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hn] at ha' hb' ⊢
      have hn1 : 1 ≤ n := by exact_mod_cast ha'
      have hn2 : ¬ (2 ≤ n) := fun hc => hb' (by exact_mod_cast hc)
      have hn3 : n = 1 := by omega
      rw [hn3, Nat.cast_one]

private theorem local_ring_le_lem_2 {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : IsLocalRing.maximalIdeal R ≠ ⊥) :
    ¬ IsLocalRing.maximalIdeal R ≤ IsLocalRing.maximalIdeal R ^ 2 := by
  intro hle
  refine h (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal R) (IsNoetherian.noetherian _) ?_ ?_)
  · rw [Ideal.smul_eq_mul, ← pow_two]
    exact hle
  · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge

theorem eq_of_sheaf_local_ring_lem [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (x : X)
    (h : sheafIdealDef I x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (aux_sym_8036 : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≠ ⊥) :
    aux_sym_9990 I x = 1 := by
  obtain ⟨U, hxU⟩ := X.mem_of_scheme_lem_11 x
  have h_step_10222 : x ∈ U.1 := hxU
  have h_step_16721 : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let h_step_52379 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x h_step_10222).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, h_step_10222⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := U.2.isLocalization_stalk ⟨x, h_step_10222⟩
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (U.2.primeIdealOf ⟨x, h_step_10222⟩).asIdeal.primeCompl _ h_step_16721
  rw [local_ring_iff_of_sheaf_lem_4]
  refine ⟨h.le, ?_⟩
  rw [h]
  exact local_ring_le_lem_2 aux_sym_8036

private theorem aux_mem_lem_1197 {R : Type*} [CommRing R]
    (W : Set (PrimeSpectrum R)) (hW : IsClosed W) (q : PrimeSpectrum R)
    (h : PrimeSpectrum.vanishingIdeal W ≤ q.asIdeal) : q ∈ W := by
  have h0 : q ∈ PrimeSpectrum.zeroLocus
      ((PrimeSpectrum.vanishingIdeal W : Ideal R) : Set R) :=
    (PrimeSpectrum.mem_zeroLocus _ _).mpr (fun y hy => h hy)
  rwa [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hW.closure_eq] at h0

private theorem ideal_local_ring_eq_of_localization_lem {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing S] (p : Ideal R) [p.IsPrime] [IsLocalization p.primeCompl S]
    (J : Ideal R) (aux_sym_5952 : J.IsRadical) (h_step_15218 : J ≤ p)
    (aux_sym_2099 : ∀ q : Ideal R, q.IsPrime → J ≤ q → q ≤ p → q = p) :
    Ideal.map (algebraMap R S) J = IsLocalRing.maximalIdeal S := by
  have aux_sym_5060 : Ideal.map (algebraMap R S) p = IsLocalRing.maximalIdeal S :=
    IsLocalization.AtPrime.map_eq_maximalIdeal ..
  have h_step_13795 : Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) ≤ p := by
    intro r hr
    by_contra hrp
    rw [Ideal.mem_comap] at hr
    have h_step_33099 : r ∈ p.primeCompl := hrp
    have hunit : IsUnit (algebraMap R S r) := IsLocalization.map_units S ⟨r, h_step_33099⟩
    have h_step_13830 := (IsLocalRing.mem_maximalIdeal _).mp hr
    rw [mem_nonunits_iff] at h_step_13830
    exact h_step_13830 hunit
  refine le_antisymm (le_trans (Ideal.map_mono h_step_15218) (le_of_eq aux_sym_5060)) ?_
  have hle : IsLocalRing.maximalIdeal S ≤ (Ideal.map (algebraMap R S) J).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨h_step_39703, hPprime⟩
    have : P.IsPrime := hPprime
    have h_step_2512 : P ≤ IsLocalRing.maximalIdeal S := IsLocalRing.le_maximalIdeal hPprime.ne_top
    have h1 : Ideal.comap (algebraMap R S) P = p := by
      refine aux_sym_2099 _ (Ideal.comap_isPrime (algebraMap R S) P) ?_ ?_
      · rw [← Ideal.map_le_iff_le_comap]
        exact h_step_39703
      · exact le_trans (Ideal.comap_mono h_step_2512) h_step_13795
    have heq : IsLocalRing.maximalIdeal S = P := by
      rw [← aux_sym_5060, ← h1]
      exact IsLocalization.map_under p.primeCompl S P
    exact heq.le
  refine hle.trans ?_
  rw [← IsLocalization.map_radical p.primeCompl S J]
  exact Ideal.map_mono aux_sym_5952

theorem scheme_sheaf_eq_lem_22 (Z : TopologicalSpace.Closeds X) (ξ : X)
    (T : Set X) (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T) :
    sheafIdealDef (Scheme.IdealSheafData.vanishingIdeal Z) ξ
      = IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) := by
  obtain ⟨U, h_step_43544⟩ := X.mem_of_scheme_lem_11 ξ
  have hxU : ξ ∈ U.1 := h_step_43544
  have hU : IsAffineOpen U.1 := U.2
  have h_step_22980 : IsClosed (Z : Set X) := Z.2
  have hcont : Continuous (⇑(hU.fromSpec)) := (hU.fromSpec).continuous
  have h_step_28997 : ξ ∈ T := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have h_step_19607 : ξ ∈ (Z : Set X) := hT.1.2 h_step_28997
  have h_step_18947 : IsClosed ((⇑hU.fromSpec ⁻¹' (Z : Set X)) : Set (PrimeSpectrum Γ(X, U.1))) :=
    h_step_22980.preimage hcont
  have h_step_5234 : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
      = PrimeSpectrum.vanishingIdeal (⇑hU.fromSpec ⁻¹' (Z : Set X)) := rfl
  have hfp : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) = ξ :=
    hU.fromSpec_primeIdealOf ⟨ξ, hxU⟩
  have h_step_23287 : hU.primeIdealOf ⟨ξ, hxU⟩ ∈ (⇑(hU.fromSpec) ⁻¹' (Z : Set X)) := by
    show (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) ∈ (Z : Set X)
    rw [hfp]
    exact h_step_19607
  rw [ideal_eq_of_sheaf_lem_2 _ ξ U hxU, h_step_5234]
  let h_step_52379 : Algebra Γ(X, U.1) (X.presheaf.stalk ξ) :=
    (X.presheaf.germ U.1 ξ hxU).hom.toAlgebra
  have hloc : IsLocalization (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk ξ) := hU.isLocalization_stalk ⟨ξ, hxU⟩
  have halg : (X.presheaf.germ U.1 ξ hxU).hom
      = algebraMap Γ(X, U.1) (X.presheaf.stalk ξ) := rfl
  rw [halg]
  refine ideal_local_ring_eq_of_localization_lem (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal _
    (PrimeSpectrum.isRadical_vanishingIdeal _) ?_ ?_
  · intro f hf
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hf _ h_step_23287
  · intro q hq h_step_53014 hqp
    have hQW : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈
        ((⇑hU.fromSpec ⁻¹' (Z : Set X)) : Set (PrimeSpectrum Γ(X, U.1))) :=
      aux_mem_lem_1197 _ h_step_18947 ⟨q, hq⟩ h_step_53014
    have hQP : (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ⤳ hU.primeIdealOf ⟨ξ, hxU⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact fun y hy => hqp hy
    have h_step_8607 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ⤳ ξ := by
      have h_step_51411 := hQP.map hcont
      rwa [hfp] at h_step_51411
    have h_step_1294 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ (Z : Set X) := hQW
    have hirr : IsIrreducible
        (closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))}) :=
      isIrreducible_singleton.closure
    have h_step_36483 : closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} ⊆ (Z : Set X) :=
      h_step_22980.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_step_1294)
    have h_step_50408 : T ⊆ closure {(⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1))} := by
      rw [← hξ]
      exact closure_minimal
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_step_8607)) isClosed_closure
    have hmax := hT.2 ⟨hirr, h_step_36483⟩ h_step_50408
    have h_step_36618 : (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) ∈ T :=
      hmax (subset_closure (Set.mem_singleton _))
    have h_step_55988 : ξ ⤳ (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) :=
      specializes_iff_mem_closure.mpr (by rw [hξ]; exact h_step_36618)
    have hind : Topology.IsInducing (⇑(hU.fromSpec)) :=
      (hU.fromSpec).isOpenEmbedding.toIsEmbedding.toIsInducing
    have h3 : (⇑(hU.fromSpec)) (hU.primeIdealOf ⟨ξ, hxU⟩) ⤳
        (⇑(hU.fromSpec)) (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) := by
      rw [hfp]
      exact h_step_55988
    have hPQ : hU.primeIdealOf ⟨ξ, hxU⟩ ⤳ (⟨q, hq⟩ : PrimeSpectrum Γ(X, U.1)) :=
      hind.specializes_iff.mp h3
    have hpq : (hU.primeIdealOf ⟨ξ, hxU⟩).asIdeal ≤ q := by
      have h2 := specializes_iff_mem_closure.mp hPQ
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at h2
      exact fun y hy => h2 hy
    exact le_antisymm hqp hpq

theorem scheme_sheaf_eq_lem_11 [IsLocallyNoetherian X] (Z : TopologicalSpace.Closeds X)
    (ξ : X) (T : Set X) (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T)
    (aux_sym_8036 : IsLocalRing.maximalIdeal (X.presheaf.stalk ξ) ≠ ⊥) :
    aux_sym_9990 (Scheme.IdealSheafData.vanishingIdeal Z) ξ = 1 :=
  eq_of_sheaf_local_ring_lem _ ξ
    (scheme_sheaf_eq_lem_22 Z ξ T hT hξ) aux_sym_8036

private theorem local_ring_ne_lem {R : Type*} [CommRing R] [IsLocalRing R]
    (h : ¬ IsField R) : IsLocalRing.maximalIdeal R ≠ ⊥ :=
  fun hb => h (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hb)

theorem scheme_sheaf_eq_lem_27 [IsLocallyNoetherian X]
    (Z : TopologicalSpace.Closeds X) (ξ : X) (T : Set X)
    (hT : Maximal (fun s : Set X => IsIrreducible s ∧ s ⊆ (Z : Set X)) T)
    (hξ : IsGenericPoint ξ T)
    (h_step_16375 : ¬ IsField (X.presheaf.stalk ξ)) :
    aux_sym_9990 (Scheme.IdealSheafData.vanishingIdeal Z) ξ = 1 :=
  scheme_sheaf_eq_lem_11 Z ξ T hT hξ (local_ring_ne_lem h_step_16375)

private theorem ideal_local_ring_eq_of_ring_hom_lem {R S : Type*} [CommRing R] [CommRing S]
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
    have h_step_5611 : g z ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      apply hz
      have h2 := hu.map f
      rwa [hfg] at h2
    have h3 : f (g z) ∈ Ideal.map f (IsLocalRing.maximalIdeal R) := Ideal.mem_map_of_mem _ h_step_5611
    rwa [hfg] at h3

private theorem ideal_eq_of_local_ring_ring_hom_lem_2 {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) (J : Ideal R) :
    aux_sym_8641 (Ideal.map f J) = aux_sym_8641 J := by
  have hf := ideal_local_ring_eq_of_ring_hom_lem f g hgf hfg
  have hg := ideal_local_ring_eq_of_ring_hom_lem g f hfg hgf
  have h1 : aux_sym_8641 J ≤ aux_sym_8641 (Ideal.map f J) :=
    le_of_ideal_local_ring_lem f hf.le J
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have h2 : Ideal.map g (Ideal.map f J) = J := by
    rw [Ideal.map_map, hcomp, Ideal.map_id]
  have h3 : aux_sym_8641 (Ideal.map f J) ≤ aux_sym_8641 (Ideal.map g (Ideal.map f J)) :=
    le_of_ideal_local_ring_lem g hg.le (Ideal.map f J)
  rw [h2] at h3
  exact le_antisymm h3 h1

open CategoryTheory in
private theorem aux_eq_lem_13356 {A B C : CommRingCat} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (x : A) : g.hom (f.hom x) = k.hom x := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

open CategoryTheory in
theorem comap_eq_of_scheme_sheaf_lem_133 {Y : Scheme.{u}} (h : Y ⟶ X) [IsOpenImmersion h]
    (I : X.IdealSheafData) (y : Y) :
    aux_sym_9990 (I.comap h) y = aux_sym_9990 I (h.base y) := by
  obtain ⟨U, h_step_29421⟩ := Y.mem_of_scheme_lem_11 y
  have hyU : y ∈ U.1 := h_step_29421
  have h_step_24819 : IsAffineOpen (h ''ᵁ U.1) := U.2.image_of_isOpenImmersion h
  have hxV : h.base y ∈ (h ''ᵁ U.1) := ⟨y, hyU, rfl⟩
  let h_step_33828 : Γ(X, h ''ᵁ U.1) ≃+* Γ(Y, U.1) := (h.appIso U.1).commRingCatIsoToRingEquiv
  have aux_sym_8526 : (I.comap h).ideal U
      = Ideal.map ((h.appIso U.1).hom).hom (I.ideal ⟨h ''ᵁ U.1, h_step_24819⟩) := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I h U]
    exact Ideal.comap_symm h_step_33828 ..
  have key : (h.appIso U.1).inv ≫
        (h.app (h ''ᵁ U.1) ≫ Y.presheaf.germ (h ⁻¹ᵁ h ''ᵁ U.1) y hxV)
      = Y.presheaf.germ U.1 y hyU := by
    rw [← Category.assoc, Scheme.Hom.appIso_inv_app]
    exact Y.presheaf.germ_res _ y hxV
  have h_step_51586 : (h.appIso U.1).hom ≫ Y.presheaf.germ U.1 y hyU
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
    have h4 := congrArg CommRingCat.Hom.hom h_step_51586
    rwa [CommRingCat.hom_comp, CommRingCat.hom_comp] at h4
  have h_step_10568 : ∀ x, ((inv (h.stalkMap y)).hom) ((h.stalkMap y).hom x) = x := fun x => by
    rw [aux_eq_lem_13356 _ _ _ (IsIso.hom_inv_id (h.stalkMap y)) x, CommRingCat.hom_id]
    rfl
  have h_step_14619 : ∀ x, ((h.stalkMap y).hom) ((inv (h.stalkMap y)).hom x) = x := fun x => by
    rw [aux_eq_lem_13356 _ _ _ (IsIso.inv_hom_id (h.stalkMap y)) x, CommRingCat.hom_id]
    rfl
  rw [eq_of_sheaf_lem_11, eq_of_sheaf_lem_11,
    ideal_eq_of_sheaf_lem_2 (I.comap h) y U hyU,
    ideal_eq_of_sheaf_lem_2 I (h.base y) ⟨h ''ᵁ U.1, h_step_24819⟩ hxV, aux_sym_8526, Ideal.map_map, hcomp,
    ← Ideal.map_map]
  exact ideal_eq_of_local_ring_ring_hom_lem_2 (h.stalkMap y).hom (inv (h.stalkMap y)).hom h_step_10568 h_step_14619 _

open CategoryTheory in
theorem comap_eq_of_scheme_sheaf_lem_216 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (J : B.IdealSheafData)
    (x : ↥A) : aux_sym_9990 (J.comap f) x = aux_sym_9990 J (f.base x) :=
  comap_eq_of_scheme_sheaf_lem_133 f J x

noncomputable def aux_sym_2398 (I : X.IdealSheafData) (m : ℕ) : Set X :=
  {x : X | (m : ℕ∞) ≤ aux_sym_9990 I x}

theorem iff_of_sheaf_lem_16 (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∈ aux_sym_2398 I m ↔ (m : ℕ∞) ≤ aux_sym_9990 I x := Iff.rfl

theorem local_ring_iff_of_sheaf_lem_3 (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    x ∈ aux_sym_2398 I m ↔
      sheafIdealDef I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ m := by
  rw [iff_of_sheaf_lem_16, local_ring_iff_of_sheaf_lem_2]

theorem eq_of_sheaf_lem_53 (I : X.IdealSheafData) : aux_sym_2398 I 0 = Set.univ := by
  ext x
  simp [iff_of_sheaf_lem_16]

theorem iff_of_sheaf_lem_5 (I : X.IdealSheafData) (x : X) :
    x ∈ aux_sym_2398 I 1 ↔ x ∈ I.support := by
  rw [iff_of_sheaf_lem_16, Nat.cast_one, iff_of_sheaf_lem_11]

theorem eq_of_sheaf_lem_61 (I : X.IdealSheafData) : aux_sym_2398 I 1 = {x : X | x ∈ I.support} := by
  ext x
  exact iff_of_sheaf_lem_5 I x

theorem sheaf_eq_lem_8 (m : ℕ) (hm : 1 ≤ m) :
    aux_sym_2398 (⊤ : X.IdealSheafData) m = ∅ := by
  ext x
  simp only [iff_of_sheaf_lem_16, Set.mem_empty_iff_false, iff_false, not_le, sheaf_eq_zero_lem]
  have h : 0 < m := hm
  exact_mod_cast h

theorem subset_of_sheaf_lem_2 (I : X.IdealSheafData) {m m' : ℕ} (h : m ≤ m') :
    aux_sym_2398 I m' ⊆ aux_sym_2398 I m := by
  intro x hx
  rw [iff_of_sheaf_lem_16] at hx ⊢
  refine le_trans ?_ hx
  exact_mod_cast h

theorem subset_of_sheaf_lem_3 {I J : X.IdealSheafData} (h : I ≤ J) (m : ℕ) :
    aux_sym_2398 J m ⊆ aux_sym_2398 I m := by
  intro x hx
  rw [iff_of_sheaf_lem_16] at hx ⊢
  exact le_trans hx (le_of_sheaf_lem_17 h x)

theorem subset_of_sheaf_lem_6 (I J : X.IdealSheafData) (m m' : ℕ) :
    aux_sym_2398 I m ∩ aux_sym_2398 J m' ⊆ aux_sym_2398 (I * J) (m + m') := by
  rintro x ⟨hx, hx'⟩
  rw [iff_of_sheaf_lem_16] at hx hx' ⊢
  calc ((m + m' : ℕ) : ℕ∞) = (m : ℕ∞) + (m' : ℕ∞) := by push_cast; ring
    _ ≤ aux_sym_9990 I x + aux_sym_9990 J x := add_le_add hx hx'
    _ ≤ aux_sym_9990 (I * J) x := le_of_sheaf_lem_30 I                   J x

theorem subset_of_sheaf_lem_4 (I : X.IdealSheafData) (c m : ℕ) :
    aux_sym_2398 I m ⊆ aux_sym_2398 (I ^ c) (c * m) := by
  intro x hx
  rw [iff_of_sheaf_lem_16] at hx ⊢
  calc ((c * m : ℕ) : ℕ∞) = (c : ℕ∞) * (m : ℕ∞) := by push_cast; ring
    _ ≤ (c : ℕ∞) * aux_sym_9990 I x := by gcongr
    _ ≤ aux_sym_9990 (I ^ c) x := le_of_sheaf_lem_15                   I c x

end AuxNs6572
