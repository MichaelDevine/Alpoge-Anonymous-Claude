import Mathlib
import Reductions.Derivation.DerivationSubmoduleIdeal3
import Reductions.Derivation.DerivationKaehlerLinearMap

namespace AuxNs6572

variable (k : Type*) [CommRing k]
variable {S : Type*} [CommRing S] [Algebra k S]
variable {S' : Type*} [CommRing S'] [Algebra S S'] [Algebra k S'] [IsScalarTower k S S']

private theorem alg_hom_mem_of_derivation_ideal_lem {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    {B : Type*} [CommRing B] [Algebra A B] [Algebra R B]
    (D' : Derivation R B B) {P : Ideal A}
    (hgen : ∀ p ∈ P, D' (algebraMap A B p) ∈ P.map (algebraMap A B)) :
    ∀ x ∈ P.map (algebraMap A B), D' x ∈ P.map (algebraMap A B) := by
  intro x hx
  have hx' : x ∈ Ideal.span ((algebraMap A B) '' (P : Set A)) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨p, hp, rfl⟩ := hy
      exact hgen p hp
  | zero => simp
  | add y z hy hz ihy ihz =>
      have h : D' (y + z) = D' y + D' z := by simp
      rw [h]
      exact Ideal.add_mem _ ihy ihz
  | smul a y hy ih =>
      have hy' : y ∈ P.map (algebraMap A B) := hy
      rw [smul_eq_mul, D'.leibniz]
      simp only [smul_eq_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hy')

private theorem eq_of_derivation_lem_706 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (c : A) (D₀ : Derivation R A A) (x : A) : (c • D₀) x = c * D₀ x := rfl

private theorem mem_of_derivation_ideal_lem_6 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {G : Set A} {P : Ideal A} (hP : Ideal.span G = P) (D₀ : Derivation R A A)
    (c : A) (hG : ∀ g ∈ G, c * D₀ g ∈ P) : ∀ x ∈ P, c * D₀ x ∈ P := by
  intro x hx
  rw [← hP] at hx
  induction hx using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero => simp
  | add y z hy hz ihy ihz =>
      have h : D₀ (y + z) = D₀ y + D₀ z := by simp
      rw [h, mul_add]
      exact P.add_mem ihy ihz
  | smul a y hy ih =>
      have h_step_49800 : y ∈ P := by rw [← hP]; exact hy
      rw [smul_eq_mul, D₀.leibniz]
      simp only [smul_eq_mul, mul_add]
      refine P.add_mem ?_ ?_
      · have h1 : c * (a * D₀ y) = a * (c * D₀ y) := by ring
        rw [h1]
        exact P.mul_mem_left a ih
      · exact P.mul_mem_left c (P.mul_mem_right (D₀ a) h_step_49800)

private theorem aux_lem_12898 {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (J : Ideal A) {x : B}
    (hx : x ∈ J.map (algebraMap A B)) :
    ∃ (y : A) (t : M), y ∈ J ∧ x * algebraMap A B (t : A) = algebraMap A B y := by
  obtain ⟨u, hu⟩ := (IsLocalization.mem_map_algebraMap_iff (M := M) (S := B)).mp hx
  exact ⟨u.1, u.2, u.1.2, hu⟩

private theorem aux_lem_6598 {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (P : Ideal A) {y : A}
    (hy : algebraMap A B y ∈ P.map (algebraMap A B)) :
    ∃ m : M, (m : A) * y ∈ P := by
  obtain ⟨p, t, hp, h⟩ := aux_lem_12898 M P hy
  have h2 : algebraMap A B (y * (t : A)) = algebraMap A B p := by
    rw [map_mul]; linear_combination h
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := B)).mp h2
  refine ⟨c * t, ?_⟩
  have heq : ((c * t : M) : A) * y = (c : A) * p := by
    push_cast
    linear_combination hc
  rw [heq]
  exact P.mul_mem_left _ hp

theorem alg_hom_mem_of_derivation_ideal_lem_2 (M : Submonoid S) [IsLocalization M S']
    {P : Ideal S} {D : Derivation k S S} (hD : D ∈ derivationSubmoduleIdealDef_2 k P) :
    (D.derivationLocalizationSubmonoidDef (S' := S') M) ∈
      derivationSubmoduleIdealDef_2 k (P.map (algebraMap S S')) := by
  have hD' := (iff_of_derivation_ideal_lem k P D).mp hD
  rw [iff_of_derivation_ideal_lem]
  refine alg_hom_mem_of_derivation_ideal_lem (D.derivationLocalizationSubmonoidDef (S' := S') M) ?_
  intro p hp
  rw [Derivation.alg_hom_eq_of_derivation_localization_lem_2]
  exact Ideal.mem_map_of_mem _ (hD' p hp)

theorem alg_hom_le_of_ideal_localization_lem (M : Submonoid S) [IsLocalization M S'] (P J : Ideal S) :
    (idealDef_18 k P J).map (algebraMap S S') ≤
      idealDef_18 k (P.map (algebraMap S S')) (J.map (algebraMap S S')) := by
  rw [Ideal.map_le_iff_le_comap, iff_of_ideal_lem_33]
  constructor
  · intro x hx
    rw [Ideal.mem_comap]
    exact le_of_ideal_lem_81 k _ _ (Ideal.mem_map_of_mem _ hx)
  · intro D hD x hx
    rw [Ideal.mem_comap]
    have h : algebraMap S S' (D x) =
        (D.derivationLocalizationSubmonoidDef (S' := S') M) (algebraMap S S' x) := by
      rw [Derivation.alg_hom_eq_of_derivation_localization_lem_2]
    rw [h]
    exact mem_of_derivation_ideal_lem_5 k _ _ _
      (alg_hom_mem_of_derivation_ideal_lem_2 (S' := S') k M hD)
      (Ideal.mem_map_of_mem _ hx)

theorem derivation_alg_hom_eq_of_kaehler_lem_3 (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (D : Derivation k S' S')
    (hD : D ∈ derivationSubmoduleIdealDef_2 k (P.map (algebraMap S S'))) :
    ∃ (m : M) (D₁ : Derivation k S S), D₁ ∈ derivationSubmoduleIdealDef_2 k P ∧
      ∀ s : S, algebraMap S S' (m : S) * D (algebraMap S S' s) = algebraMap S S' (D₁ s) := by
  have h_step_21322 := (iff_of_derivation_ideal_lem k (P.map (algebraMap S S')) D).mp hD
  obtain ⟨m₀, D₀, h_step_19176⟩ :=
    Derivation.derivation_alg_hom_eq_of_kaehler_lem_2 (S' := S') M D
  obtain ⟨G, hG⟩ := hP
  have key : ∀ g : S, ∃ n : M, g ∈ G → (n : S) * D₀ g ∈ P := by
    intro g
    by_cases hg : g ∈ G
    · have h_step_12339 : g ∈ P := by
        rw [← hG]
        exact Ideal.subset_span (Finset.mem_coe.mpr hg)
      have h1 : algebraMap S S' g ∈ P.map (algebraMap S S') := Ideal.mem_map_of_mem _ h_step_12339
      have h2 : D (algebraMap S S' g) ∈ P.map (algebraMap S S') := h_step_21322 _ h1
      have h3 : algebraMap S S' (D₀ g) ∈ P.map (algebraMap S S') := by
        rw [← h_step_19176 g]
        exact Ideal.mul_mem_left _ _ h2
      obtain ⟨n, hn⟩ := aux_lem_6598 M P h3
      exact ⟨n, fun _ => hn⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose f hf using key
  obtain ⟨c, hcM, h_step_48520⟩ : ∃ c : S, c ∈ M ∧ ∀ g ∈ G, c * D₀ g ∈ P := by
    refine ⟨Finset.prod G (fun g => ((f g : S))),
      Submonoid.prod_mem M (fun g _ => (f g).2), ?_⟩
    intro g hg
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun g => ((f g : S))) hg
    have h4 : ((f g : S)) * r * D₀ g = r * (((f g : S)) * D₀ g) := by ring
    rw [hr, h4]
    exact P.mul_mem_left _ (hf g hg)
  refine ⟨⟨c * (m₀ : S), M.mul_mem hcM m₀.2⟩, c • D₀, ?_, ?_⟩
  · have hgen : ∀ g ∈ (↑G : Set S), c * D₀ g ∈ P := fun g hg => h_step_48520 g (Finset.mem_coe.mp hg)
    rw [iff_of_derivation_ideal_lem]
    intro x hx
    have h := mem_of_derivation_ideal_lem_6 hG D₀ c hgen x hx
    rw [eq_of_derivation_lem_706]
    exact h
  · intro s
    show algebraMap S S' (c * (m₀ : S)) * D (algebraMap S S' s)
        = algebraMap S S' ((c • D₀) s)
    rw [eq_of_derivation_lem_706, map_mul, map_mul, mul_assoc, h_step_19176 s]

theorem alg_hom_le_of_kaehler_ideal_lem (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (J : Ideal S) :
    idealDef_18 k (P.map (algebraMap S S')) (J.map (algebraMap S S')) ≤
      (idealDef_18 k P J).map (algebraMap S S') := by
  rw [iff_of_ideal_lem_33]
  refine ⟨Ideal.map_mono (le_of_ideal_lem_81 k P J), ?_⟩
  intro D hD x hx
  obtain ⟨m, D₁, h_step_41229, hm⟩ := derivation_alg_hom_eq_of_kaehler_lem_3 k M hP D hD
  obtain ⟨y, t, hy, hxt⟩ := aux_lem_12898 M J hx
  have hxL : x ∈ (idealDef_18 k P J).map (algebraMap S S') :=
    Ideal.map_mono (le_of_ideal_lem_81 k P J) hx
  have h1 : D (x * algebraMap S S' (t : S)) = D (algebraMap S S' y) := by rw [hxt]
  rw [D.leibniz] at h1
  simp only [smul_eq_mul] at h1
  have e1 := hm y
  have e2 := hm (t : S)
  have hmul : algebraMap S S' ((m : S) * (t : S)) * D x
      = algebraMap S S' (D₁ y) - x * algebraMap S S' (D₁ (t : S)) := by
    rw [map_mul]
    linear_combination algebraMap S S' (m : S) * h1 + e1 - x * e2
  have hmem : algebraMap S S' ((m : S) * (t : S)) * D x ∈
      (idealDef_18 k P J).map (algebraMap S S') := by
    rw [hmul]
    refine sub_mem ?_ ?_
    · exact Ideal.mem_map_of_mem _ (mem_of_derivation_ideal_lem_5 k P J D₁ h_step_41229 hy)
    · exact Ideal.mul_mem_right _ _ hxL
  have hu : IsUnit (algebraMap S S' ((m : S) * (t : S))) := by
    rw [map_mul]
    exact (IsLocalization.map_units (M := M) (S := S') m).mul
      (IsLocalization.map_units (M := M) (S := S') t)
  obtain ⟨u, hu'⟩ := hu
  have hrw : D x = (↑u⁻¹ : S') * (algebraMap S S' ((m : S) * (t : S)) * D x) := by
    rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
  rw [hrw]
  exact Ideal.mul_mem_left _ _ hmem

theorem alg_hom_of_kaehler_ideal_lem_3 (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (J : Ideal S) :
    (idealDef_18 k P J).map (algebraMap S S') =
      idealDef_18 k (P.map (algebraMap S S')) (J.map (algebraMap S S')) :=
  le_antisymm (alg_hom_le_of_ideal_localization_lem k M P J) (alg_hom_le_of_kaehler_ideal_lem k M hP J)

theorem alg_hom_of_kaehler_ideal_lem_4 (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    (idealDef_24 k P r J).map (algebraMap S S') =
      idealDef_24 k (P.map (algebraMap S S')) r (J.map (algebraMap S S')) := by
  induction r with
  | zero => rw [eq_of_ideal_lem_109, eq_of_ideal_lem_109]
  | succ r ih =>
      rw [eq_of_ideal_lem_15, eq_of_ideal_lem_15, alg_hom_of_kaehler_ideal_lem_3 k M hP, ih]

theorem alg_hom_of_kaehler_ideal_lem (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (J : Ideal S) :
    (idealDef_18 k P J).map (algebraMap S S') =
      idealDef_18 k (P.map (algebraMap S S')) (J.map (algebraMap S S')) :=
  alg_hom_of_kaehler_ideal_lem_3 k (Submonoid.powers g) hP J

theorem alg_hom_of_kaehler_ideal_lem_2 (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    (idealDef_24 k P r J).map (algebraMap S S') =
      idealDef_24 k (P.map (algebraMap S S')) r (J.map (algebraMap S S')) :=
  alg_hom_of_kaehler_ideal_lem_4 k (Submonoid.powers g) hP r J

end AuxNs6572
