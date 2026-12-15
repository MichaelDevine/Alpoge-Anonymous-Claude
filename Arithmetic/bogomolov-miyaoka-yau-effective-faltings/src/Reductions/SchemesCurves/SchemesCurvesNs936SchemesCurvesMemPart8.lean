import Mathlib
import Reductions.MatrixLinear.SchemesCurvesNs936SubmoduleIdeal
import Reductions.SchemesCurves.DerivationSchemesCurves930

namespace SchemesCurvesNs936

variable (k : Type*) [CommRing k]
variable {S : Type*} [CommRing S] [Algebra k S]
variable {S' : Type*} [CommRing S'] [Algebra S S'] [Algebra k S'] [IsScalarTower k S S']

private theorem schemes_curves_mem_of_ideal_lem_20 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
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

private theorem schemes_curves_eq_lem_3594 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (c : A) (D₀ : Derivation R A A) (x : A) : (c • D₀) x = c * D₀ x := rfl

private theorem schemes_curves_mem_of_ideal_lem_18 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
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
      have h_step_hyp_56252 : y ∈ P := by rw [← hP]; exact hy
      rw [smul_eq_mul, D₀.leibniz]
      simp only [smul_eq_mul, mul_add]
      refine P.add_mem ?_ ?_
      · have h1 : c * (a * D₀ y) = a * (c * D₀ y) := by ring
        rw [h1]
        exact P.mul_mem_left a ih
      · exact P.mul_mem_left c (P.mul_mem_right (D₀ a) h_step_hyp_56252)

private theorem schemes_curves_exists_of_ideal_lem_22 {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (J : Ideal A) {x : B}
    (hx : x ∈ J.map (algebraMap A B)) :
    ∃ (y : A) (t : M), y ∈ J ∧ x * algebraMap A B (t : A) = algebraMap A B y := by
  obtain ⟨u, hu⟩ := (IsLocalization.mem_map_algebraMap_iff (M := M) (S := B)).mp hx
  exact ⟨u.1, u.2, u.1.2, hu⟩

private theorem abelian_heights_lt_lem_36 {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (P : Ideal A) {y : A}
    (hy : algebraMap A B y ∈ P.map (algebraMap A B)) :
    ∃ m : M, (m : A) * y ∈ P := by
  obtain ⟨p, t, hp, h⟩ := schemes_curves_exists_of_ideal_lem_22 M P hy
  have h2 : algebraMap A B (y * (t : A)) = algebraMap A B p := by
    rw [map_mul]; linear_combination h
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := B)).mp h2
  refine ⟨c * t, ?_⟩
  have heq : ((c * t : M) : A) * y = (c : A) * p := by
    push_cast
    linear_combination hc
  rw [heq]
  exact P.mul_mem_left _ hp

theorem schemes_curves_prop_of_ideal_lem_330 (M : Submonoid S) [IsLocalization M S']
    {P : Ideal S} {D : Derivation k S S} (hD : D ∈ submoduleIdealDef k P) :
    (D.schemesCurvesDef_26 (S' := S') M) ∈
      submoduleIdealDef k (P.map (algebraMap S S')) := by
  have hD' := (matrix_linear_iff_of_ideal_lem_12 k P D).mp hD
  rw [matrix_linear_iff_of_ideal_lem_12]
  refine schemes_curves_mem_of_ideal_lem_20 (D.schemesCurvesDef_26 (S' := S') M) ?_
  intro p hp
  rw [Derivation.schemes_curves_prop_lem_58]
  exact Ideal.mem_map_of_mem _ (hD' p hp)

theorem schemes_curves_le_of_ideal_lem_58 (M : Submonoid S) [IsLocalization M S'] (P J : Ideal S) :
    (IsIdealAbsIdealExistsPred k P J).map (algebraMap S S') ≤
      IsIdealAbsIdealExistsPred k (P.map (algebraMap S S')) (J.map (algebraMap S S')) := by
  rw [Ideal.map_le_iff_le_comap, matrix_linear_iff_of_ideal_lem_22]
  constructor
  · intro x hx
    rw [Ideal.mem_comap]
    exact ideal_le_lem_114 k _ _ (Ideal.mem_map_of_mem _ hx)
  · intro D hD x hx
    rw [Ideal.mem_comap]
    have h : algebraMap S S' (D x) =
        (D.schemesCurvesDef_26 (S' := S') M) (algebraMap S S' x) := by
      rw [Derivation.schemes_curves_prop_lem_58]
    rw [h]
    exact matrix_linear_mem_of_ideal_lem_24 k _ _ _
      (schemes_curves_prop_of_ideal_lem_330 (S' := S') k M hD)
      (Ideal.mem_map_of_mem _ hx)

theorem schemes_curves_eq_of_ideal_lem_478 (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (D : Derivation k S' S')
    (hD : D ∈ submoduleIdealDef k (P.map (algebraMap S S'))) :
    ∃ (m : M) (D₁ : Derivation k S S), D₁ ∈ submoduleIdealDef k P ∧
      ∀ s : S, algebraMap S S' (m : S) * D (algebraMap S S' s) = algebraMap S S' (D₁ s) := by
  have h_step_hyp_24056 := (matrix_linear_iff_of_ideal_lem_12 k (P.map (algebraMap S S')) D).mp hD
  obtain ⟨m₀, D₀, h_eq_hyp_3386⟩ :=
    Derivation.schemes_curves_eq_lem_1736 (S' := S') M D
  obtain ⟨G, hG⟩ := hP
  have key : ∀ g : S, ∃ n : M, g ∈ G → (n : S) * D₀ g ∈ P := by
    intro g
    by_cases hg : g ∈ G
    · have h_step_hyp_13988 : g ∈ P := by
        rw [← hG]
        exact Ideal.subset_span (Finset.mem_coe.mpr hg)
      have h1 : algebraMap S S' g ∈ P.map (algebraMap S S') := Ideal.mem_map_of_mem _ h_step_hyp_13988
      have h2 : D (algebraMap S S' g) ∈ P.map (algebraMap S S') := h_step_hyp_24056 _ h1
      have h3 : algebraMap S S' (D₀ g) ∈ P.map (algebraMap S S') := by
        rw [← h_eq_hyp_3386 g]
        exact Ideal.mul_mem_left _ _ h2
      obtain ⟨n, hn⟩ := abelian_heights_lt_lem_36 M P h3
      exact ⟨n, fun _ => hn⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose f hf using key
  obtain ⟨c, hcM, h_step_hyp_54798⟩ : ∃ c : S, c ∈ M ∧ ∀ g ∈ G, c * D₀ g ∈ P := by
    refine ⟨Finset.prod G (fun g => ((f g : S))),
      Submonoid.prod_mem M (fun g _ => (f g).2), ?_⟩
    intro g hg
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun g => ((f g : S))) hg
    have h4 : ((f g : S)) * r * D₀ g = r * (((f g : S)) * D₀ g) := by ring
    rw [hr, h4]
    exact P.mul_mem_left _ (hf g hg)
  refine ⟨⟨c * (m₀ : S), M.mul_mem hcM m₀.2⟩, c • D₀, ?_, ?_⟩
  · have hgen : ∀ g ∈ (↑G : Set S), c * D₀ g ∈ P := fun g hg => h_step_hyp_54798 g (Finset.mem_coe.mp hg)
    rw [matrix_linear_iff_of_ideal_lem_12]
    intro x hx
    have h := schemes_curves_mem_of_ideal_lem_18 hG D₀ c hgen x hx
    rw [schemes_curves_eq_lem_3594]
    exact h
  · intro s
    show algebraMap S S' (c * (m₀ : S)) * D (algebraMap S S' s)
        = algebraMap S S' ((c • D₀) s)
    rw [schemes_curves_eq_lem_3594, map_mul, map_mul, mul_assoc, h_eq_hyp_3386 s]

theorem schemes_curves_le_of_ideal_lem_136 (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (J : Ideal S) :
    IsIdealAbsIdealExistsPred k (P.map (algebraMap S S')) (J.map (algebraMap S S')) ≤
      (IsIdealAbsIdealExistsPred k P J).map (algebraMap S S') := by
  rw [matrix_linear_iff_of_ideal_lem_22]
  refine ⟨Ideal.map_mono (ideal_le_lem_114 k P J), ?_⟩
  intro D hD x hx
  obtain ⟨m, D₁, h_le_hyp_11480, hm⟩ := schemes_curves_eq_of_ideal_lem_478 k M hP D hD
  obtain ⟨y, t, hy, hxt⟩ := schemes_curves_exists_of_ideal_lem_22 M J hx
  have hxL : x ∈ (IsIdealAbsIdealExistsPred k P J).map (algebraMap S S') :=
    Ideal.map_mono (ideal_le_lem_114 k P J) hx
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
      (IsIdealAbsIdealExistsPred k P J).map (algebraMap S S') := by
    rw [hmul]
    refine sub_mem ?_ ?_
    · exact Ideal.mem_map_of_mem _ (matrix_linear_mem_of_ideal_lem_24 k P J D₁ h_le_hyp_11480 hy)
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

theorem schemes_curves_eq_of_ideal_lem_352 (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (J : Ideal S) :
    (IsIdealAbsIdealExistsPred k P J).map (algebraMap S S') =
      IsIdealAbsIdealExistsPred k (P.map (algebraMap S S')) (J.map (algebraMap S S')) :=
  le_antisymm (schemes_curves_le_of_ideal_lem_58 k M P J) (schemes_curves_le_of_ideal_lem_136 k M hP J)

theorem schemes_curves_eq_of_ideal_lem_446 (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    (idealAbsDef_10 k P r J).map (algebraMap S S') =
      idealAbsDef_10 k (P.map (algebraMap S S')) r (J.map (algebraMap S S')) := by
  induction r with
  | zero => rw [ideal_eq_lem_488, ideal_eq_lem_488]
  | succ r ih =>
      rw [matrix_linear_eq_of_ideal_lem_18, matrix_linear_eq_of_ideal_lem_18, schemes_curves_eq_of_ideal_lem_352 k M hP, ih]

theorem schemes_curves_eq_of_ideal_lem_94 (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (J : Ideal S) :
    (IsIdealAbsIdealExistsPred k P J).map (algebraMap S S') =
      IsIdealAbsIdealExistsPred k (P.map (algebraMap S S')) (J.map (algebraMap S S')) :=
  schemes_curves_eq_of_ideal_lem_352 k (Submonoid.powers g) hP J

theorem schemes_curves_eq_of_ideal_lem_320 (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    (idealAbsDef_10 k P r J).map (algebraMap S S') =
      idealAbsDef_10 k (P.map (algebraMap S S')) r (J.map (algebraMap S S')) :=
  schemes_curves_eq_of_ideal_lem_446 k (Submonoid.powers g) hP r J

end SchemesCurvesNs936
