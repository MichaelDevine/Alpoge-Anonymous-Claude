import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

section h_step_hyp_30958

variable {X : Scheme.{u}}

theorem abs_exists_of_ideal_lem_6 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) :
    B ∈ upperBounds {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} := by
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem abs_exists_of_ideal_lem_4 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) :
    BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem schemes_curves_le_of_ideal_lem_28 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) (x : ↥X) :
    idealIdealDef_62 N x ≤ ((IsIdealAbsIdealExistsPred4 N : ℕ) : ℕ∞) := by
  have hxB : idealIdealDef_62 N x ≤ (B : ℕ∞) := hB x
  have h_ne_hyp_104 : (B : ℕ∞) ≠ ⊤ := by simp
  have coeff_ne_zero_of_val_lem : idealIdealDef_62 N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    exact h_ne_hyp_104 (top_le_iff.mp hxB)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp coeff_ne_zero_of_val_lem
  have hmem : ∃ y : ↥X, (m : ℕ∞) ≤ idealIdealDef_62 N y := ⟨x, hm.le⟩
  have hle : m ≤ IsIdealAbsIdealExistsPred4 N := le_csSup (abs_exists_of_ideal_lem_4 N hB) hmem
  rw [← hm]
  exact_mod_cast hle

theorem schemes_curves_le_of_ideal_lem_156 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) :
    IsIdealAbsIdealExistsPred4 N ≤ B := by
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} ≤ B
  exact csSup_le' (abs_exists_of_ideal_lem_6 N hB)

theorem schemes_curves_eq_of_ideal_lem_448 [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) :
    ∃ x : ↥X, idealIdealDef_62 N x = ((IsIdealAbsIdealExistsPred4 N : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} := abs_exists_of_ideal_lem_4 N hB
  have hnonempty : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x}.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty ↥X›
    exact ⟨0, x₀, by simp⟩
  have hmem := Nat.sSup_mem hnonempty hbdd
  obtain ⟨x, hx⟩ := hmem
  have h_step_hyp_50860 : IsIdealAbsIdealExistsPred4 N = sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} := rfl
  refine ⟨x, ?_⟩
  rw [h_step_hyp_50860]
  refine le_antisymm ?_ hx
  have h_ne_zero_hyp_872 : idealIdealDef_62 N x ≤ (B : ℕ∞) := hB x
  have hne_top : idealIdealDef_62 N x ≠ ⊤ := by
    intro h
    rw [h] at h_ne_zero_hyp_872
    simp at h_ne_zero_hyp_872
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have h_mem_hyp_3210 : n ∈ {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} := ⟨x, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} := le_csSup hbdd h_mem_hyp_3210
  calc idealIdealDef_62 N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem schemes_curves_nonempty_of_ideal_lem [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) :
    (IsIdealAbsIdealIffPred2 N (IsIdealAbsIdealExistsPred4 N)).Nonempty := by
  obtain ⟨x, hx⟩ := schemes_curves_eq_of_ideal_lem_448 N hB
  exact ⟨x, (schemes_curves_iff_of_ideal_lem_38 N (IsIdealAbsIdealExistsPred4 N) x).mpr hx.ge⟩

theorem schemes_curves_eq_zero_of_ideal_lem_6 [IsEmpty ↥X] (N : X.IdealSheafData) :
    IsIdealAbsIdealExistsPred4 N = 0 := by
  have h : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} = 0
  rw [h, h0]

theorem schemes_curves_lt_of_ideal_lem_14 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) {c : ℕ} (hc : IsIdealAbsIdealExistsPred4 N < c) (x : ↥X) :
    idealIdealDef_62 N x < (c : ℕ∞) := by
  have h1 : idealIdealDef_62 N x ≤ ((IsIdealAbsIdealExistsPred4 N : ℕ) : ℕ∞) := schemes_curves_le_of_ideal_lem_28 N hB x
  have h2 : ((IsIdealAbsIdealExistsPred4 N : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem schemes_curves_eq_of_ideal_lem_228 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) {c : ℕ} (hc : IsIdealAbsIdealExistsPred4 N < c) :
    IsIdealAbsIdealIffPred2 N c = ∅ := by
  ext x
  constructor
  · intro hx
    have h1 : (c : ℕ∞) ≤ idealIdealDef_62 N x := (schemes_curves_iff_of_ideal_lem_38 N c x).mp hx
    exact absurd h1 (not_le.mpr (schemes_curves_lt_of_ideal_lem_14 N hB hc x))
  · intro hx
    exact hx.elim

theorem schemes_curves_lt_of_ideal_lem_6 (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) {c : ℕ} (hc : 1 ≤ c)
    (h : IsIdealAbsIdealIffPred2 N c = ∅) :
    IsIdealAbsIdealExistsPred4 N < c := by
  have key : IsIdealAbsIdealExistsPred4 N ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hx⟩ := hn
    have hlt : ¬ ((c : ℕ∞) ≤ idealIdealDef_62 N x) := by
      intro hcon
      have hmem : x ∈ IsIdealAbsIdealIffPred2 N c := (schemes_curves_iff_of_ideal_lem_38 N c x).mpr hcon
      rw [h] at hmem
      simp at hmem
    have hnc : n < c := by
      by_contra hcon
      push Not at hcon
      have hcast : (c : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hcon
      exact hlt (le_trans hcast hx)
    omega
  omega

end h_step_hyp_30958

section h_step_hyp_46746

variable {X : Scheme.{u}}

theorem abs_exists_of_ideal_lem_2 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    B ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} := by
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem abs_exists_of_ideal_lem_8 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem schemes_curves_le_of_ideal_lem_56 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) (S : Set ↥X) {x : ↥X} (hx : x ∈ S) :
    idealIdealDef_62 N x ≤ ((IsIdealAbsSchemeExistsPred N S : ℕ) : ℕ∞) := by
  have hxB : idealIdealDef_62 N x ≤ (B : ℕ∞) := hB x
  have coeff_ne_zero_of_val_lem : idealIdealDef_62 N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    simp at hxB
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp coeff_ne_zero_of_val_lem
  have hmem : m ∈ {n : ℕ | ∃ y ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N y} := ⟨x, hx, hm.le⟩
  have hle : m ≤ IsIdealAbsSchemeExistsPred N S := le_csSup (abs_exists_of_ideal_lem_8 N hB S) hmem
  rw [← hm]
  exact_mod_cast hle

theorem schemes_curves_le_of_ideal_lem_120 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    IsIdealAbsSchemeExistsPred N S ≤ B := by
  show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} ≤ B
  exact csSup_le' (abs_exists_of_ideal_lem_2 N hB S)

theorem schemes_curves_exists_of_ideal_lem_10 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) {S : Set ↥X} (hS : S.Nonempty) :
    ∃ x ∈ S, idealIdealDef_62 N x = ((IsIdealAbsSchemeExistsPred N S : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} := abs_exists_of_ideal_lem_8 N hB S
  have hnonempty : {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨0, x₀, hx₀, by simp⟩
  obtain ⟨x, hxS, hx⟩ := Nat.sSup_mem hnonempty hbdd
  have h_step_hyp_50860 : IsIdealAbsSchemeExistsPred N S = sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} := rfl
  refine ⟨x, hxS, ?_⟩
  rw [h_step_hyp_50860]
  refine le_antisymm ?_ hx
  have h_ne_zero_hyp_872 : idealIdealDef_62 N x ≤ (B : ℕ∞) := hB x
  have hne_top : idealIdealDef_62 N x ≠ ⊤ := by
    intro h
    rw [h] at h_ne_zero_hyp_872
    simp at h_ne_zero_hyp_872
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have h_mem_hyp_3210 : n ∈ {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} := ⟨x, hxS, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} := le_csSup hbdd h_mem_hyp_3210
  calc idealIdealDef_62 N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem schemes_curves_eq_zero_of_ideal_lem_12 (N : X.IdealSheafData) :
    IsIdealAbsSchemeExistsPred N (∅ : Set ↥X) = 0 := by
  have h : {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ idealIdealDef_62 N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ idealIdealDef_62 N x} = 0
  rw [h, h0]

theorem schemes_curves_lt_of_ideal_lem_12 (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x ∈ S, idealIdealDef_62 N x < (c : ℕ∞)) :
    IsIdealAbsSchemeExistsPred N S < c := by
  have key : IsIdealAbsSchemeExistsPred N S ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hxS, hx⟩ := hn
    have hlt : (n : ℕ∞) < (c : ℕ∞) := lt_of_le_of_lt hx (h x hxS)
    have hnc : n < c := by exact_mod_cast hlt
    omega
  omega

theorem schemes_curves_lt_of_ideal_lem_4 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ}
    (hc : IsIdealAbsSchemeExistsPred N S < c) {x : ↥X} (hx : x ∈ S) :
    idealIdealDef_62 N x < (c : ℕ∞) := by
  have h1 : idealIdealDef_62 N x ≤ ((IsIdealAbsSchemeExistsPred N S : ℕ) : ℕ∞) :=
    schemes_curves_le_of_ideal_lem_56 N hB S hx
  have h2 : ((IsIdealAbsSchemeExistsPred N S : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem schemes_curves_iff_of_ideal_lem_6 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    IsIdealAbsSchemeExistsPred N S = 0 ↔ ∀ x ∈ S, idealIdealDef_62 N x = 0 := by
  constructor
  · intro h x hx
    have h1 : idealIdealDef_62 N x ≤ ((IsIdealAbsSchemeExistsPred N S : ℕ) : ℕ∞) :=
      schemes_curves_le_of_ideal_lem_56 N hB S hx
    rw [h] at h1
    have h2 : idealIdealDef_62 N x ≤ (0 : ℕ∞) := by exact_mod_cast h1
    exact nonpos_iff_eq_zero.mp h2
  · intro h
    have combinatoricsGraphDef_132 : (0 : ℕ) ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} := by
      intro n hn
      obtain ⟨x, hxS, hx⟩ := hn
      rw [h x hxS] at hx
      have core_arithmetic_le_lem_1142 : (n : ℕ∞) = 0 := nonpos_iff_eq_zero.mp hx
      have hn1 : n = 0 := by exact_mod_cast core_arithmetic_le_lem_1142
      omega
    have key : IsIdealAbsSchemeExistsPred N S ≤ 0 := by
      show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x} ≤ 0
      exact csSup_le' combinatoricsGraphDef_132
    omega

end h_step_hyp_46746

section Combination

variable {X : Scheme.{u}}

theorem schemes_curves_eq_of_ideal_lem_274 (A J : X.IdealSheafData) (c : ℕ) :
    IsIdealAbsIdealIffPred2 (A ⊔ J) c = IsIdealAbsIdealIffPred2 A c ∩ IsIdealAbsIdealIffPred2 J c := by
  ext x
  simp only [Set.mem_inter_iff, schemes_curves_iff_of_ideal_lem_38, schemes_curves_eq_of_ideal_lem_458, le_min_iff]

theorem schemes_curves_eq_of_ideal_lem_340 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ) (x : ↥X) :
    idealIdealDef_62 (N ^ m ⊔ I ^ s) x
      = min ((m : ℕ∞) * idealIdealDef_62 N x) ((s : ℕ∞) * idealIdealDef_62 I x) := by
  rw [schemes_curves_eq_of_ideal_lem_458, schemes_curves_eq_of_ideal_scheme_lem_968 k p, schemes_curves_eq_of_ideal_scheme_lem_968 k p]

theorem schemes_curves_eq_of_ideal_lem_534 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    IsIdealAbsIdealIffPred2 (N ^ m ⊔ I ^ s) (m * s) = IsIdealAbsIdealIffPred2 N s ∩ IsIdealAbsIdealIffPred2 I m := by
  rw [schemes_curves_eq_of_ideal_lem_274, schemes_curves_eq_of_ideal_scheme_lem_576 k p N hm s, mul_comm m s,
    schemes_curves_eq_of_ideal_scheme_lem_576 k p I hs m]

theorem schemes_curves_le_of_ideal_lem_138 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ)
    (h : ∀ x ∈ IsIdealAbsIdealIffPred2 I m, idealIdealDef_62 N x ≤ (s : ℕ∞)) (x : ↥X) :
    idealIdealDef_62 (N ^ m ⊔ I ^ s) x ≤ ((m * s : ℕ) : ℕ∞) := by
  rw [schemes_curves_eq_of_ideal_lem_340 k p N I m s x]
  by_cases hx : x ∈ IsIdealAbsIdealIffPred2 I m
  · refine le_trans (min_le_left _ _) ?_
    have h1 : idealIdealDef_62 N x ≤ (s : ℕ∞) := h x hx
    calc (m : ℕ∞) * idealIdealDef_62 N x ≤ (m : ℕ∞) * (s : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]
  · refine le_trans (min_le_right _ _) ?_
    have hle : idealIdealDef_62 I x ≤ (m : ℕ∞) :=
      le_of_lt (not_le.mp (fun hc => hx ((schemes_curves_iff_of_ideal_lem_38 I m x).mpr hc)))
    calc (s : ℕ∞) * idealIdealDef_62 I x ≤ (s : ℕ∞) * (m : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]; exact mul_comm _ _

theorem schemes_curves_iff_of_ideal_lem_14 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    IsIdealAbsIdealIffPred2 (N ^ m ⊔ I ^ s) (m * s) = ∅ ↔ ∀ x ∈ IsIdealAbsIdealIffPred2 I m, idealIdealDef_62 N x < (s : ℕ∞) := by
  rw [schemes_curves_eq_of_ideal_lem_534 k p N I hm hs]
  constructor
  · intro h x hx
    by_contra hcon
    push Not at hcon
    have hmem : x ∈ IsIdealAbsIdealIffPred2 N s ∩ IsIdealAbsIdealIffPred2 I m :=
      ⟨(schemes_curves_iff_of_ideal_lem_38 N s x).mpr hcon, hx⟩
    rw [h] at hmem
    exact hmem.elim
  · intro h
    ext x
    constructor
    · intro hx
      exact absurd ((schemes_curves_iff_of_ideal_lem_38 N s x).mp hx.1) (not_le.mpr (h x hx.2))
    · intro hx
      exact hx.elim

end Combination

section h_step_hyp_57154

variable {X Y : Scheme.{u}}

theorem schemes_curves_le_of_ideal_lem_140 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) (y : ↥Y) :
    idealIdealDef_62 (N.comap h) y ≤ (B : ℕ∞) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_772 k p h N y]
  exact hB _

theorem schemes_curves_le_of_ideal_lem_18 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) :
    IsIdealAbsIdealExistsPred4 (N.comap h) ≤ IsIdealAbsIdealExistsPred4 N := by
  show sSup {n : ℕ | ∃ y : ↥Y, (n : ℕ∞) ≤ idealIdealDef_62 (N.comap h) y} ≤ IsIdealAbsIdealExistsPred4 N
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy⟩ := hn
  rw [schemes_curves_eq_of_ideal_scheme_lem_772 k p h N y] at hy
  exact le_csSup (abs_exists_of_ideal_lem_4 N hB) ⟨h.base y, hy⟩

theorem schemes_curves_le_of_ideal_lem_142 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N I : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) (m : ℕ) :
    IsIdealAbsSchemeExistsPred (N.comap h) (IsIdealAbsIdealIffPred2 (I.comap h) m)
      ≤ IsIdealAbsSchemeExistsPred N (IsIdealAbsIdealIffPred2 I m) := by
  show sSup {n : ℕ | ∃ y ∈ IsIdealAbsIdealIffPred2 (I.comap h) m, (n : ℕ∞) ≤ idealIdealDef_62 (N.comap h) y}
      ≤ IsIdealAbsSchemeExistsPred N (IsIdealAbsIdealIffPred2 I m)
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy, hny⟩ := hn
  have hcs : IsIdealAbsIdealIffPred2 (I.comap h) m = ⇑h.base ⁻¹' IsIdealAbsIdealIffPred2 I m := schemes_curves_eq_of_ideal_scheme_lem_246 k p h I m
  have hx : h.base y ∈ IsIdealAbsIdealIffPred2 I m := by
    rw [hcs] at hy
    exact hy
  have h_step_hyp_30152 : idealIdealDef_62 (N.comap h) y = idealIdealDef_62 N (h.base y) := schemes_curves_eq_of_ideal_scheme_lem_772 k p h N y
  rw [h_step_hyp_30152] at hny
  have hmem : n ∈ {n : ℕ | ∃ x ∈ IsIdealAbsIdealIffPred2 I m, (n : ℕ∞) ≤ idealIdealDef_62 N x} :=
    ⟨h.base y, hx, hny⟩
  exact le_csSup (abs_exists_of_ideal_lem_8 N hB (IsIdealAbsIdealIffPred2 I m)) hmem

theorem schemes_curves_subset_of_ideal_lem_4 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) (c : ℕ) :
    ⇑h.base '' IsIdealAbsIdealIffPred2 (N.comap h) c ⊆ IsIdealAbsIdealIffPred2 N c := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_246 k p h N c]
  exact Set.image_preimage_subset _ _

theorem schemes_curves_prop_of_ideal_lem_266 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, idealIdealDef_62 N x ≤ (B : ℕ∞)) {c : ℕ}
    (hc : IsIdealAbsIdealExistsPred4 (N.comap h) < c) (y : ↥Y) :
    h.base y ∉ IsIdealAbsIdealIffPred2 N c := by
  intro hmem
  have hB' : ∀ z : ↥Y, idealIdealDef_62 (N.comap h) z ≤ (B : ℕ∞) := fun z =>
    schemes_curves_le_of_ideal_lem_140 k p h N hB z
  have h1 : (c : ℕ∞) ≤ idealIdealDef_62 N (h.base y) := (schemes_curves_iff_of_ideal_lem_38 N c (h.base y)).mp hmem
  have h2 : (c : ℕ∞) ≤ idealIdealDef_62 (N.comap h) y := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_772 k p h N y]
    exact h1
  have h3 : c ≤ IsIdealAbsIdealExistsPred4 (N.comap h) := by
    show c ≤ sSup {n : ℕ | ∃ z : ↥Y, (n : ℕ∞) ≤ idealIdealDef_62 (N.comap h) z}
    exact le_csSup (abs_exists_of_ideal_lem_4 (N.comap h) hB') ⟨y, h2⟩
  exact absurd hc (not_lt.mpr h3)

end h_step_hyp_57154

end SchemesCurvesNs936

end
