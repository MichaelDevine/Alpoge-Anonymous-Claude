import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

section h_step_27320

variable {X : Scheme.{u}}

theorem le_of_sheaf_lem_16 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) :
    B ∈ upperBounds {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} := by
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem le_of_sheaf_lem_14 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) :
    BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem le_of_sheaf_lem_6 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) (x : ↥X) :
    aux_sym_9990 N x ≤ ((sheafDef_11 N : ℕ) : ℕ∞) := by
  have hxB : aux_sym_9990 N x ≤ (B : ℕ∞) := hB x
  have h_step_12852 : (B : ℕ∞) ≠ ⊤ := by simp
  have aux_sym_8036 : aux_sym_9990 N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    exact h_step_12852 (top_le_iff.mp hxB)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp aux_sym_8036
  have hmem : ∃ y : ↥X, (m : ℕ∞) ≤ aux_sym_9990 N y := ⟨x, hm.le⟩
  have hle : m ≤ sheafDef_11 N := le_csSup (le_of_sheaf_lem_14 N hB) hmem
  rw [← hm]
  exact_mod_cast hle

theorem le_of_sheaf_lem_31 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) :
    sheafDef_11 N ≤ B := by
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} ≤ B
  exact csSup_le' (le_of_sheaf_lem_16 N hB)

theorem eq_of_sheaf_lem_52 [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) :
    ∃ x : ↥X, aux_sym_9990 N x = ((sheafDef_11 N : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} := le_of_sheaf_lem_14 N hB
  have hnonempty : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x}.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty ↥X›
    exact ⟨0, x₀, by simp⟩
  have hmem := Nat.sSup_mem hnonempty hbdd
  obtain ⟨x, hx⟩ := hmem
  have h_step_45035 : sheafDef_11 N = sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} := rfl
  refine ⟨x, ?_⟩
  rw [h_step_45035]
  refine le_antisymm ?_ hx
  have h_step_24503 : aux_sym_9990 N x ≤ (B : ℕ∞) := hB x
  have hne_top : aux_sym_9990 N x ≠ ⊤ := by
    intro h
    rw [h] at h_step_24503
    simp at h_step_24503
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have h_step_41559 : n ∈ {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} := ⟨x, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} := le_csSup hbdd h_step_41559
  calc aux_sym_9990 N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem nonempty_of_sheaf_lem [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) :
    (aux_sym_2398 N (sheafDef_11 N)).Nonempty := by
  obtain ⟨x, hx⟩ := eq_of_sheaf_lem_52 N hB
  exact ⟨x, (iff_of_sheaf_lem_16 N (sheafDef_11 N) x).mpr hx.ge⟩

theorem eq_zero_of_sheaf_lem [IsEmpty ↥X] (N : X.IdealSheafData) :
    sheafDef_11 N = 0 := by
  have h : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} = 0
  rw [h, h0]

theorem lt_of_sheaf_lem_5 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) {c : ℕ} (hc : sheafDef_11 N < c) (x : ↥X) :
    aux_sym_9990 N x < (c : ℕ∞) := by
  have h1 : aux_sym_9990 N x ≤ ((sheafDef_11 N : ℕ) : ℕ∞) := le_of_sheaf_lem_6 N hB x
  have h2 : ((sheafDef_11 N : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem eq_of_sheaf_lem_30 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) {c : ℕ} (hc : sheafDef_11 N < c) :
    aux_sym_2398 N c = ∅ := by
  ext x
  constructor
  · intro hx
    have h1 : (c : ℕ∞) ≤ aux_sym_9990 N x := (iff_of_sheaf_lem_16 N c x).mp hx
    exact absurd h1 (not_le.mpr (lt_of_sheaf_lem_5 N hB hc x))
  · intro hx
    exact hx.elim

theorem lt_of_sheaf_lem_3 (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) {c : ℕ} (hc : 1 ≤ c)
    (h : aux_sym_2398 N c = ∅) :
    sheafDef_11 N < c := by
  have key : sheafDef_11 N ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ aux_sym_9990 N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hx⟩ := hn
    have hlt : ¬ ((c : ℕ∞) ≤ aux_sym_9990 N x) := by
      intro hcon
      have hmem : x ∈ aux_sym_2398 N c := (iff_of_sheaf_lem_16 N c x).mpr hcon
      rw [h] at hmem
      simp at hmem
    have hnc : n < c := by
      by_contra hcon
      push Not at hcon
      have hcast : (c : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hcon
      exact hlt (le_trans hcast hx)
    omega
  omega

end h_step_27320

section h_step_41306

variable {X : Scheme.{u}}

theorem le_of_sheaf_lem_8 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    B ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} := by
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem le_of_sheaf_lem_21 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem le_of_sheaf_lem_10 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) (S : Set ↥X) {x : ↥X} (hx : x ∈ S) :
    aux_sym_9990 N x ≤ ((sheafDef_16 N S : ℕ) : ℕ∞) := by
  have hxB : aux_sym_9990 N x ≤ (B : ℕ∞) := hB x
  have aux_sym_8036 : aux_sym_9990 N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    simp at hxB
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp aux_sym_8036
  have hmem : m ∈ {n : ℕ | ∃ y ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N y} := ⟨x, hx, hm.le⟩
  have hle : m ≤ sheafDef_16 N S := le_csSup (le_of_sheaf_lem_21 N hB S) hmem
  rw [← hm]
  exact_mod_cast hle

theorem le_of_sheaf_lem_26 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    sheafDef_16 N S ≤ B := by
  show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} ≤ B
  exact csSup_le' (le_of_sheaf_lem_8 N hB S)

theorem eq_of_sheaf_lem_15 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) {S : Set ↥X} (hS : S.Nonempty) :
    ∃ x ∈ S, aux_sym_9990 N x = ((sheafDef_16 N S : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} := le_of_sheaf_lem_21 N hB S
  have hnonempty : {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨0, x₀, hx₀, by simp⟩
  obtain ⟨x, hxS, hx⟩ := Nat.sSup_mem hnonempty hbdd
  have h_step_45035 : sheafDef_16 N S = sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} := rfl
  refine ⟨x, hxS, ?_⟩
  rw [h_step_45035]
  refine le_antisymm ?_ hx
  have h_step_24503 : aux_sym_9990 N x ≤ (B : ℕ∞) := hB x
  have hne_top : aux_sym_9990 N x ≠ ⊤ := by
    intro h
    rw [h] at h_step_24503
    simp at h_step_24503
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have h_step_41559 : n ∈ {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} := ⟨x, hxS, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} := le_csSup hbdd h_step_41559
  calc aux_sym_9990 N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem eq_zero_of_sheaf_lem_2 (N : X.IdealSheafData) :
    sheafDef_16 N (∅ : Set ↥X) = 0 := by
  have h : {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ aux_sym_9990 N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ aux_sym_9990 N x} = 0
  rw [h, h0]

theorem lt_of_sheaf_lem_4 (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x ∈ S, aux_sym_9990 N x < (c : ℕ∞)) :
    sheafDef_16 N S < c := by
  have key : sheafDef_16 N S ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hxS, hx⟩ := hn
    have hlt : (n : ℕ∞) < (c : ℕ∞) := lt_of_le_of_lt hx (h x hxS)
    have hnc : n < c := by exact_mod_cast hlt
    omega
  omega

theorem lt_of_sheaf_lem_2 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ}
    (hc : sheafDef_16 N S < c) {x : ↥X} (hx : x ∈ S) :
    aux_sym_9990 N x < (c : ℕ∞) := by
  have h1 : aux_sym_9990 N x ≤ ((sheafDef_16 N S : ℕ) : ℕ∞) :=
    le_of_sheaf_lem_10 N hB S hx
  have h2 : ((sheafDef_16 N S : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem iff_of_sheaf_lem_3 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    sheafDef_16 N S = 0 ↔ ∀ x ∈ S, aux_sym_9990 N x = 0 := by
  constructor
  · intro h x hx
    have h1 : aux_sym_9990 N x ≤ ((sheafDef_16 N S : ℕ) : ℕ∞) :=
      le_of_sheaf_lem_10 N hB S hx
    rw [h] at h1
    have h2 : aux_sym_9990 N x ≤ (0 : ℕ∞) := by exact_mod_cast h1
    exact nonpos_iff_eq_zero.mp h2
  · intro h
    have aux_sym_1520 : (0 : ℕ) ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} := by
      intro n hn
      obtain ⟨x, hxS, hx⟩ := hn
      rw [h x hxS] at hx
      have aux_sym_1930 : (n : ℕ∞) = 0 := nonpos_iff_eq_zero.mp hx
      have hn1 : n = 0 := by exact_mod_cast aux_sym_1930
      omega
    have key : sheafDef_16 N S ≤ 0 := by
      show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ aux_sym_9990 N x} ≤ 0
      exact csSup_le' aux_sym_1520
    omega

end h_step_41306

section Combination

variable {X : Scheme.{u}}

theorem eq_of_sheaf_lem_34 (A J : X.IdealSheafData) (c : ℕ) :
    aux_sym_2398 (A ⊔ J) c = aux_sym_2398 A c ∩ aux_sym_2398 J c := by
  ext x
  simp only [Set.mem_inter_iff, iff_of_sheaf_lem_16, eq_of_sheaf_lem_55, le_min_iff]

theorem eq_of_scheme_sheaf_lem_237 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ) (x : ↥X) :
    aux_sym_9990 (N ^ m ⊔ I ^ s) x
      = min ((m : ℕ∞) * aux_sym_9990 N x) ((s : ℕ∞) * aux_sym_9990 I x) := by
  rw [eq_of_sheaf_lem_55, eq_of_scheme_sheaf_lem_332 k p, eq_of_scheme_sheaf_lem_332 k p]

theorem eq_of_scheme_sheaf_lem_386 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    aux_sym_2398 (N ^ m ⊔ I ^ s) (m * s) = aux_sym_2398 N s ∩ aux_sym_2398 I m := by
  rw [eq_of_sheaf_lem_34, eq_of_scheme_sheaf_lem_197 k p N hm s, mul_comm m s,
    eq_of_scheme_sheaf_lem_197 k p I hs m]

theorem le_of_scheme_sheaf_lem_87 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ)
    (h : ∀ x ∈ aux_sym_2398 I m, aux_sym_9990 N x ≤ (s : ℕ∞)) (x : ↥X) :
    aux_sym_9990 (N ^ m ⊔ I ^ s) x ≤ ((m * s : ℕ) : ℕ∞) := by
  rw [eq_of_scheme_sheaf_lem_237 k p N I m s x]
  by_cases hx : x ∈ aux_sym_2398 I m
  · refine le_trans (min_le_left _ _) ?_
    have h1 : aux_sym_9990 N x ≤ (s : ℕ∞) := h x hx
    calc (m : ℕ∞) * aux_sym_9990 N x ≤ (m : ℕ∞) * (s : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]
  · refine le_trans (min_le_right _ _) ?_
    have hle : aux_sym_9990 I x ≤ (m : ℕ∞) :=
      le_of_lt (not_le.mp (fun hc => hx ((iff_of_sheaf_lem_16 I m x).mpr hc)))
    calc (s : ℕ∞) * aux_sym_9990 I x ≤ (s : ℕ∞) * (m : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]; exact mul_comm _ _

theorem iff_of_scheme_sheaf_lem_25 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    aux_sym_2398 (N ^ m ⊔ I ^ s) (m * s) = ∅ ↔ ∀ x ∈ aux_sym_2398 I m, aux_sym_9990 N x < (s : ℕ∞) := by
  rw [eq_of_scheme_sheaf_lem_386 k p N I hm hs]
  constructor
  · intro h x hx
    by_contra hcon
    push Not at hcon
    have hmem : x ∈ aux_sym_2398 N s ∩ aux_sym_2398 I m :=
      ⟨(iff_of_sheaf_lem_16 N s x).mpr hcon, hx⟩
    rw [h] at hmem
    exact hmem.elim
  · intro h
    ext x
    constructor
    · intro hx
      exact absurd ((iff_of_sheaf_lem_16 N s x).mp hx.1) (not_le.mpr (h x hx.2))
    · intro hx
      exact hx.elim

end Combination

section h_step_50590

variable {X Y : Scheme.{u}}

theorem comap_le_of_scheme_sheaf_lem_18 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) (y : ↥Y) :
    aux_sym_9990 (N.comap h) y ≤ (B : ℕ∞) := by
  rw [aux_sym_7727 k p h N y]
  exact hB _

theorem comap_le_of_scheme_sheaf_lem (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) :
    sheafDef_11 (N.comap h) ≤ sheafDef_11 N := by
  show sSup {n : ℕ | ∃ y : ↥Y, (n : ℕ∞) ≤ aux_sym_9990 (N.comap h) y} ≤ sheafDef_11 N
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy⟩ := hn
  rw [aux_sym_7727 k p h N y] at hy
  exact le_csSup (le_of_sheaf_lem_14 N hB) ⟨h.base y, hy⟩

theorem comap_le_of_scheme_sheaf_lem_19 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N I : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) (m : ℕ) :
    sheafDef_16 (N.comap h) (aux_sym_2398 (I.comap h) m)
      ≤ sheafDef_16 N (aux_sym_2398 I m) := by
  show sSup {n : ℕ | ∃ y ∈ aux_sym_2398 (I.comap h) m, (n : ℕ∞) ≤ aux_sym_9990 (N.comap h) y}
      ≤ sheafDef_16 N (aux_sym_2398 I m)
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy, hny⟩ := hn
  have hcs : aux_sym_2398 (I.comap h) m = ⇑h.base ⁻¹' aux_sym_2398 I m := aux_sym_2465 k p h I m
  have hx : h.base y ∈ aux_sym_2398 I m := by
    rw [hcs] at hy
    exact hy
  have h_step_26621 : aux_sym_9990 (N.comap h) y = aux_sym_9990 N (h.base y) := aux_sym_7727 k p h N y
  rw [h_step_26621] at hny
  have hmem : n ∈ {n : ℕ | ∃ x ∈ aux_sym_2398 I m, (n : ℕ∞) ≤ aux_sym_9990 N x} :=
    ⟨h.base y, hx, hny⟩
  exact le_csSup (le_of_sheaf_lem_21 N hB (aux_sym_2398 I m)) hmem

theorem comap_subset_of_scheme_sheaf_lem_5 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) (c : ℕ) :
    ⇑h.base '' aux_sym_2398 (N.comap h) c ⊆ aux_sym_2398 N c := by
  rw [aux_sym_2465 k p h N c]
  exact Set.image_preimage_subset _ _

theorem of_scheme_sheaf_lem_221 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, aux_sym_9990 N x ≤ (B : ℕ∞)) {c : ℕ}
    (hc : sheafDef_11 (N.comap h) < c) (y : ↥Y) :
    h.base y ∉ aux_sym_2398 N c := by
  intro hmem
  have hB' : ∀ z : ↥Y, aux_sym_9990 (N.comap h) z ≤ (B : ℕ∞) := fun z =>
    comap_le_of_scheme_sheaf_lem_18 k p h N hB z
  have h1 : (c : ℕ∞) ≤ aux_sym_9990 N (h.base y) := (iff_of_sheaf_lem_16 N c (h.base y)).mp hmem
  have h2 : (c : ℕ∞) ≤ aux_sym_9990 (N.comap h) y := by
    rw [aux_sym_7727 k p h N y]
    exact h1
  have h3 : c ≤ sheafDef_11 (N.comap h) := by
    show c ≤ sSup {n : ℕ | ∃ z : ↥Y, (n : ℕ∞) ≤ aux_sym_9990 (N.comap h) z}
    exact le_csSup (le_of_sheaf_lem_14 (N.comap h) hB') ⟨y, h2⟩
  exact absurd hc (not_lt.mpr h3)

end h_step_50590

end AuxNs6572

end
