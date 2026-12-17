module
public import Proofs.Submodule.SubmoduleZmodFinset

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs385
noncomputable section

abbrev aux_sym_2678 := ℕ →₀ ℤ
abbrev aux_sym_7418 := AddMonoidAlgebra ℤ aux_sym_2678

def mono (i : ℕ) (p : SignType × ℤ) : aux_sym_7418 := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def aux_sym_6377 (e : aux_sym_2678) : aux_sym_7418 := AddMonoidAlgebra.single e 1

def aux_decl_350 (e : aux_sym_2678) : ℤ := e.sum fun _ a => a
def aux_sym_272 (e : aux_sym_2678) : ℕ := e.sum fun _ a => a.natAbs

def aux_sym_2804 (D : ℕ) (w : aux_sym_7418) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((aux_sym_272 e : ℝ) / D)

def AuxNs6840 (lo hi : ℕ) (w : aux_sym_7418) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def coeffSumDef_4 (P : aux_sym_2678 → Prop) (w : aux_sym_7418) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-aux_decl_350 e) else 0
def ev (w : aux_sym_7418) : ℚ := coeffSumDef_4 (fun _ => True) w

def auxDef_7234 (H : ℕ → ℕ) (i : ℕ) (e : aux_sym_2678) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def aux_sym_4773 (H : ℕ → ℕ) (i : ℕ) (w : aux_sym_7418) : ℚ := coeffSumDef_4 (auxDef_7234 H i) w

def AuxNs1940 (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def AuxNs6329 (i : ℕ) (g' g : aux_sym_7418) : Prop :=
  ∀ P : aux_sym_2678 → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, coeffSumDef_4 P (L * g') = coeffSumDef_4 P (L * g)

def auxDef_2583 (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure AuxNs841 where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev optionDef_97 := Option Bool

open Classical in
structure AuxNs2322 (D i : ℕ) (p : AuxNs841) (I : Prop) (g : optionDef_97 → aux_sym_7418) : Prop where
  aux_sym_2 : ∀ s, AuxNs6840 i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : auxDef_2583 (-p.b) (ev (g (some false)))
  div : auxDef_2583 p.ζ (ev (g (some true)))
  norm : ∀ s, aux_sym_2804 D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  aux_sym_10774 : 0 < D

def Frame.Flat (aux_sym_2504 : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ aux_sym_2504.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → aux_sym_2504.H j = h
lemma Frame.Flat.aux_sym_60 {aux_sym_2504 : Frame} {i i' h j j' : ℕ} (H : aux_sym_2504.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    aux_sym_2504.Flat j j' h := by
  obtain ⟨hi, hH, hw⟩ := H
  refine ⟨by omega, ?_, fun k hk hk' => hw k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | hlt
  · exact hH
  · exact (hw (j - 1) (by omega) (by omega)).le

def AuxNs841.AuxNs1035 (p : AuxNs841) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def AuxNs3503 {X Y : Type} (n : ℝ) (T : X → Y → aux_sym_7418) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → aux_sym_7418) (B : M → Y → aux_sym_7418), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end aux_sym_4249.AuxNs385
