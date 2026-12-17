module

public import Proofs.Measure.MeasureFilterDistEq4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_10020

namespace aux_sym_3844
section Classes
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {𝒲 h_step_34459 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def AuxNs5889 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

theorem AuxNs5889.aux_sym_256 (c : AuxStruct26.aux_sym_223 𝒲) : AuxNs5889 𝒲 0 := fun a => by
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs
  exacts [c.aux_lem_533 Unit, c.bot Unit]
theorem AuxNs5889.smul (c : AuxStruct26.aux_sym_223 𝒲) {y : M.F} (hy : AuxNs5889 𝒲 y) (t : ℝ≥0) : AuxNs5889 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2]; exact AuxNs5889.aux_sym_256 c
  · exact fun a => aux_sym_6440.aux_sym_10291 ht y a ▸ hy _
theorem AuxNs5889.aux_sym_76 (C : M.AuxNs3039) (c : Fin C.n → ℝ) {y : M.F} (hy : AuxNs5889 𝒲 y) :
    AuxNs5889 (C.auxDef_4916 𝒲) (C.aux_sym_76 c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
theorem AuxNs5889.aux_decl_612 (C : M.AuxNs3039) {y : M.F} (hy : AuxNs5889 𝒲 y) : AuxNs5889 (C.auxDef_8098 𝒲) (C.aux_decl_612 y) :=
  fun _ => ⟨_, hy _, rfl⟩

def AuxNs3039.AuxNs5559 (C : M.AuxNs3039) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem AuxNs3039.AuxNs5559.aux_sym_208 {C : M.AuxNs3039} {z : M.F} (hC : C.AuxNs5559 z) (c : AuxStruct26.aux_sym_223 𝒲) (hz : AuxNs5889 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.aux_lem_533 Unit, c.bot Unit, hz a]
theorem le_of_nnreal_lem_48 (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.AuxNs3039) (c : Fin C.n → ℝ), C.AuxNs5559 T ∧ aux_sym_2804 (C.aux_sym_76 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := aux_le_lem_4382 (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_6440.aux_sym_8603]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (aux_sym_6440.aux_sym_10291 h T a)⟩)]

variable (h : M.Indep 𝒲 h_step_34459) (c : AuxStruct26.aux_sym_223 𝒲) (c' : AuxStruct26.aux_sym_223 h_step_34459)
include h c c'
theorem Indep.aux_eq_lem_3409 {x y z : M.F} (hx : AuxNs5889 𝒲 x) (hy : AuxNs5889 𝒲 y) (hz : AuxNs5889 h_step_34459 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine aux_sym_6440.eq_of_finset_lem_225 fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem : (s.sup fun b => x.step b ⊓ y.step (a - b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.aux_eq_lem_13622 c c' (c.inf _ (hx b) _ (hy (a - b))) mem (hz t)
    rw [aux_eq_lem_16223] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _

variable {C : M.AuxNs3039} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem AuxNs3039.aux_eq_lem_3722 (l : Fin C.n → ℝ) {y z : M.F} (hy : AuxNs5889 𝒲 y) (hz : AuxNs5889 h_step_34459 z) :
    C.aux_sym_76 l (y ⊞₂ z) = C.aux_sym_76 l y ⊞₂ C.aux_decl_612 z := by
  rw [← C.aux_sym_9410, C.aux_lem_2157 l 0 fun j a b => AuxNs3039.aux_le_lem_5882 h c c' hC j (hy a) (hz b), add_zero]
theorem AuxNs3039.aux_eq_lem_14487 {y z : M.F} (hy : AuxNs5889 h_step_34459 y) (hz : AuxNs5889 h_step_34459 z) :
    C.aux_decl_612 (y ⊞₂ z) = C.aux_decl_612 y ⊞₂ C.aux_decl_612 z := by
  refine (aux_sym_6440.aux_eq_lem_1030 (fun a b => ?_) (by simp only [C.aux_eq_lem_16084, aux_sym_6440.aux_eq_lem_2289, le_refl])).symm
  rw [C.aux_eq_lem_4622, C.aux_eq_lem_4622, C.aux_eq_lem_4622, ← AuxNs3039.aux_eq_lem_3934 h c c' hC (hy a) (hz b)]
  exact (C.auxDef_13070 Unit).monotone (aux_sym_6440.aux_le_lem_6193 y z a b)
end Classes

section Degree
variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.aux_sym_127 = 1) (aux_sym_6589 : matrixDef_298 v) (C : M.AuxNs3039) (l : Fin C.n → ℝ)
include hm

theorem AuxNs3039.aux_le_lem_5209 {V : M.F} (hV : V.aux_sym_181 = 0) : |C.aux_sym_217 l| ≤ aux_sym_2804 (C.aux_sym_76 l V) := by
  have := aux_sym_6440.aux_le_lem_4862 (L := C.aux_sym_8744.Sub Unit) (C.aux_eq_lem_7380.trans hm) (C.aux_sym_76 l V)
  rwa [C.aux_eq_lem_4248, hV, zero_sub, abs_neg] at this

include aux_sym_6589
theorem AuxNs3039.card_eq_lem_145 (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => C.aux_sym_76 l (y i)) β = aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) β - Fintype.card ρ * C.aux_sym_217 l := by
  have h₁ := card_le_lem_114 (C.aux_eq_lem_7380.trans hm) aux_sym_6589 (C.aux_sym_76 l 0) (fun i => C.aux_sym_76 0 (y i)) β
  have h₂ := card_le_lem_114 (C.aux_eq_lem_7380.trans hm) aux_sym_6589 (C.aux_sym_76 (-l) 0) (fun i => C.aux_sym_76 l (y i)) β
  have e : C.aux_sym_217 (-l) = -C.aux_sym_217 l := by simp [AuxNs3039.aux_sym_217]
  simp only [C.aux_eq_lem_12916, add_zero, neg_add_cancel, C.aux_eq_lem_4248, aux_sym_6440.aux_sym_8397, e] at h₁ h₂
  simp only [C.aux_sym_9410] at h₁ h₂
  linarith

variable {η : ℝ} (hη : |C.aux_sym_217 l| ≤ η)
include hη
theorem AuxNs3039.card_le_lem_329 (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => C.aux_sym_76 l (y i)) β ≤ aux_sym_1282 v y β + Fintype.card ρ * η := by
  have h₁ : aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) β ≤ aux_sym_1282 v y β := aux_le_lem_7751 hm aux_sym_6589 C.auxDef_2984 y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.card_eq_lem_145 hm aux_sym_6589]
  linarith
theorem AuxNs3039.card_le_of_nnreal_lem_18 {T : M.F} (hT : T.aux_sym_181 = 0) (aux_sym_2268 : ∀ a, T.aux_decl_3 {a} = 0) (hC : C.AuxNs5559 T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ aux_sym_1282 v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ aux_sym_1282 v (fun i => C.aux_sym_76 l (y i)) β := by
  have h₁ : L ≤ aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (eventually_filter_le_lem_93 hm aux_sym_6589 hT aux_sym_2268 C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.card_eq_lem_145 hm aux_sym_6589]
  linarith
end Degree

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {𝒲 h_step_34459 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure MatrixNnrealCardStruct (𝒲 h_step_34459 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : aux_sym_3844.{u} K
  mass : N.aux_sym_127 = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  aux_sym_2726 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : AuxStruct26.aux_sym_223 𝒱
  closed' : AuxStruct26.aux_sym_223 aux_sym_2726
  indep : N.Indep 𝒱 aux_sym_2726
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, AuxNs5889 𝒲 y → AuxNs5889 𝒱 (G y)
  steps' : ∀ y, AuxNs5889 h_step_34459 y → AuxNs5889 aux_sym_2726 (G' y)
  small : aux_sym_2804 (G (ϱ • T)) ≤ η
  aux_sym_6681 : aux_sym_2804 (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, matrixDef_298 v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, AuxNs5889 𝒲 (y i)) → (∀ i, AuxNs5889 h_step_34459 (y' i)) →
      aux_sym_1282 v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ aux_sym_1282 v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, matrixDef_298 v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, AuxNs5889 𝒲 (y i)) → (∀ i, AuxNs5889 h_step_34459 (y' i)) →
      (∀ (σ : ℝ≥0) i, AuxNs5889 h_step_34459 (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ aux_sym_1282 v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ aux_sym_1282 v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem nonempty_of_nnreal_lem_3 (hm : M.aux_sym_127 = 1) (h : M.Indep 𝒲 h_step_34459) (c : AuxStruct26.aux_sym_223 𝒲) (c' : AuxStruct26.aux_sym_223 h_step_34459) {T T' : M.F}
    (hT : AuxNs5889 𝒲 T) (hT' : AuxNs5889 h_step_34459 T') (m₀ : T.aux_sym_181 = 0) (m₀' : T'.aux_sym_181 = 0) (aux_sym_2268 : ∀ a, T.aux_decl_3 {a} = 0)
    (na' : ∀ a, T'.aux_decl_3 {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (MatrixNnrealCardStruct 𝒲 h_step_34459 T T' ϱ η) := by
  obtain ⟨C, l, hC, hl⟩ := le_of_nnreal_lem_48 T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := le_of_nnreal_lem_48 (C.aux_decl_612 T') ϱ hη
  have aux_sym_10237 := hC.aux_sym_208 c hT
  have hm₁ := C.aux_eq_lem_7380.trans hm
  have h₁ : C.aux_sym_8744.Indep (C.auxDef_8098 h_step_34459) (C.auxDef_4916 𝒲) := Indep.symm (AuxNs3039.aux_lem_27640 h c aux_sym_10237)
  have c₁ := AuxNs3039.aux_lem_28929 c aux_sym_10237
  have c₁' := AuxNs3039.aux_lem_24320 h c c' aux_sym_10237
  have h_step_4358 := hC'.aux_sym_208 c₁' (hT'.aux_decl_612 C)
  have aux_sym_5807 : |C.aux_sym_217 l| ≤ η := (C.aux_le_lem_5209 hm l (by rw [aux_sym_6440.aux_sym_1080, m₀, mul_zero])).trans hl
  have aux_sym_8717 : |C'.aux_sym_217 l'| ≤ η :=
    (C'.aux_le_lem_5209 hm₁ l' (by rw [aux_sym_6440.aux_sym_1080, C.aux_eq_lem_16084, m₀', mul_zero])).trans hl'
  have split : ∀ {y y' : M.F}, AuxNs5889 𝒲 y → AuxNs5889 h_step_34459 y' →
      C'.aux_decl_612 (C.aux_sym_76 l y) ⊞₂ C'.aux_sym_76 l' (C.aux_decl_612 y') = C'.aux_sym_76 l' (C.aux_sym_76 l (y ⊞₂ y')) := fun hy hy' => by
    rw [AuxNs3039.aux_eq_lem_3722 h c c' aux_sym_10237 l hy hy', aux_sym_7494 (C.aux_sym_76 l _),
      AuxNs3039.aux_eq_lem_3722 h₁ c₁' c₁ h_step_4358 l' (hy'.aux_decl_612 C) (hy.aux_sym_76 C l), aux_sym_7494]
  refine ⟨{
    N := C'.aux_sym_8744
    mass := C'.aux_eq_lem_7380.trans hm₁
    𝒱 := C'.auxDef_8098 (C.auxDef_4916 𝒲)
    aux_sym_2726 := C'.auxDef_4916 (C.auxDef_8098 h_step_34459)
    closed := AuxNs3039.aux_lem_24320 h₁ c₁' c₁ h_step_4358
    closed' := AuxNs3039.aux_lem_28929 c₁' h_step_4358
    indep := Indep.symm (AuxNs3039.aux_lem_27640 h₁ c₁' h_step_4358)
    G y := C'.aux_decl_612 (C.aux_sym_76 l y)
    G' y := C'.aux_sym_76 l' (C.aux_decl_612 y)
    steps y hy := (hy.aux_sym_76 C l).aux_decl_612 C'
    steps' y hy := (hy.aux_decl_612 C).aux_sym_76 C' l'
    small := (C'.aux_eq_lem_2609 _).trans_le hl
    aux_sym_6681 := by rwa [C.eq_of_nnreal_lem_438]
    upper := fun aux_sym_6589 y y' β hy hy' => ?_
    lower := fun aux_sym_6589 y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.card_le_lem_329 hm₁ aux_sym_6589 l' aux_sym_8717 (fun i => C.aux_sym_76 l (y i ⊞₂ y' i)) β,
      C.card_le_lem_329 hm aux_sym_6589 l aux_sym_5807 (fun i => y i ⊞₂ y' i) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.card_le_of_nnreal_lem_18 hm₁ aux_sym_6589 l' aux_sym_8717 ((C.aux_eq_lem_16084 T').trans m₀') (fun a => by rw [C.aux_eq_lem_3460, na']) hC' _ β
      fun σ => ?_
    have e : ∀ i, σ • C.aux_decl_612 T' ⊞₂ C.aux_sym_76 l (y i ⊞₂ y' i) = C.aux_sym_76 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) := fun i => by
      rw [AuxNs3039.aux_eq_lem_3722 h c c' aux_sym_10237 l (hy i) (hy' i), AuxNs3039.aux_eq_lem_3722 h c c' aux_sym_10237 l (hy i) (hs σ i),
        AuxNs3039.aux_eq_lem_14487 h c c' aux_sym_10237 (hT'.smul c' σ) (hy' i), C.eq_of_nnreal_lem_438, aux_sym_7494 (C.aux_sym_76 l _),
        aux_sym_7494 (C.aux_sym_76 l _),
        h₁.aux_eq_lem_3409 c₁' c₁ ((hT'.aux_decl_612 C).smul c₁' σ) ((hy' i).aux_decl_612 C) ((hy i).aux_sym_76 C l)]
    simp only [e]
    refine C.card_le_of_nnreal_lem_18 hm aux_sym_6589 l aux_sym_5807 m₀ aux_sym_2268 hC _ β fun τ => ?_
    simp only [fun i => (h.aux_eq_lem_3409 c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ

end aux_sym_3844
end aux_sym_4249
