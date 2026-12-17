module
public import Proofs.Measure.MeasurableMeasureIntegrableEq33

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

private theorem nnreal_eq_zero_lem_9 (y : M.F) : (0 : ℝ≥0) • y = 0 := by
  rw [aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_eq_lem_4879, aux_sym_6440.aux_eq_lem_274]

theorem AuxNs5889.aux_sym_256 (c : AuxStruct26.aux_sym_223 𝒲) : AuxNs5889 𝒲 0 := fun a => by
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs
  exacts [c.aux_lem_533 Unit, c.bot Unit]
theorem AuxNs5889.smul (c : AuxStruct26.aux_sym_223 𝒲) {y : M.F} (hy : AuxNs5889 𝒲 y) (t : ℝ≥0) : AuxNs5889 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [nnreal_eq_zero_lem_9]
    exact AuxNs5889.aux_sym_256 c
  · intro a
    rw [aux_sym_6440.aux_sym_10291 ht]
    exact hy _
theorem AuxNs5889.aux_sym_76 (C : M.AuxNs3039) (c : Fin C.n → ℝ) {y : M.F} (hy : AuxNs5889 𝒲 y) :
    AuxNs5889 (C.auxDef_4916 𝒲) (C.aux_sym_76 c y) :=
  fun a => ⟨_, fun _ => hy _, C.aux_lem_28541 c y a⟩
theorem AuxNs5889.aux_decl_612 (C : M.AuxNs3039) {y : M.F} (hy : AuxNs5889 𝒲 y) : AuxNs5889 (C.auxDef_8098 𝒲) (C.aux_decl_612 y) :=
  fun a => ⟨_, hy a, C.aux_eq_lem_4622 y a⟩

def AuxNs3039.AuxNs5559 (C : M.AuxNs3039) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem AuxNs3039.AuxNs5559.aux_sym_208 {C : M.AuxNs3039} {z : M.F} (hC : C.AuxNs5559 z) (c : AuxStruct26.aux_sym_223 𝒲) (hz : AuxNs5889 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.aux_lem_533 Unit, c.bot Unit, hz a]
theorem le_of_nnreal_lem_48 (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.AuxNs3039) (c : Fin C.n → ℝ), C.AuxNs5559 T ∧ aux_sym_2804 (C.aux_sym_76 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hn⟩ := aux_le_lem_4382 (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hn⟩
  rcases hC j with e | e | ⟨a, e⟩
  · exact .inl e
  · exact .inr (.inl e)
  rcases eq_or_ne ϱ 0 with rfl | h_step_2350
  · rw [e, nnreal_eq_zero_lem_9, aux_sym_6440.aux_sym_8603]
    split_ifs
    exacts [.inl rfl, .inr (.inl rfl)]
  · exact .inr (.inr ⟨a / ϱ, by rw [e, aux_sym_6440.aux_sym_10291 h_step_2350]⟩)

variable (h : M.Indep 𝒲 h_step_34459) (c : AuxStruct26.aux_sym_223 𝒲) (c' : AuxStruct26.aux_sym_223 h_step_34459)
include h c c'
theorem Indep.aux_eq_lem_3409 {x y z : M.F} (hx : AuxNs5889 𝒲 x) (hy : AuxNs5889 𝒲 y) (hz : AuxNs5889 h_step_34459 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine aux_sym_6440.eq_of_finset_lem_225 fun s d t => le_of_eq ?_
  suffices key : (s.sup fun a => x.step a ⊓ y.step (d - a)) ∈ 𝒲 Unit ∧
      (s.sup fun a => x.step a ⊓ y.step (d - a)) ⊓ z.step t = s.sup fun a => x.step a ⊓ y.step (d - a) ⊓ z.step t from
    key.2
  induction s using Finset.induction_on with
  | empty => exact ⟨c.bot Unit, by simp⟩
  | insert b s _ ih =>
    have hb := c.inf _ (hx b) _ (hy (d - b))
    have e := h.aux_eq_lem_13622 c c' hb ih.1 (hz t)
    simp only [AuxStruct26.Sub.aux_eq_lem_16223] at e
    simp only [Finset.sup_insert]
    exact ⟨c.sup _ hb _ ih.1, by rw [e, ih.2]⟩

variable {C : M.AuxNs3039} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem AuxNs3039.aux_eq_lem_3722 (l : Fin C.n → ℝ) {y z : M.F} (hy : AuxNs5889 𝒲 y) (hz : AuxNs5889 h_step_34459 z) :
    C.aux_sym_76 l (y ⊞₂ z) = C.aux_sym_76 l y ⊞₂ C.aux_decl_612 z := by
  have e := C.aux_lem_2157 l 0 fun j a b => AuxNs3039.aux_le_lem_5882 h c c' hC j (hy a) (hz b)
  rw [add_zero, AuxNs3039.aux_sym_9410] at e
  exact e.symm
theorem AuxNs3039.aux_eq_lem_14487 {y z : M.F} (hy : AuxNs5889 h_step_34459 y) (hz : AuxNs5889 h_step_34459 z) :
    C.aux_decl_612 (y ⊞₂ z) = C.aux_decl_612 y ⊞₂ C.aux_decl_612 z := by
  refine (aux_sym_6440.aux_eq_lem_1030 (fun a b => ?_) ?_).symm
  · rw [AuxNs3039.aux_eq_lem_4622, AuxNs3039.aux_eq_lem_4622, AuxNs3039.aux_eq_lem_4622,
      ← AuxNs3039.aux_eq_lem_3934 h c c' hC (hy a) (hz b)]
    exact (C.auxDef_13070 Unit).mono (aux_sym_6440.aux_le_lem_6193 y z a b)
  · rw [AuxNs3039.aux_eq_lem_16084, AuxNs3039.aux_eq_lem_16084, AuxNs3039.aux_eq_lem_16084, aux_sym_6440.aux_eq_lem_2289]
end Classes

section Degree
variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.aux_sym_127 = 1) (aux_sym_6589 : matrixDef_298 v) (C : M.AuxNs3039) (l : Fin C.n → ℝ)
include hm

theorem AuxNs3039.aux_le_lem_5209 {V : M.F} (hV : V.aux_sym_181 = 0) : |C.aux_sym_217 l| ≤ aux_sym_2804 (C.aux_sym_76 l V) := by
  have e := aux_sym_6440.aux_le_lem_4862 (L := C.aux_sym_8744.Sub Unit) (C.aux_eq_lem_7380.trans hm) (C.aux_sym_76 l V)
  rwa [C.aux_eq_lem_4248, hV, zero_sub, abs_neg] at e

include aux_sym_6589
theorem AuxNs3039.card_eq_lem_145 (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => C.aux_sym_76 l (y i)) β = aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) β - Fintype.card ρ * C.aux_sym_217 l := by
  have hg : C.aux_sym_8744.aux_sym_127 = 1 := C.aux_eq_lem_7380.trans hm
  have e₁ : ∀ i, C.aux_sym_76 l 0 ⊞₂ C.aux_decl_612 (y i) = C.aux_sym_76 l (y i) := fun i => by
    rw [← C.aux_sym_9410, C.aux_eq_lem_12916, add_zero]
  have e₂ : ∀ i, C.aux_sym_76 (-l) 0 ⊞₂ C.aux_sym_76 l (y i) = C.aux_decl_612 (y i) := fun i => by
    rw [C.aux_eq_lem_12916, neg_add_cancel, C.aux_sym_9410]
  have m₁ : (C.aux_sym_76 l 0).aux_sym_181 = -C.aux_sym_217 l := by rw [C.aux_eq_lem_4248, aux_sym_6440.aux_sym_8397, zero_sub]
  have m₂ : (C.aux_sym_76 (-l) 0).aux_sym_181 = C.aux_sym_217 l := by
    rw [C.aux_eq_lem_4248, aux_sym_6440.aux_sym_8397, zero_sub, AuxNs3039.aux_sym_217, AuxNs3039.aux_sym_217]
    simp [Finset.sum_neg_distrib]
  have u₁ := card_le_lem_114 hg aux_sym_6589 (C.aux_sym_76 l 0) (fun i => C.aux_decl_612 (y i)) β
  have aux_sym_2424 := card_le_lem_114 hg aux_sym_6589 (C.aux_sym_76 (-l) 0) (fun i => C.aux_sym_76 l (y i)) β
  simp only [e₁, e₂, m₁, m₂] at u₁ aux_sym_2424
  linarith

variable {η : ℝ} (hη : |C.aux_sym_217 l| ≤ η)
include hη
theorem AuxNs3039.card_le_lem_329 (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => C.aux_sym_76 l (y i)) β ≤ aux_sym_1282 v y β + Fintype.card ρ * η := by
  rw [AuxNs3039.card_eq_lem_145 hm aux_sym_6589 C l y β]
  have e₁ : aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) β ≤ aux_sym_1282 v y β := aux_le_lem_7751 hm aux_sym_6589 C.aux_sym_10573 y β
  have e₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [mul_neg] at e₂
  linarith
theorem AuxNs3039.card_le_of_nnreal_lem_18 {T : M.F} (hT : T.aux_sym_181 = 0) (aux_sym_2268 : ∀ a, T.aux_decl_3 {a} = 0) (hC : C.AuxNs5559 T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ aux_sym_1282 v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ aux_sym_1282 v (fun i => C.aux_sym_76 l (y i)) β := by
  have e₁ : L ≤ aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) β := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨τ, hτ⟩ := (eventually_filter_le_lem_93 hm aux_sym_6589 hT aux_sym_2268 C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have e₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [AuxNs3039.card_eq_lem_145 hm aux_sym_6589 C l y β]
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
  obtain ⟨C, l, hC, hn⟩ := le_of_nnreal_lem_48 T ϱ hη
  have h_step_29593 := hC.aux_sym_208 c hT
  have hg : C.aux_sym_8744.aux_sym_127 = 1 := C.aux_eq_lem_7380.trans hm
  have cc := AuxNs3039.aux_lem_28929 c h_step_29593
  have cg := AuxNs3039.aux_lem_24320 h c c' h_step_29593
  have aux_sym_8999 : C.aux_sym_8744.Indep (C.auxDef_4916 𝒲) (C.auxDef_8098 h_step_34459) := AuxNs3039.aux_lem_27640 h c h_step_29593
  have hi : C.aux_sym_8744.Indep (C.auxDef_8098 h_step_34459) (C.auxDef_4916 𝒲) := aux_sym_8999.symm
  have hl : |C.aux_sym_217 l| ≤ η :=
    (AuxNs3039.aux_le_lem_5209 hm C l (by rw [aux_sym_6440.aux_sym_1080, m₀, mul_zero])).trans hn
  obtain ⟨D, l', hD, hn'⟩ := le_of_nnreal_lem_48 (C.aux_decl_612 T') ϱ hη
  have h_step_10580 := hD.aux_sym_208 cg (hT'.aux_decl_612 C)
  have hl' : |D.aux_sym_217 l'| ≤ η :=
    (AuxNs3039.aux_le_lem_5209 hg D l' (by rw [aux_sym_6440.aux_sym_1080, AuxNs3039.aux_eq_lem_16084, m₀', mul_zero])).trans hn'
  have hf : ∀ {y y' : M.F}, AuxNs5889 𝒲 y → AuxNs5889 h_step_34459 y' →
      D.aux_decl_612 (C.aux_sym_76 l y) ⊞₂ D.aux_sym_76 l' (C.aux_decl_612 y') = D.aux_sym_76 l' (C.aux_sym_76 l (y ⊞₂ y')) := fun hy hy' => by
    rw [AuxNs3039.aux_eq_lem_3722 h c c' h_step_29593 l hy hy', aux_sym_7494 (C.aux_sym_76 l _),
      AuxNs3039.aux_eq_lem_3722 hi cg cc h_step_10580 l' (hy'.aux_decl_612 C) (hy.aux_sym_76 C l), aux_sym_7494]
  have hj : D.aux_sym_8744.Indep (D.auxDef_4916 (C.auxDef_8098 h_step_34459)) (D.auxDef_8098 (C.auxDef_4916 𝒲)) := AuxNs3039.aux_lem_27640 hi cg h_step_10580
  refine ⟨⟨D.aux_sym_8744, (AuxNs3039.aux_eq_lem_7380 D).trans hg, D.auxDef_8098 (C.auxDef_4916 𝒲), D.auxDef_4916 (C.auxDef_8098 h_step_34459),
    AuxNs3039.aux_lem_24320 hi cg cc h_step_10580, AuxNs3039.aux_lem_28929 cg h_step_10580, hj.symm,
    fun y => D.aux_decl_612 (C.aux_sym_76 l y), fun y => D.aux_sym_76 l' (C.aux_decl_612 y), fun y hy => (hy.aux_sym_76 C l).aux_decl_612 D,
    fun y hy => (hy.aux_decl_612 C).aux_sym_76 D l', (AuxNs3039.aux_eq_lem_2609 D _).trans_le hn, ?_, ?_, ?_⟩⟩
  · show aux_sym_2804 (D.aux_sym_76 l' (C.aux_decl_612 (ϱ • T'))) ≤ η
    rwa [AuxNs3039.eq_of_nnreal_lem_438]
  · intro ρ κ _ _ _ v aux_sym_6589 y y' β hy hy'
    show aux_sym_1282 v (fun i => D.aux_decl_612 (C.aux_sym_76 l (y i)) ⊞₂ D.aux_sym_76 l' (C.aux_decl_612 (y' i))) β ≤ _
    simp only [hf (hy _) (hy' _)]
    have e₁ := AuxNs3039.card_le_lem_329 hg aux_sym_6589 D l' hl' (fun i => C.aux_sym_76 l (y i ⊞₂ y' i)) β
    have e₂ := AuxNs3039.card_le_lem_329 hm aux_sym_6589 C l hl (fun i => y i ⊞₂ y' i) β
    linarith
  · intro ρ κ _ _ _ v aux_sym_6589 y y' β hy hy' hσ L hL
    show L - _ ≤ aux_sym_1282 v (fun i => D.aux_decl_612 (C.aux_sym_76 l (y i)) ⊞₂ D.aux_sym_76 l' (C.aux_decl_612 (y' i))) β
    simp only [hf (hy _) (hy' _)]
    have s₁ : ∀ σ : ℝ≥0, L - Fintype.card ρ * η ≤
        aux_sym_1282 v (fun i => σ • C.aux_decl_612 T' ⊞₂ C.aux_sym_76 l (y i ⊞₂ y' i)) β := fun σ => by
      have hw : ∀ i, σ • C.aux_decl_612 T' ⊞₂ C.aux_sym_76 l (y i ⊞₂ y' i) = C.aux_sym_76 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) :=
          fun i => by
        rw [AuxNs3039.aux_eq_lem_3722 h c c' h_step_29593 l (hy i) (hy' i),
          AuxNs3039.aux_eq_lem_3722 h c c' h_step_29593 l (hy i) (hσ σ i),
          AuxNs3039.aux_eq_lem_14487 h c c' h_step_29593 (hT'.smul c' σ) (hy' i), AuxNs3039.eq_of_nnreal_lem_438,
          aux_sym_7494 (C.aux_sym_76 l (y i)),
          ← hi.aux_eq_lem_3409 cg cc ((hT'.aux_decl_612 C).smul cg σ) ((hy' i).aux_decl_612 C) ((hy i).aux_sym_76 C l),
          aux_sym_7494 (C.aux_sym_76 l (y i))]
      simp only [hw]
      refine AuxNs3039.card_le_of_nnreal_lem_18 hm aux_sym_6589 C l hl m₀ aux_sym_2268 hC _ β fun τ => ?_
      have e : ∀ i, τ • T ⊞₂ (y i ⊞₂ (σ • T' ⊞₂ y' i)) = τ • T ⊞₂ y i ⊞₂ (σ • T' ⊞₂ y' i) :=
        fun i => (h.aux_eq_lem_3409 c c' (hT.smul c τ) (hy i) (hσ σ i)).symm
      simp only [e]
      exact hL τ σ
    have e₁ := AuxNs3039.card_le_of_nnreal_lem_18 hg aux_sym_6589 D l' hl' (by rw [AuxNs3039.aux_eq_lem_16084, m₀'])
      (fun a => by rw [AuxNs3039.aux_eq_lem_3460, na']) hD (fun i => C.aux_sym_76 l (y i ⊞₂ y' i)) β s₁
    linarith

end aux_sym_3844
end aux_sym_4249
