import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877 aux_le_lem_5951)

namespace AuxNs97
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : AuxNs97 K dep τ}

theorem aux_lem_19385 (ops : nnrealDef_203) (hN : K.AuxNs2514) (hS : AuxNs38 K dep τ) {T : A.M.Sub Unit} {U : auxDef_1434 A n (AuxStruct196 dep)}
    {ϱ h_step_25787 : ℝ} {c c' : ℕ} (h : a.AuxNs915 T U ϱ c) (h_step_2350 : ϱ ≤ h_step_25787) (hc : c ≤ c') : a.AuxNs915 T U h_step_25787 c' :=
  (ops a hN hS T T U U ϱ h_step_25787 c c' h).1 h_step_2350 hc

theorem eval_lem_33 (ops : nnrealDef_203) (hN : K.AuxNs2514) (hS : AuxNs38 K dep τ) {α : Type} (f : α → A.M.Sub Unit)
    (U : α → auxDef_1434 A n (AuxStruct196 dep)) (ϱ : ℝ) (c : ℕ) (x : aux_sym_7815 α) (hx : x.AuxNs366 fun i => a.AuxNs915 (f i) (U i) ϱ c)
    (hc : aux_decl_877 x * (c + 1) ≤ K.Q ^ 9) :
    a.AuxNs915 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (aux_decl_877 x * ϱ + ((aux_decl_877 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (aux_decl_877 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact aux_lem_19385 ops hN hS hx (by simp [aux_decl_877]) (by simp [aux_decl_877])
  | sup x y ihx ihy =>
    have hw : aux_decl_877 (aux_sym_7815.sup x y) = aux_decl_877 x + aux_decl_877 y := rfl
    have hpx : 0 < aux_decl_877 x * (c + 1) := Nat.mul_pos (aux_le_lem_5951 x) c.succ_pos
    have hpy : 0 < aux_decl_877 y * (c + 1) := Nat.mul_pos (aux_le_lem_5951 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine aux_lem_19385 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : aux_decl_877 (aux_sym_7815.inf x y) = aux_decl_877 x + aux_decl_877 y := rfl
    have hpx : 0 < aux_decl_877 x * (c + 1) := Nat.mul_pos (aux_le_lem_5951 x) c.succ_pos
    have hpy : 0 < aux_decl_877 y * (c + 1) := Nat.mul_pos (aux_le_lem_5951 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine aux_lem_19385 ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem aux_le_lem_8230 (aux_sym_8572 : AuxStruct244) (hR : nnrealDef_206) (hF : cardDef_74) (ops : nnrealDef_203) (hN : K.AuxNs2514)
    (hS : AuxNs38 K dep τ) {T T' : A.M.Sub Unit} {U : auxDef_1434 A n (AuxStruct196 dep)} {ϱ h_step_25787 : ℝ} {c c' : ℕ}
    (hT : a.AuxNs915 T U ϱ c) (hT' : a.AuxNs915 T' U h_step_25787 c') (hcc : c + c' ≤ K.Q ^ 9) :
    AuxStruct315.aux_decl_247 T T' ≤ 2 * (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ h_step_25787 c c' hT).2 hT' hcc
  obtain ⟨-, -, B₁, hB₁, h₁⟩ := hsup
  obtain ⟨-, -, B₂, hB₂, h₂⟩ := hinf
  obtain ⟨B₃, h_step_1611, h₃⟩ :=
    (hF K hN a.F a.F a.aux_sym_10777 1 a.aux_sym_662 (fun α => (a.size α).2) (hR K dep τ hN hS).card.2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ := aux_sym_8572.var
  have hμ : 0 ≤ K.μ := hN.aux_sym_5341.1.trans hN.aux_sym_5341.2.1
  have h_step_10915 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h_step_40367 := hN.aux_le_lem_7539 (i := 9) (j := 60) (by norm_num)
    have h1 := hN.aux_le_lem_971 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, h_step_42658, h_step_55255⟩ : ∃ P ∈ K.S.W, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    have hsub : K.S.W.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card fun P hP => aux_sym_8036 P hP
    have hu₁ := Finset.card_union_le (B₁ ∪ B₂) B₃
    have hu₂ := Finset.card_union_le B₁ B₂
    have hcard : (K.S.W.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (by omega : K.S.W.card ≤ B₁.card + B₂.card + B₃.card)
    have hm := mul_le_mul_of_nonneg_right h_step_10915 hμ
    linarith [hN.aux_sym_7415]
  have hP₁ := h₁ P h_step_42658 fun h => h_step_55255 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hP₂ := h₂ P h_step_42658 fun h => h_step_55255 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨E, hE⟩ := h₃ P h_step_42658 fun h => h_step_55255 (Finset.mem_union_right _ h)
  have h_step_42058 := hmono ((P : ℕ) ^ n) a.F E (10 * K.π) (90 * K.π) hE (by linarith [hN.aux_sym_10912.1])
  have hd₁ := hP₁.2 E h_step_42058
  have hd₂ := hP₂.2 E h_step_42058
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := AuxStruct315.aux_le_lem_3476 (A.red P (T ⊔ T')) (U P E)
  have v₂ := AuxStruct315.aux_le_lem_3476 (A.red P (T ⊓ T')) (U P E)
  have r₁ : AuxStruct315.val (A.red P (T ⊔ T')) = AuxStruct315.val (T ⊔ T') := A.aux_sym_9838 P _
  have r₂ : AuxStruct315.val (A.red P (T ⊓ T')) = AuxStruct315.val (T ⊓ T') := A.aux_sym_9838 P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  show AuxStruct315.val (T ⊔ T') - AuxStruct315.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end AuxNs97

theorem aux_lem_13190 : auxDef_13725 := by
  intro aux_sym_8572 hR hF ops A d n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ h_step_25787 c c' hT hT' hcc =>
    AuxNs97.aux_le_lem_8230 aux_sym_8572 hR hF ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine AuxNs97.aux_lem_19385 ops hN hS (AuxNs97.eval_lem_33 ops hN hS f U ϱ c x hx hc) ?_ (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ aux_decl_877 x := by exact_mod_cast aux_le_lem_5951 x
  nlinarith

end aux_sym_5167.E.AuxStruct286
