import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem list_sum_le_lem_5 {α : Type} (f : α → ℕ) : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (list_sum_le_lem_5 f h).trans (Nat.le_add_left _ _)

private theorem list_sum_mem_lem {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (h_step_30786 : auxDef_10166) (hAnd : auxDef_6740)
    (aux_sym_6767 : auxDef_5340) {α : Type} (sz : α → ℕ) (c : ℝ) (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.AuxNs6603 (sz x * c) (r x)) → S.AuxNs6603 ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => h_step_30786 S 0 _ (fun _ => True) _ (aux_sym_6767 S _ fun _ _ => trivial) (by simp)
      (fun _ _ _ x hx => absurd hx (by simp))
  | x :: l, h => by
    refine h_step_30786 S _ _ _ _ (hAnd S _ _ _ _ (h x (List.mem_cons.2 (Or.inl rfl)))
      (list_sum_mem_lem S h_step_30786 hAnd aux_sym_6767 sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem aux_lem_12396 : AuxNs5061 := by
  intro aux_sym_8572 h_step_51866 aux_sym_425 aux_sym_9546 aux_sym_8871 A d n ι _ _ K dep τ a hK hS V 𝒲 M h_step_1921 hsum hM h_step_23535
  obtain ⟨-, -, -, -, -, -, -, h_step_30786, hAnd, -, h_step_9502, aux_sym_6767, -, h_step_5368, -⟩ := aux_sym_8572.aux_sym_5317
  have hμ : 0 ≤ K.μ := hK.aux_le_lem_9047
  have h_step_33896 : ∀ x ∈ 𝒲, K.S.AuxNs6603 (aux_decl_877 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, zmodDef_125 ((P : ℕ) ^ n) a.F E (90 * K.π) →
        AuxStruct315.aux_decl_247 (A.red P (x.eval V.val)) (x.eval fun i => a.aux_sym_4865 i.y i.s i.t (i.β * K.sig) P E) ≤
          aux_decl_877 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : aux_decl_877 x ≤ K.Q := (list_sum_le_lem_5 aux_decl_877 hx).trans hsum
    have h_step_256 : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.aux_le_lem_7539 (by norm_num)
    have aux_sym_2965 : aux_decl_877 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h_step_256; omega
    have h_step_33947 := (aux_sym_9546 a hK hS).1 V.val (fun i => a.aux_sym_4865 i.y i.s i.t (i.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3 x
      (aux_sym_7815.AuxNs366.mono (fun i hi => ((aux_sym_8871 a hK hS V).2 i hi).2) (h_step_1921 x hx)) aux_sym_2965
    exact h_step_30786 K.S _ _ _ _ h_step_33947.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have aux_sym_3246 := list_sum_mem_lem K.S h_step_30786 hAnd aux_sym_6767 aux_decl_877 (4 * K.μ) _ 𝒲 h_step_33896
  have hdvd := h_step_5368 K.S M (K.Q * K.J) hM h_step_23535
  have aux_sym_8036 : K.S.AuxNs6603 1 fun P => P ≠ a.q :=
    ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have aux_sym_9871 := (aux_sym_425 K hK a.F a.F a.aux_sym_10777 1 a.aux_sym_662 (fun α => (a.size α).2) (h_step_51866 K dep τ hK hS).card.2.2).1
  obtain ⟨P, h_step_42658, ⟨⟨h_step_17390, h_step_31127⟩, h_step_8840⟩, E, hE⟩ :=
    h_step_9502 K.S _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ aux_sym_3246 hdvd) aux_sym_8036) aux_sym_9871) (hK.card_lt_lem_9 (by
      have h1 : ((𝒲.map aux_decl_877).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have h2 : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.aux_le_lem_42 (i := 1) (j := 20) (by norm_num)) hK.aux_lt_lem_956.le
        rw [pow_one] at this
        exact this.trans hK.aux_le_lem_5942
      have h3 : 1 ≤ K.μ := hK.aux_le_lem_3133
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.aux_le_lem_2126 (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.aux_le_lem_3416]) hμ
      linarith))
  refine ⟨P, h_step_42658, h_step_8840, h_step_31127.1, E, hE.1, fun x hx => ?_⟩
  have hd := (h_step_17390 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [hK.aux_sym_10912.1])⟩
  have aux_sym_6589 : AuxStruct315.val (A.red P (x.eval V.val)) = AuxStruct315.val (x.eval V.val) := A.aux_sym_9838 P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.aux_lt_lem_883 4) (hK.aux_le_lem_42 (by norm_num))
  rw [← aux_sym_6589]
  refine (AuxStruct315.aux_le_lem_3476 _ _).trans (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end aux_sym_5167.E.AuxStruct286
