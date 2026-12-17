import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas1393
import Proofs.Finset.FinsetCardListIff

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877 aux_le_lem_5951)

namespace AuxNs4679

private theorem sum_le_lem_390 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := sum_le_lem_390 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private def aux_sym_2772 {α : Type} : aux_sym_7815 α → List α
  | .atom a => [a]
  | .sup x y => aux_sym_2772 x ++ aux_sym_2772 y
  | .inf x y => aux_sym_2772 x ++ aux_sym_2772 y

private theorem aux_eq_lem_2812 {α : Type} (x : aux_sym_7815 α) : (aux_sym_2772 x).length = aux_decl_877 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp [aux_sym_2772, aux_decl_877, ih, ih']
  | inf x y ih ih' => simp [aux_sym_2772, aux_decl_877, ih, ih']

private theorem aux_mem_lem_181 {α : Type} (q : α → Prop) (x : aux_sym_7815 α) :
    (∀ a ∈ aux_sym_2772 x, q a) → x.AuxNs366 q := by
  induction x with
  | atom a => intro h; exact h a (by simp [aux_sym_2772])
  | sup x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [aux_sym_2772, ha]),
      ih' fun a ha => h a (by simp [aux_sym_2772, ha])⟩
  | inf x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [aux_sym_2772, ha]),
      ih' fun a ha => h a (by simp [aux_sym_2772, ha])⟩

end AuxNs4679

open AuxNs4679 in
theorem aux_lem_6878 : auxDef_7676 := by
  intro A T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have h_step_40041 : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have h_step_39428 : T.k ≤ K.Q := h.k.trans h_step_40041
  have h_step_21135 : T.rules.length ≤ m :=
    calc T.rules.length ≤ (T.rules.map fun r => aux_decl_877 (r.K T.o)).sum :=
          sum_le_lem_390 _ _ fun r _ => aux_le_lem_5951 _
      _ ≤ T.k := h.wf.size
      _ ≤ m := h.k
  have h_step_39986 := (E.AuxStruct286.aux_sym_8572.aux_sym_4681 T s m h).2.1
  set aux_sym_2516 : List T.V := ((E.AuxNs3967.aux_sym_4681 T s).flatMap fun x => (aux_sym_2772 x).map fun i => i.y.1) ++
    T.rules.map fun r => r.z with h_step_18955
  have hlen : aux_sym_2516.length ≤ K.Q := by
    have h1 : ((E.AuxNs3967.aux_sym_4681 T s).flatMap fun x => (aux_sym_2772 x).map fun i => i.y.1).length ≤
        35 * m ^ 3 := by
      rw [List.length_flatMap]
      calc ((E.AuxNs3967.aux_sym_4681 T s).map fun x => ((aux_sym_2772 x).map fun i => i.y.1).length).sum
          = ((E.AuxNs3967.aux_sym_4681 T s).map aux_decl_877).sum := by
            congr 1
            exact List.map_congr_left fun x _ => by rw [List.length_map, aux_eq_lem_2812]
        _ ≤ 35 * m ^ 3 := h_step_39986
    have h2 : m ≤ 65 * m ^ 3 := by
      calc m ≤ m * (m * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
        _ ≤ 65 * (m * (m * m)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 65 * m ^ 3 := by ring
    rw [h_step_18955, List.length_append, List.length_map, hQ]
    omega
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, (hk.1.trans h.k).trans h_step_40041, fun r hr => ?_,
    aux_sym_2516, hlen, fun r hr => ?_, fun x hx => ?_⟩
  ·
    calc Fintype.card (aux_sym_5167.G.aux_sym_788 T.dep) ≤ Fintype.card T.ι * T.n :=
          E.AuxNs3967.card_le_lem_239 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  · exact h_step_21135.trans h_step_40041
  · have h_step_39066 := h.wf.rule r hr
    have hK := h_step_39066.2.1
    unfold aux_sym_5167.AuxNs441.K at hK
    rw [aux_sym_7815.aux_lem_4021] at hK
    have hc : (aux_sym_5167.AuxNs4792.c r.ω r.γ : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k := ((aux_sym_7815.aux_iff_lem_1905 _ _).1 hK.1).1
    have hS : (aux_sym_5167.AuxNs4792.t r.z r.T r.θ : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k := by
      have h1 := h_step_39066.1
      unfold aux_sym_5167.AuxNs441.S at h1
      exact (aux_sym_7815.aux_iff_lem_1905 _ _).1 h1
    simp only [aux_sym_5167.AuxNs4792.AuxNs149] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have h_step_12597 := h_step_39066.2.2 f hf
    have ht : (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ) : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k :=
      (E.AuxNs3967.aux_lem_28000 T h.wf r hr).2 f hf |>.2
    simp only [aux_sym_5167.AuxNs4792.AuxNs149] at ht
    have hN : 0 < s.N := s.aux_sym_2120
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_step_39428
      linarith [hS.2.1, ht.2.2]
    refine ⟨h_step_12597.1, mul_nonneg h_step_12597.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N h_step_12597.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
  · exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · refine aux_mem_lem_181 _ x fun i hi => List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hi⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
