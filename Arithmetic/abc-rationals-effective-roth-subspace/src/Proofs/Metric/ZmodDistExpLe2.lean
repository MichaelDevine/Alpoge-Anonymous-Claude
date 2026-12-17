import Proofs.General.TraceLogNnrealEq
import Proofs.Metric.DistNnrealFinsetLe8
import Proofs.Metric.DistLogNnrealEq4
import Proofs.Finset.ExpNnrealFinsetEq2
import Proofs.Metric.DistExpNnreal
import Proofs.Finset.NnrealFinsetCardLe16
import Proofs.Finset.TraceLogEnnrealLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem aux_le_lem_2513 (A : aux_sym_279) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ AuxStruct315.rel S T ∧ AuxStruct315.rel S T ≤ 1 :=
  ⟨sub_nonneg.2 (AuxStruct315.strict.monotone inf_le_left),
    (sub_le_self _ (aux_sym_6440.aux_sym_10201 _)).trans ((aux_sym_6440.aux_sym_630 _).trans_eq (A.pl q).aux_sym_1852)⟩

private theorem aux_le_lem_2336 (A : aux_sym_279) (q : Nat.Primes) (T : A.M.Sub Unit) :
    aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ 1 := by
  have hm := (A.pl q).aux_sym_1852
  have hsq : aux_sym_2804 (aux_sym_6440.aux_sym_294 T) ^ 2 ≤ 1 :=
    (aux_sym_6440.aux_eq_lem_10643 T).trans_le ((aux_sym_6440.aux_sym_630 T).trans_eq hm)
  exact (aux_sym_6440.aux_le_lem_2853 hm (aux_sym_6440.aux_sym_294 T)).trans ((sq_le_one_iff₀ (aux_sym_6881 _)).1 hsq)

namespace AuxNs97.AuxNs117
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : AuxNs97 K dep τ}
  (V : a.AuxNs117)

private theorem aux_le_lem_3970 (h : K.AuxNs6394) :
    4 + 2 * (K.auxDef_10380 3 * K.J) + 2 * (K.auxDef_10380 10 * K.J) + K.auxDef_10380 10 * K.J +
      K.J * (2 * K.auxDef_10380 60 + 1 + 2 * K.auxDef_10380 10) + 2 * K.auxDef_10380 4 * K.J ≤
        K.auxDef_10380 2 * K.J := by
  have aux_sym_5952 := h.aux_le_lem_4201
  have h_step_14821 := h.aux_le_lem_8925 (i := 60) le_rfl
  have h₁ := h.aux_le_lem_731 (i := 2) (j := 3) (by norm_num)
  have h₂ := h.aux_le_lem_731 (i := 3) (j := 4) (by norm_num)
  have h₃ := h.aux_le_lem_731 (i := 4) (j := 10) (by norm_num)
  have h₄ := h.aux_le_lem_731 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.auxDef_10380 3 + 2 * K.auxDef_10380 4 + 5 * K.auxDef_10380 10 + 7 * K.auxDef_10380 60 ≤
      K.auxDef_10380 2 := by
    linarith [h.aux_lt_lem_1327 60]
  nlinarith [mul_le_mul_of_nonneg_right hsum (zero_le_one.trans aux_sym_5952),
    mul_nonneg (sub_nonneg.2 h_step_14821) (zero_le_one.trans aux_sym_5952)]

theorem aux_le_lem_4832 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (z : ι → ℤ) (ω : ι → ℝ≥0)
    (γ : ℝ) (x x' : aux_sym_7815 (G.AuxNs470 dep (ι → ℤ))) (hz : a.AuxNs331 z) (h_step_2240 : a.distLogNnrealDef_6 ω)
    (hω : ∀ l, ω l ≤ 1) (h_step_41287 : ∀ l, ω l ≠ τ l → z l = 0) (hx : x.AuxNs366 a.auxDef_10619)
    (hx' : x'.AuxNs366 a.auxDef_10619) (hw : aux_decl_877 x + aux_decl_877 x' ≤ K.Q)
    (h_step_4763 : ∀ β, x.eval V.auxDef_2123 ≤ V.auxDef_2123 ⟨0, 0, Pi.single β 1, 0⟩)
    (h_step_31735 : (x.eval V.auxDef_2123 ⊔ x'.eval V.auxDef_2123) ⊓
      V.auxDef_2123 ⟨0, 0, fun β => ω (G.aux_sym_788.aux_sym_73 β), γ⟩ ≤ x'.eval V.auxDef_2123) :
    AuxNs4466.logDef_102 A a.q (x.eval V.auxDef_2123) (x'.eval V.auxDef_2123) ≤
      γ * K.auxDef_5095 * K.J * AuxStruct315.rel (x.eval V.auxDef_2123) (x'.eval V.auxDef_2123) -
        a.auxDef_9464 z (x.eval V.auxDef_2123) - a.auxDef_9464 0 (x'.eval V.auxDef_2123) +
        K.auxDef_10380 2 * K.J := by
  obtain ⟨p, h_step_38339, h_step_28173, h_step_46090⟩ := h_step_2240
  set S := x.eval V.auxDef_2123
  set T := x'.eval V.auxDef_2123
  set c : aux_sym_788 dep → ℝ≥0 := fun β => ω (G.aux_sym_788.aux_sym_73 β)
  have aux_sym_5952 : 0 ≤ K.J := h.aux_lt_lem_956.le
  have hc : ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := V.dist_le_of_nnreal_lem_34 h hs c hc
  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1
  set y := V.rep 0 c
  have hS : A.AuxNs457 S := (V.eval_lem_12 h hs x hx (le_of_add_le_left hw)).1
  have hT : A.AuxNs457 T := (V.eval_lem_12 h hs x' hx' (le_of_add_le_right hw)).1
  have aux_sym_8976 : ∀ U, AuxNs4466.auxDef_9464 d a.q a.Λ U + K.J * aux_sym_6129 (aux_sym_6440.aux_sym_294 U).aux_sym_2728 y.aux_sym_2728 - K.auxDef_10380
      10 * K.J ≤
      AuxNs4466.auxDef_9464 d a.q p U := by
    intro U
    have h_step_45986 := (h_step_28173 _ (hrep.mono h (h.aux_le_lem_2386 (by norm_num)) (by norm_num)
      (h.aux_le_lem_542 10))).2 (aux_sym_6440.aux_sym_294 U)
    have hΛ := (AuxNs4466.aux_lem_27171.aux_sym_5842 A d a.q a.Λ a.aux_sym_10069).1 U 1
    have hp := (AuxNs4466.aux_lem_27171.aux_sym_5842 A d a.q p h_step_38339).1 U 1
    simp only [AuxNs4466.logDef_98, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (aux_le_lem_2336 A a.q U)
      (mul_nonneg (h.aux_lt_lem_1327 10).le aux_sym_5952)
    linarith
  have aux_sym_10764 : ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      AuxNs4466.auxDef_9464 d a.q p U ≤ K.J * aux_sym_6129 (aux_sym_6440.aux_sym_294 U).aux_sym_2728 y.aux_sym_2728 + K.auxDef_10380 3 * K.J := by
    rintro U (rfl | rfl)
    · exact V.eval_le_of_nnreal_lem h hs ω p (x ⊔ x') hω h_step_38339 h_step_28173 ⟨hx, hx'⟩ hw
    · exact V.eval_le_of_nnreal_lem h hs ω p (x ⊓ x') hω h_step_38339 h_step_28173 ⟨hx, hx'⟩ hw
  have hgy : dist (a.move z • y) y ≤ 2 * K.auxDef_10380 60 + 1 := by
    have h_step_35000 := (hrep.smul h (a.move z) a.aux_sym_662.1).aux_lem_20695 h (a.aux_sym_3615 z hz)
    have hframe : K.AuxNs6121 a.frame (G.wt dep 0 c) (a.move z • y) (K.auxDef_10380 60) 99 1 := by
      have := (AuxNs3387.iff_of_nnreal_lem_3 (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.auxDef_10380 60) 99 1 fun β => Or.inl zero_le).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have aux_sym_9871 := (AuxNs3387.of_card_lem_104 h (Z' := a.frame) 1 a.aux_sym_662 (fun α => (a.size α).2)
      (card_le_lem_233 h hs).2.2).2.1
    have hQ : 1 + 1 ≤ K.Q ^ 59 := by
      have := h.aux_le_lem_8804 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero] at this
      omega
    have hd := hframe.dist_eq_zero_of_nnreal_lem_4 h aux_sym_9871 hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have h_step_42582 : (S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e : V.auxDef_2123 ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [auxDef_2123, a.aux_sym_10017]
      exact A.act.one Unit _
    rw [← e]
    exact h_step_31735
  have hIB := aux_sym_4781.AuxStruct286.aux_le_lem_4832 d hS hT h_step_38339 aux_sym_5952 h_step_42582 (hsub _ h_step_4763) aux_sym_10764 aux_sym_8976
    (h_step_46090 z hz h_step_41287)
  obtain ⟨hr0, hr1⟩ := aux_le_lem_2513 A a.q S T
  have h_step_20187 : a.auxDef_9464 0 T = AuxNs4466.auxDef_9464 d a.q a.Λ T :=
      by simp [auxDef_9464, a.aux_sym_10017]
  have h_step_37133 : a.auxDef_9464 z S = AuxNs4466.auxDef_9464 d a.q (a.move z • a.Λ) S := rfl
  have h_step_21305 := (V.fld_888 0 c γ).2
  have hA : K.J * (V.level 0 c γ : ℝ) * AuxStruct315.rel S T ≤
      γ * K.auxDef_5095 * K.J * AuxStruct315.rel S T + 2 * K.auxDef_10380 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_21305 aux_sym_5952) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg zero_le_two (h.aux_lt_lem_1327 4).le) aux_sym_5952) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) aux_sym_5952
  rw [h_step_20187, h_step_37133]
  linarith [aux_le_lem_3970 h, hIB]

private theorem list_sum_mem_lem (S : AuxNs2854 d n) {α : Type} (sz : α → ℕ) (c : ℝ)
    (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.AuxNs6862 (sz x * c) (r x)) →
      S.AuxNs6862 ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, aux_sym_3246, -⟩ := aux_lem_15950
  intro l
  induction l with
  | nil =>
    intro _
    refine hmono S 0 _ _ _ (aux_sym_3246 S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine hmono S _ _ _ _ (hand S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P - ⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]

theorem zmod_eval_le_of_exp_lem (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    (𝒲 : List (aux_sym_7815 (G.AuxNs470 dep (ι → ℤ)))) (M : ℤ) (aux_sym_3246 : ∀ x ∈ 𝒲, x.AuxNs366 a.auxDef_10619)
    (hw : (𝒲.map aux_decl_877).sum ≤ K.Q) (hM : M ≠ 0) (h_step_35219 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.aux_sym_5528, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : AuxStruct196 dep → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |AuxStruct315.val (x.eval V.auxDef_2123) -
          AuxStruct315.val (x.eval fun i => a.nnrealDef_164 i.y i.s i.t (i.β * K.auxDef_5095) P E)| ≤
            aux_decl_877 x * (6 / (K.Q : ℝ) ^ 4) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := aux_lem_15950
  have hμ : 0 ≤ K.μ := h.aux_le_lem_9047
  have h_step_33896 : ∀ x ∈ 𝒲, K.level.AuxNs6862 (aux_decl_877 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, AuxNs2068 ((P : ℕ) ^ n) a.frame E (90 * K.π) →
        AuxStruct315.aux_decl_247 (A.red P (x.eval V.auxDef_2123))
          (x.eval fun i => a.nnrealDef_164 i.y i.s i.t (i.β * K.auxDef_5095) P E) ≤
            aux_decl_877 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : aux_decl_877 x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have h_step_256 := h.aux_le_lem_8804 (i := 1) (j := 9) (by norm_num)
    have aux_sym_2965 : aux_decl_877 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h_step_256; omega
    have aux_sym_6778 := AuxNs97.AuxNs1308.eval h hs V.auxDef_2123
      (fun i => a.nnrealDef_164 i.y i.s i.t (i.β * K.auxDef_5095)) (5 / (K.Q : ℝ) ^ 4) 3 x
      ((aux_sym_3246 x hx).mono fun i hi => (V.aux_lem_13113 h hs i hi).2) aux_sym_2965
    exact hmono K.level _ _ _ _ aux_sym_6778.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have aux_sym_9871 := (AuxNs3387.of_card_lem_104 h (Z' := a.frame) 1 a.aux_sym_662 (fun α => (a.size α).2)
    (card_le_lem_233 h hs).2.2).1
  have aux_sym_8036 : K.level.AuxNs6862 1
      fun P => P ≠ a.q := ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard : ((𝒲.map aux_decl_877).sum : ℝ) * (4 * K.μ) + 2 * (K.Q * K.J) + 1 + 0 <
      K.level.aux_sym_5528.card := by
    refine h.card_lt_lem_20 ?_
    have h₁ : ((𝒲.map aux_decl_877).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ : (K.Q : ℝ) * K.J ≤ K.μ := by
      have := mul_le_mul_of_nonneg_right (h.aux_le_lem_3917 (i := 1) (j := 20) (by norm_num))
        h.aux_lt_lem_956.le
      rw [pow_one] at this
      exact this.trans h.aux_le_lem_2877
    have h₃ := h.aux_le_lem_5181 (i := 1) (j := 60) (by norm_num)
    rw [pow_one] at h₃
    have h₄ : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
      mul_le_mul_of_nonneg_right (by linarith [h.aux_le_lem_8344]) hμ
    linarith [h.aux_le_lem_3133]
  obtain ⟨P, h_step_42658, ⟨⟨h_step_17390, h_step_31127⟩, h_step_8840⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (list_sum_mem_lem K.level aux_decl_877 (4 * K.μ) _ 𝒲 h_step_33896)
        (hdvd K.level M (K.Q * K.J) hM h_step_35219)) aux_sym_8036) aux_sym_9871) hcard
  refine ⟨P, h_step_42658, h_step_8840, h_step_31127.1, E, hE.1, fun x hx => ?_⟩
  have hd := (h_step_17390 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.aux_sym_10912.1])⟩
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.aux_lt_lem_170 4) (h.aux_le_lem_3917 (by norm_num))
  have aux_sym_1515 : AuxStruct315.val (A.red P (x.eval V.auxDef_2123)) = AuxStruct315.val (x.eval V.auxDef_2123) :=
    A.aux_sym_9838 P _
  rw [← aux_sym_1515]
  refine (AuxStruct315.aux_le_lem_3476 _ _).trans (hd.trans ?_)
  have aux_sym_10106 : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end AuxNs97.AuxNs117

end aux_sym_4781.AuxStruct286
