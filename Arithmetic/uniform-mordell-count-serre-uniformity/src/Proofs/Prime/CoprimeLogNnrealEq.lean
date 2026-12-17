import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem log_eq_lem_77 (x : ℤ) : aux_sym_5167.aux_sym_17 x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_5167.aux_sym_17]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [aux_sym_5167.aux_sym_17, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

theorem list_sum_eq_lem_4 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← list_sum_eq_lem_4 F l]
    simp

theorem aux_le_lem_3192 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b) (hε : 3 * b ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem aux_le_lem_9172 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a) (hε : 3 * b ≤ ε * c) :
    -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem aux_le_lem_1006 {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J) (hε : 3 * (b * J) ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem aux_le_lem_10408 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') : a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem aux_le_lem_3719 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem aux_le_lem_9305 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4) (hε : 4 ≤ ε * c) :
    p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem aux_le_lem_8127 {l lm lp g r σ J : ℝ} (hσ : 0 < σ) (aux_sym_5952 : 0 < J) (h : l ≤ lm * (g * σ) * r) (e : lp = lm) :
    l / (σ * J) ≤ lp / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ aux_sym_5952), e]
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff aux_sym_5952.ne']
  ring

theorem sum_le_lem_212 {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ h_step_15726 E ε : ℝ} (hσ : 0 < σ) (aux_sym_5952 : 0 < J)
    (aux_sym_10106 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I) (hL : I ≤ γ * σ * J * R - Ψ₁ - h_step_15726 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤ ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_step_15726 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ aux_sym_5952
  have eA : ∑ i, lm i * (g i * σ) * R = (σ * J) * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff aux_sym_5952.ne']
    ring
  have eB : ∑ i, ln i = (σ * J) * ∑ i, ln i / (σ * J) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ (ln i) hc.ne').symm
  have h := aux_sym_10106.trans hL
  rw [Finset.sum_sub_distrib, eA, eB] at h
  refine le_of_mul_le_mul_left ?_ hc
  have e₁ : σ * J * (Ψ₁ / (σ * J)) = Ψ₁ := mul_div_cancel₀ _ hc.ne'
  have e₀ : σ * J * (h_step_15726 / (σ * J)) = h_step_15726 := mul_div_cancel₀ _ hc.ne'
  have aux_sym_3783 : σ * J * (∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_step_15726 / (σ * J) + ε) =
      σ * J * ∑ i, ln i / (σ * J) - σ * J * (Ψ₁ / (σ * J)) - σ * J * (h_step_15726 / (σ * J)) + σ * J * ε := by ring
  have eL : σ * J * (((∑ i, lm i / J * g i) - γ) * R) = σ * J * ((∑ i, lm i / J * g i) * R) - γ * σ * J * R := by
    ring
  rw [aux_sym_3783, e₁, e₀, eL]
  linarith

theorem sum_le_of_list_lem_9 {α : Type} (l : List α) (lm ln g : α → ℝ) {σ J γ R I Ψ₁ h_step_15726 E ε : ℝ} (hσ : 0 < σ)
    (aux_sym_5952 : 0 < J) (aux_sym_10106 : ∑ i : Fin l.length, (lm l[i] * (g l[i] * σ) * R - ln l[i]) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - h_step_15726 + E) (hE : E ≤ ε * (σ * J)) :
    ((l.map fun f => lm f / J * g f).sum - γ) * R ≤
      (l.map fun f => ln f / (σ * J)).sum - Ψ₁ / (σ * J) - h_step_15726 / (σ * J) + ε := by
  rw [← list_sum_eq_lem_4, ← list_sum_eq_lem_4]
  exact sum_le_lem_212 (fun i => lm l[i]) (fun i => ln l[i]) (fun i => g l[i]) hσ aux_sym_5952 aux_sym_10106 hL hE

section AuxNs4519
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : aux_sym_190 d n}

theorem aux_le_lem_3478 (h : K.AuxNs2514) : K.aux_sym_5656 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.aux_le_lem_9301.1
  have hl := h.aux_sym_9855
  have hQ := h.aux_lt_lem_883 2
  have e : K.aux_sym_5656 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.aux_lem_27493 hQ, e]
  linarith

theorem aux_le_lem_10012 (h : K.AuxNs2514) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.aux_le_lem_9301.1
  have hl := h.aux_le_lem_6335
  have hQ := h.aux_lt_lem_883 2
  have aux_sym_5952 : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.aux_le_lem_2126 (by norm_num : 2 < 60)).trans h.aux_sym_1946
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have h_step_21542 : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.aux_lt_lem_956.le
  rw [div_le_div_iff₀ (mul_pos h.aux_lem_27493 h.aux_lt_lem_956) hQ]
  linarith

theorem aux_le_lem_4777 {m : ℕ} (h : K.AuxNs2514) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.fld_374
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have h_step_37700 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have aux_sym_10106 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [h_step_37700, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem aux_le_lem_4879 {m : ℕ} (h : K.AuxNs2514) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.aux_sym_5656 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := aux_le_lem_3478 h
  have a2 := aux_le_lem_10012 h
  have a3 := aux_le_lem_4777 h hQ
  have hσ := h.aux_lem_27493
  have aux_sym_5952 := h.aux_lt_lem_956
  have hc : 0 < K.sig * K.J := mul_pos hσ aux_sym_5952
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have aux_sym_8407 : K.aux_sym_5656 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have aux_sym_6691 : K.aux_sym_5656 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right aux_sym_8407 aux_sym_5952.le
    have aux_sym_5404 : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by ring
    linarith
  · have aux_sym_8407 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have aux_sym_6691 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

end AuxNs4519

section aux_sym_8238
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : AuxNs97 K dep τ}

theorem AuxNs97.AuxNs3819.aux_lem_28051 (V : a.AuxNs3819) (x : G.AuxNs470 dep (ι → ℤ)) : A.AuxNs457 (V.val x) :=
  aux_sym_279.aux_lem_15512 _ ((V.fin _ _).2 _)

theorem eval_lem_12 {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.AuxNs457 (f i)) (x : aux_sym_7815 α) : A.AuxNs457 (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact aux_sym_279.aux_lem_28282 ih ih'
  | inf x y ih ih' => exact aux_sym_279.aux_lem_2807 ih ih'

end aux_sym_8238

section AuxNs4834
variable {A : aux_sym_279} {d : AuxNs273 A} (T : AuxNs4834) {K : aux_sym_190 d T.n} (a : AuxNs97 K T.dep T.τ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)

def auxDef_2456 (x : AuxNs3967.aux_sym_6738 T) : G.AuxNs470 T.dep (T.ι → ℤ) :=
  G.AuxNs470.map (fun v : AuxNs3967.aux_sym_3628 T => aux_sym_1845 a.q a.aux_sym_9930 y e v.1) x

def optionDef_28 (o : Option T.V) : T.ι → ℤ := o.elim 0 (aux_sym_1845 a.q a.aux_sym_9930 y e)

variable {T a y e}

theorem eval_lem_28 (V : a.AuxNs3819) (x : aux_sym_7815 (AuxNs3967.aux_sym_6738 T)) :
    A.AuxNs457 (x.eval fun b => V.val (auxDef_2456 T a y e b)) :=
  eval_lem_12 (fun _ => V.aux_lem_28051 _) x

theorem eq_of_nnreal_lem_71 (hz : aux_sym_1845 a.q a.aux_sym_9930 y e T.o = 0) (s t : aux_sym_788 T.dep → ℝ≥0) (β : ℝ) :
    auxDef_2456 T a y e ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.AuxNs470 T.dep (T.ι → ℤ))) hz

theorem finset_mem_lem_27 (hz : aux_sym_1845 a.q a.aux_sym_9930 y e T.o = 0) (s : AuxNs4096.AuxStruct286) (ϖ : T.ι) (g θ : ℝ) :
    auxDef_2456 T a y e (G.AuxStruct286.aux_sym_3679 T.dep s (0 : AuxNs3967.aux_sym_3628 T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.aux_sym_788.aux_sym_73 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0, G.aux_sym_5 T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  show (⟨aux_sym_1845 a.q a.aux_sym_9930 y e T.o, fun β => if G.aux_sym_788.aux_sym_73 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.aux_sym_5 T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.AuxNs470 T.dep (T.ι → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem aux_le_lem_1883 (hadm : ∀ v, a.aux_sym_7570 (aux_sym_1845 a.q a.aux_sym_9930 y e v)) : ∀ o, a.aux_sym_7570 (optionDef_28 T a y e o)
  | none => fun l => by
    show |(((0 : T.ι → ℤ) l : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem aux_lem_26554 {m : ℕ} (hadm : ∀ v, a.aux_sym_7570 (aux_sym_1845 a.q a.aux_sym_9930 y e v)) {b : AuxNs3967.aux_sym_6738 T}
    (hb : AuxNs3967.aux_sym_6738.AuxNs149 T m b) : a.AuxNs149 (auxDef_2456 T a y e b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem aux_lem_4273 {m : ℕ} (hadm : ∀ v, a.aux_sym_7570 (aux_sym_1845 a.q a.aux_sym_9930 y e v)) {x : aux_sym_7815 (AuxNs3967.aux_sym_6738 T)}
    (hx : x.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m)) : (x.map (auxDef_2456 T a y e)).AuxNs366 a.AuxNs149 :=
  aux_sym_7815.AuxNs366.aux_decl_5 (q' := a.AuxNs149) (g := fun b => aux_sym_7815.atom (auxDef_2456 T a y e b)) (fun _ hb => aux_lem_26554 hadm hb) hx

theorem option_eq_zero_lem {m : ℕ} (hz : aux_sym_1845 a.q a.aux_sym_9930 y e T.o = 0)
    (h_step_41736 : ∀ v ∈ T.small, auxDef_12699 K a.q a.aux_sym_9930 (aux_sym_1845 a.q a.aux_sym_9930 y e v)) :
    ∀ (o : Option T.V) (b : AuxNs3967.aux_sym_6738 T), AuxNs3967.aux_sym_6738.AuxNs149 T m b → AuxNs3967.aux_sym_6738.optionDef_3 T o b →
      (auxDef_2456 T a y e b).y = optionDef_28 T a y e o ∨
        ((auxDef_2456 T a y e b).y = 0 ∧ (auxDef_2456 T a y e b).s ≤ (auxDef_2456 T a y e b).t) ∨
        (optionDef_28 T a y e o = 0 ∧ auxDef_12699 K a.q a.aux_sym_9930 (auxDef_2456 T a y e b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, h_step_41736 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ AuxNs3967.aux_sym_6738.AuxNs177 T b) with h | ⟨h0, hst⟩
    · left
      show aux_sym_1845 a.q a.aux_sym_9930 y e b.y.1 = aux_sym_1845 a.q a.aux_sym_9930 y e v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      show aux_sym_1845 a.q a.aux_sym_9930 y e b.y.1 = 0
      rw [h0]
      exact hz

theorem aux_le_lem_611 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : aux_sym_7815 (AuxNs3967.aux_sym_6738 T)} (hw : aux_decl_877 x ≤ 35 * m ^ 3) :
    aux_decl_877 (x.map (auxDef_2456 T a y e)) ≤ K.Q := by
  rw [AuxNs4096.AuxNs5507.aux_eq_lem_15621, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem aux_le_lem_6089 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : aux_sym_7815 (AuxNs3967.aux_sym_6738 T)}
    (hw : aux_decl_877 x + aux_decl_877 x' ≤ 35 * m ^ 3) : aux_decl_877 (x.map (auxDef_2456 T a y e)) + aux_decl_877 (x'.map (auxDef_2456 T a y e)) ≤ K.Q := by
  rw [AuxNs4096.AuxNs5507.aux_eq_lem_15621, AuxNs4096.AuxNs5507.aux_eq_lem_15621, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem aux_lt_lem_141 {v : T.V} {l : T.ι} (h : 0 < y v l) : 0 < aux_sym_1845 a.q a.aux_sym_9930 y e v l :=
  mul_pos h (pow_pos (by exact_mod_cast a.q.2.pos) _)

theorem aux_lem_21785 (v : T.V) (l : T.ι) : ((y v l).natAbs : ℤ) ∣ aux_sym_1845 a.q a.aux_sym_9930 y e v l :=
  dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _

end AuxNs4834

section AuxNs2209
variable {A : aux_sym_279} {d : AuxNs273 A} {T : AuxNs4834} {K : aux_sym_190 d T.n} {a : AuxNs97 K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem aux_le_lem_1187 {s : AuxNs4096.AuxStruct286} {m : ℕ} (hT : AuxNs3967.AuxNs327 T s m) (hK : K.AuxNs2514)
    {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) {f : aux_sym_5167.AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) : 0 ≤ f.g * s.N * K.sig :=
  mul_nonneg (mul_nonneg ((hT.wf.rule r hr).2.2 f hf).2 s.aux_sym_2120.le) hK.aux_lem_27493.le

theorem aux_lem_28166 (aux_sym_6589 : LogStruct3 T Q' K.J a.q y e) {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules)
    {f : aux_sym_5167.AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) : ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
  fun h => ((aux_sym_6589.aux_sym_734 r hr).1 f hf).2.1 (Int.natCast_dvd.2 h)

theorem coprime_lem_7 (aux_sym_6589 : LogStruct3 T Q' K.J a.q y e) {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) :
    Pairwise fun i j : Fin r.pl.length => Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
  intro i j hij
  have h_step_38512 := (aux_sym_6589.aux_sym_734 r hr).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_step_38512 i j i.2 j.2 h)
  · exact Nat.Coprime.symm (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_step_38512 j i j.2 i.2 h))

theorem aux_eq_zero_lem_1309 (aux_sym_6589 : LogStruct3 T Q' K.J a.q y e) {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) :
    ∀ l, r.ω l ≠ T.τ l → aux_sym_1845 a.q a.aux_sym_9930 y e r.z l = 0 := by
  intro l hl
  rcases aux_sym_6589.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · simp only [aux_sym_1845, h0, zero_mul]

end AuxNs2209

section Laws
variable {A : aux_sym_279} {d : AuxNs273 A} {T : AuxNs4834} {K : aux_sym_190 d T.n} {a : AuxNs97 K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem eval_le_lem_12 (V : a.AuxNs3819) (s : AuxNs4096.AuxStruct286) (m : ℕ) (hQ : K.Q = 100 * m ^ 3) (aux_sym_6589 : LogStruct3 T Q' K.J a.q y e)
    (hS : ∀ r ∈ T.rules, a.nnrealDef_178 r.ω) (h_step_42523 : nnrealEvalDef_2 V) (hadm : ∀ v, a.aux_sym_7570 (aux_sym_1845 a.q a.aux_sym_9930 y e v))
    (hz : aux_sym_1845 a.q a.aux_sym_9930 y e T.o = 0) {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1)
    (x x' : aux_sym_7815 (AuxNs3967.aux_sym_6738 T)) (hx : x.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m)) (hx' : x'.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m))
    (hw : aux_decl_877 x + aux_decl_877 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (auxDef_2456 T a y e b)) ≤
      V.val (auxDef_2456 T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (h_step_26491 : ((x.eval fun b => V.val (auxDef_2456 T a y e b)) ⊔ (x'.eval fun b => V.val (auxDef_2456 T a y e b))) ⊓
      V.val (auxDef_2456 T a y e (G.AuxStruct286.aux_sym_23 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (auxDef_2456 T a y e b))) :
    logDef_89 A a.q (x.eval fun b => V.val (auxDef_2456 T a y e b)) (x'.eval fun b => V.val (auxDef_2456 T a y e b)) ≤
      r.γ * s.N * K.sig * K.J * AuxStruct315.rel (x.eval fun b => V.val (auxDef_2456 T a y e b)) (x'.eval fun b => V.val (auxDef_2456 T a y e b)) -
        a.auxDef_140 (aux_sym_1845 a.q a.aux_sym_9930 y e r.z) (x.eval fun b => V.val (auxDef_2456 T a y e b)) - a.auxDef_140 0 (x'.eval fun b => V.val (auxDef_2456 T a y e b)) + K.aux_sym_5656 2 * K.J := by
  have hβ' : ∀ β, (x.map (auxDef_2456 T a y e)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [aux_sym_7815.eval_eq_lem_5, ← eq_of_nnreal_lem_71 hz]
    exact hβ β
  have h_step_50155 : ((x.map (auxDef_2456 T a y e)).eval V.val ⊔ (x'.map (auxDef_2456 T a y e)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.aux_sym_788.aux_sym_73 β), r.γ * s.N⟩ ≤ (x'.map (auxDef_2456 T a y e)).eval V.val := by
    rw [aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5, ← eq_of_nnreal_lem_71 hz]
    exact h_step_26491
  have hL := h_step_42523 (aux_sym_1845 a.q a.aux_sym_9930 y e r.z) r.ω (r.γ * s.N) (x.map (auxDef_2456 T a y e))
    (x'.map (auxDef_2456 T a y e)) (hadm r.z) (hS r hr) hω (aux_eq_zero_lem_1309 aux_sym_6589 hr) (aux_lem_4273 hadm hx)
    (aux_lem_4273 hadm hx') (aux_le_lem_6089 hQ hw) hβ' h_step_50155
  rw [aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5] at hL
  exact hL

theorem eval_sum_le_lem (V : a.AuxNs3819) (s : AuxNs4096.AuxStruct286) (m : ℕ) (aux_sym_8572 : AuxStruct244) (hK : K.AuxNs2514) (hT : AuxNs3967.AuxNs327 T s m)
    (aux_sym_6589 : LogStruct3 T Q' K.J a.q y e) {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) (x x' : aux_sym_7815 (AuxNs3967.aux_sym_6738 T)) :
    ∑ i : Fin r.pl.length, (aux_sym_5167.aux_sym_17 (y r.z r.pl[i].ϖ) * (r.pl[i].g * s.N * K.sig) *
        AuxStruct315.rel (x.eval fun b => V.val (auxDef_2456 T a y e b)) (x'.eval fun b => V.val (auxDef_2456 T a y e b)) -
      AuxNs1675.logSumDef_29 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sig) (x.eval fun b => V.val (auxDef_2456 T a y e b))
        (x'.eval fun b => V.val (auxDef_2456 T a y e b))) ≤
      logDef_89 A a.q (x.eval fun b => V.val (auxDef_2456 T a y e b)) (x'.eval fun b => V.val (auxDef_2456 T a y e b)) := by
  have h := (aux_sym_8572.exact.aux_sym_7625 A d a.q _ _ (eval_lem_28 (y := y) (e := e) V x)
    (eval_lem_28 (y := y) (e := e) V x')).2.2 (Fin r.pl.length)
    (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sig)
    (fun i => aux_le_lem_1187 hT hK hr (List.getElem_mem i.2)) (fun i => aux_lem_28166 aux_sym_6589 hr (List.getElem_mem i.2))
    (coprime_lem_7 aux_sym_6589 hr)
  simp only [← log_eq_lem_77] at h
  exact h

theorem eval_sum_le_lem_2 (V : a.AuxNs3819) (s : AuxNs4096.AuxStruct286) (m : ℕ) (aux_sym_8572 : AuxStruct244) (hK : K.AuxNs2514) (hT : AuxNs3967.AuxNs327 T s m)
    (hQ : K.Q = 100 * m ^ 3) (aux_sym_6589 : LogStruct3 T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.nnrealDef_178 r.ω) (h_step_42523 : nnrealEvalDef_2 V)
    (hadm : ∀ v, a.aux_sym_7570 (aux_sym_1845 a.q a.aux_sym_9930 y e v)) (hz : aux_sym_1845 a.q a.aux_sym_9930 y e T.o = 0)
    {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1) (x x' : aux_sym_7815 (AuxNs3967.aux_sym_6738 T))
    (hx : x.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m)) (hx' : x'.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m)) (hw : aux_decl_877 x + aux_decl_877 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (auxDef_2456 T a y e b)) ≤
      V.val (auxDef_2456 T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (h_step_26491 : ((x.eval fun b => V.val (auxDef_2456 T a y e b)) ⊔ (x'.eval fun b => V.val (auxDef_2456 T a y e b))) ⊓
      V.val (auxDef_2456 T a y e (G.AuxStruct286.aux_sym_23 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (auxDef_2456 T a y e b))) :
    ((r.pl.map fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        AuxStruct315.rel (x.eval fun b => V.val (auxDef_2456 T a y e b)) (x'.eval fun b => V.val (auxDef_2456 T a y e b)) ≤
      (r.pl.map fun f => AuxNs1675.logSumDef_29 A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (auxDef_2456 T a y e b))
        (x'.eval fun b => V.val (auxDef_2456 T a y e b)) / (K.sig * K.J)).sum -
        a.auxDef_140 (aux_sym_1845 a.q a.aux_sym_9930 y e r.z) (x.eval fun b => V.val (auxDef_2456 T a y e b)) / (K.sig * K.J) -
        a.auxDef_140 0 (x'.eval fun b => V.val (auxDef_2456 T a y e b)) / (K.sig * K.J) + 1 / (1200 * (m : ℝ) ^ 6) := by
  have hL := eval_le_lem_12 V s m hQ aux_sym_6589 hS h_step_42523 hadm hz hr hω x x' hx hx' hw hβ h_step_26491
  have aux_sym_10106 := eval_sum_le_lem V s m aux_sym_8572 hK hT aux_sym_6589 hr x x'
  have h_step_1806 : K.aux_sym_5656 2 * K.J ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
    have h3 := (aux_le_lem_4879 hK hQ).1
    have h0 : 0 ≤ K.aux_sym_5656 2 * K.J := mul_nonneg (hK.aux_lt_lem_457 2).le hK.aux_lt_lem_956.le
    linarith
  exact sum_le_of_list_lem_9 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ))
    (fun f => AuxNs1675.logSumDef_29 A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (auxDef_2456 T a y e b))
      (x'.eval fun b => V.val (auxDef_2456 T a y e b)))
    (fun f => f.g * s.N) hK.aux_lem_27493 hK.aux_lt_lem_956 aux_sym_10106 hL h_step_1806

def aux_decl_722 (V : a.AuxNs3819) (s : AuxNs4096.AuxStruct286) (m : ℕ) (aux_sym_8572 : AuxStruct244) (hK : K.AuxNs2514) (hT : AuxNs3967.AuxNs327 T s m)
    (hQ : K.Q = 100 * m ^ 3) (aux_sym_6589 : LogStruct3 T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.nnrealDef_178 r.ω) (htop : evalDef_22 V)
    (h_step_55425 : auxDef_12562 V) (hcon : nnrealDef_84 V) (h_step_42523 : nnrealEvalDef_2 V) (hadm : ∀ v, a.aux_sym_7570 (aux_sym_1845 a.q a.aux_sym_9930 y e v))
    (hz : aux_sym_1845 a.q a.aux_sym_9930 y e T.o = 0) (h_step_41736 : ∀ v ∈ T.small, auxDef_12699 K a.q a.aux_sym_9930 (aux_sym_1845 a.q a.aux_sym_9930 y e v))
    (h_step_19888 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    AuxNs3967.AuxNs1724 T s m (fun v l => aux_sym_5167.aux_sym_17 (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (auxDef_2456 T a y e b)
  Ψ o S := a.auxDef_140 (optionDef_28 T a y e o) S / (K.sig * K.J)
  io S S' := logDef_89 A a.q S S' / (K.sig * K.J)
  aux_sym_9982 r f S S' := AuxNs1675.logSumDef_29 A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) S S' / (K.sig * K.J)
  eval_fld_2 x x' := div_nonneg (aux_sym_8572.exact.aux_sym_8421 A d a.q a.Λ _ _ (eval_lem_28 (y := y) (e := e) V x)
      (eval_lem_28 (y := y) (e := e) V x')).1 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956).le
  aux_sym_1447 r hr f hf S S' := aux_le_lem_8127 hK.aux_lem_27493 hK.aux_lt_lem_956
      (aux_sym_8572.steps.1 A (y r.z f.ϖ).natAbs _ S S' (aux_le_lem_1187 hT hK hr hf)).2 (log_eq_lem_77 _)
  aux_sym_7907 r hr f hf S S' S'' := aux_le_lem_10408 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      (aux_sym_8572.steps.2.1 A (y r.z f.ϖ).natAbs _ S S' S'' (aux_le_lem_1187 hT hK hr hf))
  aux_sym_3769 r hr f hf x x' S := aux_le_lem_3719 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      ((aux_sym_8572.exact.aux_sym_7625 A d a.q _ _ (eval_lem_28 (y := y) (e := e) V x) (eval_lem_28 (y := y) (e := e) V x')).2.1
        _ _ S (aux_le_lem_1187 hT hK hr hf) (aux_lem_28166 aux_sym_6589 hr hf)).1
  aux_sym_1935 r hr f hf x x' S := aux_le_lem_3719 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      ((aux_sym_8572.exact.aux_sym_7625 A d a.q _ _ (eval_lem_28 (y := y) (e := e) V x) (eval_lem_28 (y := y) (e := e) V x')).2.1
        _ _ S (aux_le_lem_1187 hT hK hr hf) (aux_lem_28166 aux_sym_6589 hr hf)).2
  top o x hx hw := by
    have h := htop (optionDef_28 T a y e o) (x.map (auxDef_2456 T a y e)) (aux_le_lem_1883 hadm o) (aux_lem_4273 hadm hx)
      (aux_le_lem_611 hQ hw)
    rw [aux_sym_7815.eval_eq_lem_5] at h
    exact aux_le_lem_3192 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956) (mul_nonneg (hK.aux_lt_lem_457 2).le hK.aux_lt_lem_956.le) h
      (aux_le_lem_4879 hK hQ).1
  aux_sym_9525 o x x' := aux_le_lem_9305 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      (aux_sym_8572.exact.aux_sym_8421 A d a.q (a.mv (optionDef_28 T a y e o) • a.Λ) _ _ (eval_lem_28 (y := y) (e := e) V x)
        (eval_lem_28 (y := y) (e := e) V x')).2 (aux_le_lem_4879 hK hQ).2
  aux_sym_10867 o b hb hf := aux_le_lem_9172 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      (mul_nonneg (hK.aux_lt_lem_457 2).le hK.aux_lt_lem_956.le)
      (h_step_55425 (optionDef_28 T a y e o) (auxDef_2456 T a y e b) (aux_le_lem_1883 hadm o) (aux_lem_26554 hadm hb)
        (option_eq_zero_lem hz h_step_41736 o b hb hf)) (aux_le_lem_4879 hK hQ).1
  con r hr f hf := by
    obtain ⟨-, aux_sym_7039⟩ := h_step_19888 r hr
    obtain ⟨h_step_32633, hg0, h_step_16691⟩ := aux_sym_7039 f hf
    have h := hcon (aux_sym_1845 a.q a.aux_sym_9930 y e r.z) f.ϖ (y r.z f.ϖ).natAbs (f.g * s.N)
      (G.aux_sym_5 T.dep {f.ϖ} * s.A - r.θ * s.N) (fun β => if G.aux_sym_788.aux_sym_73 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hadm r.z) h_step_32633 (aux_lt_lem_141 ((aux_sym_6589.aux_sym_734 r hr).1 f hf).1) (aux_lem_21785 r.z f.ϖ) hg0 h_step_16691
      (fun β => by simp only [Finset.mem_singleton])
    rw [← finset_mem_lem_27 hz s f.ϖ f.g r.θ] at h
    exact aux_le_lem_1006 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956) h (aux_le_lem_4879 hK hQ).1
  aux_sym_1049 r hr x x' hx hx' _ _ hw hβ h_step_26491 :=
    eval_sum_le_lem_2 V s m aux_sym_8572 hK hT hQ aux_sym_6589 hS h_step_42523 hadm hz hr (h_step_19888 r hr).1 x x' hx hx' hw hβ h_step_26491

end Laws

theorem aux_lem_5550 : auxDef_2561 := by
  intro aux_sym_8572 h_step_19888 hnum A d T K a V s m Q' y e hK hT hQ hQ' aux_sym_6589 hS htop h_step_55425 hcon h_step_42523
  obtain ⟨-, hadm, hz, h_step_41736⟩ := hnum T a Q' y e hK hQ' aux_sym_6589
  obtain ⟨-, -, h_step_21135⟩ := h_step_19888 T K s m hT hQ
  exact ⟨aux_decl_722 V s m aux_sym_8572 hK hT hQ aux_sym_6589 hS htop h_step_55425 hcon h_step_42523 hadm hz h_step_41736 h_step_21135,
    fun x => congrArg AuxStruct315.val (aux_sym_7815.eval_eq_lem_5 V.val (auxDef_2456 T a y e) x).symm⟩

end aux_sym_5167.E.AuxStruct286
