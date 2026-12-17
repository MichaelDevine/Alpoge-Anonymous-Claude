import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

namespace AuxNs3569

theorem aux_le_lem_3192 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem aux_le_lem_9172 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem aux_le_lem_1006 {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem aux_le_lem_10408 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem aux_le_lem_3719 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem aux_le_lem_9305 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem aux_le_lem_5248 {l lm g r σ J : ℝ} (hσ : 0 < σ) (aux_sym_5952 : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ aux_sym_5952)]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem aux_le_lem_10635 {Γ X io Ψ₁ h_step_15726 e σ J ε : ℝ} (hσ : 0 < σ) (aux_sym_5952 : 0 < J) (h_step_8510 : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - h_step_15726 + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - h_step_15726 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ aux_sym_5952
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have aux_sym_3783 : σ * J * (0 - Ψ₁ / (σ * J) - h_step_15726 / (σ * J) + ε) = -Ψ₁ - h_step_15726 + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, aux_sym_3783]
  linarith

theorem aux_le_lem_3242 {h_step_52782 g σ J AuxStruct114 aux_sym_8911 h_step_41795 len io X Γ Ψ₁ h_step_15726 e e' ε : ℝ} (hσ : 0 < σ) (aux_sym_5952 : 0 < J)
    (h_step_54353 : 0 ≤ X) (hX1 : X ≤ 1) (h_step_8996 : 0 ≤ h_step_52782) (hG : 0 ≤ AuxStruct114) (h_step_26212 : 0 ≤ aux_sym_8911) (hx : g * σ ≤ AuxStruct114 + 1)
    (h_step_45126 : AuxStruct114 * (h_step_52782 - aux_sym_8911) ≤ h_step_41795) (hix : h_step_41795 * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - h_step_15726 + e)
    (h_step_19785 : AuxStruct114 * aux_sym_8911 + h_step_52782 ≤ e') (h_step_1806 : e + e' ≤ ε * (σ * J)) :
    (h_step_52782 / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - h_step_15726 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ aux_sym_5952
  have h1 : h_step_52782 * (g * σ) * X ≤ h_step_52782 * (AuxStruct114 + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx h_step_8996) h_step_54353
  have h2 : AuxStruct114 * (h_step_52782 - aux_sym_8911) * X ≤ h_step_41795 * X := mul_le_mul_of_nonneg_right h_step_45126 h_step_54353
  have h3 : (AuxStruct114 * aux_sym_8911 + h_step_52782) * X ≤ AuxStruct114 * aux_sym_8911 + h_step_52782 :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG h_step_26212) h_step_8996) hX1
  have e1 : h_step_52782 * (AuxStruct114 + 1) * X = AuxStruct114 * (h_step_52782 - aux_sym_8911) * X + (AuxStruct114 * aux_sym_8911 + h_step_52782) * X := by ring
  have key : h_step_52782 * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - h_step_15726 + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((h_step_52782 / J * g - Γ) * X) = h_step_52782 * (g * σ) * X - Γ * σ * J * X := by field_simp
  have aux_sym_3783 : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - h_step_15726 / (σ * J) + ε) =
      len - Ψ₁ - h_step_15726 + ε * (σ * J) := by field_simp
  rw [eL, aux_sym_3783]
  exact key

section AuxNs4519
variable {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n}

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
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have aux_sym_8407 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have aux_sym_6691 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

theorem aux_le_lem_4270 (h : K.AuxNs2514) : K.Q * K.sig * K.S.aux_sym_8911 + K.J / 2 ≤ 2 * (K.aux_sym_5656 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.aux_le_lem_9301.2, h.aux_sym_9855]
  have h_step_26212 := h.aux_sym_9445.2.1
  have h_step_32398 : K.S.aux_sym_8911 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.aux_sym_9445.1, h.aux_sym_9445.2.2.1]
  have hQ := h.aux_lt_lem_1298
  have a1 : K.Q * K.sig * K.S.aux_sym_8911 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) h_step_32398 h_step_26212 (mul_nonneg hQ.le h.aux_sym_9855.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.aux_sym_5656 60 * K.J := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
    ring
  have a2 : K.Q * K.aux_sym_5656 60 = K.aux_sym_5656 59 := h.aux_eq_lem_13852 59
  have a3 : K.aux_sym_5656 59 ≤ K.aux_sym_5656 2 := h.aux_le_lem_9100 (by norm_num)
  have aux_sym_6438 : 1 ≤ K.aux_sym_5656 2 := h.aux_le_lem_8983 (by norm_num)
  have aux_sym_5952 := h.aux_lt_lem_956
  have aux_sym_6135 : K.aux_sym_5656 59 * K.J ≤ K.aux_sym_5656 2 * K.J := mul_le_mul_of_nonneg_right a3 aux_sym_5952.le
  have aux_sym_1912 : K.J ≤ K.aux_sym_5656 2 * K.J := le_mul_of_one_le_left aux_sym_5952.le aux_sym_6438
  rw [e, a2] at a1
  linarith

end AuxNs4519

section aux_sym_8238
variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : AuxNs97 K dep τ}

theorem aux_lem_28051 (V : a.AuxNs3819) (x : G.AuxNs470 dep (ι → K.C → ℤ)) : A.AuxNs457 (V.val x) :=
  AuxStruct6.aux_lem_15512 _ ((V.fin _ _).2 _)

theorem eval_lem_12 {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.AuxNs457 (f i)) (x : aux_sym_7815 α) :
    A.AuxNs457 (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact AuxStruct6.aux_lem_28282 ih ih'
  | inf x y ih ih' => exact AuxStruct6.aux_lem_2807 ih ih'

theorem aux_lem_3755 (S S' : A.M.Sub Unit) : 0 ≤ AuxStruct315.rel S S' ∧ AuxStruct315.rel S S' ≤ 1 := by
  have h1 : AuxStruct315.val (S ⊓ S') ≤ AuxStruct315.val S := AuxStruct315.strict.monotone inf_le_left
  have h2 : AuxStruct315.val S ≤ AuxStruct315.val (⊤ : A.M.Sub Unit) := AuxStruct315.strict.monotone le_top
  have h3 : AuxStruct315.val (⊥ : A.M.Sub Unit) ≤ AuxStruct315.val (S ⊓ S') := AuxStruct315.strict.monotone bot_le
  have h4 : AuxStruct315.val (⊥ : A.M.Sub Unit) = 0 := aux_sym_7861.val_bot
  have h5 : AuxStruct315.val (⊤ : A.M.Sub Unit) = 1 := A.aux_sym_127
  unfold AuxStruct315.rel
  constructor <;> linarith

end aux_sym_8238

section AuxNs4834
variable {A : AuxStruct6} {T : AuxNs4834} {K : aux_sym_190 A T.n} {a : AuxNs97 K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)

def auxDef_14116 (x : E.AuxNs3967.aux_sym_6738 T) : G.AuxNs470 T.dep (T.ι → K.C → ℤ) :=
  G.AuxNs470.map (fun v : E.AuxNs3967.aux_sym_3628 T => c v.1) x

def optionDef_28 (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c

variable {c}

theorem eval_lem_6 (V : a.AuxNs3819) (x : aux_sym_7815 (E.AuxNs3967.aux_sym_6738 T)) :
    A.AuxNs457 (x.eval fun b => V.val (auxDef_14116 c b)) :=
  eval_lem_12 (fun _ => aux_lem_28051 V _) x

theorem eq_of_nnreal_lem_459 (hz : c T.o = 0) (s t : aux_sym_788 T.dep → ℝ≥0) (β : ℝ) :
    auxDef_14116 c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.AuxNs470 T.dep (T.ι → K.C → ℤ))) hz

theorem finset_mem_lem_27 (hz : c T.o = 0) (s : AuxNs4096.AuxStruct286) (ϖ : T.ι) (g θ : ℝ) :
    auxDef_14116 c (G.AuxStruct286.aux_sym_3679 T.dep s (0 : E.AuxNs3967.aux_sym_3628 T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.aux_sym_788.aux_sym_73 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.aux_sym_5 T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.aux_sym_788.aux_sym_73 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.aux_sym_5 T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.AuxNs470 T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem aux_le_lem_1883 (hadm : ∀ v, a.aux_sym_7570 (c v)) : ∀ o, a.aux_sym_7570 (optionDef_28 c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem aux_lem_4059 {m : ℕ} (hadm : ∀ v, a.aux_sym_7570 (c v)) {b : E.AuxNs3967.aux_sym_6738 T}
    (hb : E.AuxNs3967.aux_sym_6738.AuxNs149 T m b) : a.AuxNs149 (auxDef_14116 c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem aux_lem_8470 {m : ℕ} (hadm : ∀ v, a.aux_sym_7570 (c v)) {x : aux_sym_7815 (E.AuxNs3967.aux_sym_6738 T)}
    (hx : x.AuxNs366 (E.AuxNs3967.aux_sym_6738.AuxNs149 T m)) : (x.map (auxDef_14116 c)).AuxNs366 a.AuxNs149 :=
  aux_sym_7815.AuxNs366.aux_decl_5 (q' := a.AuxNs149) (g := fun b => aux_sym_7815.atom (auxDef_14116 c b))
    (fun _ hb => aux_lem_4059 hadm hb) hx

theorem option_eq_zero_lem {m : ℕ} (hz : c T.o = 0) (h_step_41736 : ∀ v ∈ T.small, auxDef_12699 K a.q a.aux_sym_9930 (c v)) :
    ∀ (o : Option T.V) (b : E.AuxNs3967.aux_sym_6738 T), E.AuxNs3967.aux_sym_6738.AuxNs149 T m b → E.AuxNs3967.aux_sym_6738.optionDef_3 T o b →
      (auxDef_14116 c b).y = optionDef_28 c o ∨ ((auxDef_14116 c b).y = 0 ∧ (auxDef_14116 c b).s ≤ (auxDef_14116 c b).t) ∨
        (optionDef_28 c o = 0 ∧ auxDef_12699 K a.q a.aux_sym_9930 (auxDef_14116 c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, h_step_41736 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.AuxNs3967.aux_sym_6738.AuxNs177 T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz

theorem aux_le_lem_611 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : aux_sym_7815 (E.AuxNs3967.aux_sym_6738 T)}
    (hw : aux_decl_877 x ≤ 35 * m ^ 3) :
    aux_decl_877 (x.map (auxDef_14116 c)) ≤ K.Q := by
  rw [AuxNs4096.AuxNs5507.aux_eq_lem_15621, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem aux_le_lem_6089 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : aux_sym_7815 (E.AuxNs3967.aux_sym_6738 T)}
    (hw : aux_decl_877 x + aux_decl_877 x' ≤ 35 * m ^ 3) :
    aux_decl_877 (x.map (auxDef_14116 c)) + aux_decl_877 (x'.map (auxDef_14116 c)) ≤ K.Q := by
  rw [AuxNs4096.AuxNs5507.aux_eq_lem_15621, AuxNs4096.AuxNs5507.aux_eq_lem_15621, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

end AuxNs4834


section AuxNs2209
variable {A : AuxStruct6} {T : AuxNs4834} {K : aux_sym_190 A T.n} {a : AuxNs97 K T.dep T.τ} {Q' : ℕ} {M : A.AuxStruct4}
  {y : T.V → T.ι → A.AuxStruct4} {e : T.V → T.ι → ℕ}

def auxDef_12023 (s : AuxNs4096.AuxStruct286) (K : aux_sym_190 A T.n) (f : aux_sym_5167.AuxNs5604 T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊

def auxDef_6911 (y : T.V → T.ι → A.AuxStruct4) (s : AuxNs4096.AuxStruct286) (K : aux_sym_190 A T.n) (r : aux_sym_5167.AuxNs441 T.ι T.V)
    (f : aux_sym_5167.AuxNs5604 T.ι T.V) : A.AuxStruct4 :=
  y r.z f.ϖ ^ auxDef_12023 s K f

theorem aux_lem_15948 (aux_sym_6589 : LogStruct6 T Q' K.J a.q M y e) {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules)
    {f : aux_sym_5167.AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((aux_sym_6589.aux_sym_734 r hr) f hf).1

theorem aux_ne_zero_lem_813 (hM : M ≠ 0) (aux_sym_6589 : LogStruct6 T Q' K.J a.q M y e) {r : aux_sym_5167.AuxNs441 T.ι T.V}
    (hr : r ∈ T.rules) {f : aux_sym_5167.AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ aux_lem_15948 aux_sym_6589 hr hf))

theorem aux_ne_zero_lem_604 {s : AuxNs4096.AuxStruct286} (hM : M ≠ 0) (aux_sym_6589 : LogStruct6 T Q' K.J a.q M y e)
    {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) {f : aux_sym_5167.AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) :
    auxDef_6911 y s K r f ≠ 0 :=
  pow_ne_zero _ (aux_ne_zero_lem_813 hM aux_sym_6589 hr hf)

theorem aux_le_lem_1307 {s : AuxNs4096.AuxStruct286} {m : ℕ} (hK : K.AuxNs2514) (hT : E.AuxNs3967.AuxNs327 T s m)
    (aux_sym_6589 : LogStruct6 T Q' K.J a.q M y e) {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules)
    {f : aux_sym_5167.AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) : aux_sym_4393 (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((aux_sym_6589.aux_sym_734 r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have aux_sym_5952 := hK.aux_lt_lem_956
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left aux_sym_5952.le (by linarith)
  linarith

theorem aux_le_lem_5329 (s : AuxNs4096.AuxStruct286) (K : aux_sym_190 A T.n) (f : aux_sym_5167.AuxNs5604 T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (auxDef_12023 s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ auxDef_12023 s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩

variable {m₀ : A.AuxStruct4} {aux_sym_2516 : List T.V} {c : T.V → T.ι → K.C → ℤ}

theorem aux_eq_zero_lem_556 (aux_sym_6589 : LogStruct6 T Q' K.J a.q M y e) (hc : ListStruct2 a aux_sym_2516 y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun aux_sym_6589.zero l)

theorem aux_eq_zero_lem_1309 (aux_sym_6589 : LogStruct6 T Q' K.J a.q M y e) (hc : ListStruct2 a aux_sym_2516 y e m₀ c)
    {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases aux_sym_6589.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0

theorem aux_ne_zero_lem_320 (hM : M ≠ 0) (aux_sym_6589 : LogStruct6 T Q' K.J a.q M y e) (hc : ListStruct2 a aux_sym_2516 y e m₀ c)
    {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ aux_sym_2516) {f : aux_sym_5167.AuxNs5604 T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (aux_ne_zero_lem_813 hM aux_sym_6589 hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero

end AuxNs2209

section Laws
variable {A : AuxStruct6} {T : AuxNs4834} {K : aux_sym_190 A T.n} {a : AuxNs97 K T.dep T.τ} {Q' : ℕ} {M m₀ : A.AuxStruct4}
  {aux_sym_2516 : List T.V} {y : T.V → T.ι → A.AuxStruct4} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}

theorem eval_sum_le_lem_2 (V : a.AuxNs3819) (s : AuxNs4096.AuxStruct286) (m : ℕ) (hK : K.AuxNs2514)
    (hT : E.AuxNs3967.AuxNs327 T s m) (aux_sym_3753 : auxDef_2936 T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (h_step_45126 : auxDef_11627 K a.q M)
    (aux_sym_6589 : LogStruct6 T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ aux_sym_2516 ∧ a.nnrealDef_178 r.ω)
    (hc : ListStruct2 a aux_sym_2516 y e m₀ c) (h_step_42523 : nnrealEvalDef_2 V) (aux_sym_5417 : ∀ x : A.AuxStruct4, 0 ≤ aux_sym_4393 x)
    (h_step_21135 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : aux_sym_5167.AuxNs441 T.ι T.V} (hr : r ∈ T.rules) (x x' : aux_sym_7815 (E.AuxNs3967.aux_sym_6738 T))
    (hx : x.AuxNs366 (E.AuxNs3967.aux_sym_6738.AuxNs149 T m)) (hx' : x'.AuxNs366 (E.AuxNs3967.aux_sym_6738.AuxNs149 T m))
    (hw : aux_decl_877 x + aux_decl_877 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (auxDef_14116 c b)) ≤
      V.val (auxDef_14116 c ⟨0, 0, Pi.single β 1, 0⟩))
    (h_step_26491 : ((x.eval fun b => V.val (auxDef_14116 c b)) ⊔ (x'.eval fun b => V.val (auxDef_14116 c b))) ⊓
      V.val (auxDef_14116 c (G.AuxStruct286.aux_sym_23 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (auxDef_14116 c b))) :
    ((r.pl.map fun f => aux_sym_4393 (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        AuxStruct315.rel (x.eval fun b => V.val (auxDef_14116 c b)) (x'.eval fun b => V.val (auxDef_14116 c b)) ≤
      (r.pl.map fun f => A.B.normLogSumDef a.q (auxDef_6911 y s K r f) (x.eval fun b => V.val (auxDef_14116 c b))
          (x'.eval fun b => V.val (auxDef_14116 c b)) / (K.sig * K.J)).sum -
        a.auxDef_140 (c r.z) (x.eval fun b => V.val (auxDef_14116 c b)) / (K.sig * K.J) -
        a.auxDef_140 0 (x'.eval fun b => V.val (auxDef_14116 c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := aux_eq_zero_lem_556 aux_sym_6589 hc
  have hβ' : ∀ β, (x.map (auxDef_14116 c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [aux_sym_7815.eval_eq_lem_5, ← eq_of_nnreal_lem_459 hz]
    exact hβ β
  have h_step_50155 : ((x.map (auxDef_14116 c)).eval V.val ⊔ (x'.map (auxDef_14116 c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.aux_sym_788.aux_sym_73 β), r.γ * s.N⟩ ≤ (x'.map (auxDef_14116 c)).eval V.val := by
    rw [aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5, ← eq_of_nnreal_lem_459 hz]
    exact h_step_26491
  have hL := h_step_42523 (c r.z) r.ω (r.γ * s.N) (x.map (auxDef_14116 c)) (x'.map (auxDef_14116 c)) (hc.adm r.z)
    (hS r hr).2 (h_step_21135 r hr).1 (aux_eq_zero_lem_1309 aux_sym_6589 hc hr) (aux_lem_8470 hc.adm hx)
    (aux_lem_8470 hc.adm hx') (aux_le_lem_6089 hQ hw) hβ' h_step_50155
  rw [aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5] at hL
  have hW := eval_lem_6 (c := c) V x
  have hW' := eval_lem_6 (c := c) V x'
  have h_step_8510 := (K.S.aux_sym_8186.twist.aux_sym_9525 a.q a.Λ _ _ hW hW').1
  have h_step_1806 := (aux_le_lem_4879 hK hQ).1
  have aux_sym_3326 := mul_nonneg (hK.aux_lt_lem_457 2).le hK.aux_lt_lem_956.le
  have hlen := aux_sym_3753 r hr
  rcases aux_sym_7039 : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact aux_le_lem_10635 hK.aux_lem_27493 hK.aux_lt_lem_956 h_step_8510 hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [aux_sym_7039]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, h_step_16691⟩ := (h_step_21135 r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.aux_lem_27493.le
    obtain ⟨aux_sym_4939, aux_sym_7803⟩ := aux_le_lem_5329 s K f hx0
    have h_step_41509 : (0 : ℝ) ≤ auxDef_12023 s K f := Nat.cast_nonneg _
    have h_step_26212 := hK.aux_sym_9445.2.1
    have h_step_46906 := (h_step_45126 _ (auxDef_12023 s K f) (aux_lem_15948 aux_sym_6589 hr hf)).2
    have hix := (K.S.aux_sym_8186.len.index a.q (auxDef_6911 y s K r f) _ _ ⊥
      (aux_ne_zero_lem_604 hM aux_sym_6589 hr hf) hW hW').2.2
    have h_step_8996 := aux_le_lem_1307 hK hT aux_sym_6589 hr hf
    have h_step_11323 : (auxDef_12023 s K f : ℝ) * K.S.aux_sym_8911 ≤ K.Q * K.sig * K.S.aux_sym_8911 :=
      mul_le_mul_of_nonneg_right (aux_sym_4939.trans (mul_le_mul_of_nonneg_right h_step_16691 hK.aux_lem_27493.le)) h_step_26212
    have h_step_19785 := aux_le_lem_4270 hK
    obtain ⟨h_step_54353, hX1⟩ := aux_lem_3755 (x.eval fun b => V.val (auxDef_14116 c b))
      (x'.eval fun b => V.val (auxDef_14116 c b))
    exact aux_le_lem_3242 hK.aux_lem_27493 hK.aux_lt_lem_956 h_step_54353 hX1 (aux_sym_5417 _) h_step_41509 h_step_26212 aux_sym_7803 h_step_46906 hix hL
      (e' := 2 * (K.aux_sym_5656 2 * K.J)) (by linarith) (by linarith)
  · rw [aux_sym_7039] at hlen
    simp at hlen

def aux_decl_722 (V : a.AuxNs3819) (s : AuxNs4096.AuxStruct286) (m : ℕ) (hK : K.AuxNs2514)
    (hT : E.AuxNs3967.AuxNs327 T s m) (aux_sym_3753 : auxDef_2936 T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (h_step_45126 : auxDef_11627 K a.q M)
    (aux_sym_6589 : LogStruct6 T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ aux_sym_2516 ∧ a.nnrealDef_178 r.ω)
    (hc : ListStruct2 a aux_sym_2516 y e m₀ c) (htop : evalDef_22 V) (h_step_55425 : auxDef_12562 V) (hcon : nnrealDef_84 V)
    (h_step_42523 : nnrealEvalDef_2 V) (aux_sym_5417 : ∀ x : A.AuxStruct4, 0 ≤ aux_sym_4393 x)
    (h_step_21135 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.AuxNs3967.AuxNs1724 T s m (fun v l => aux_sym_4393 (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (auxDef_14116 c b)
  Ψ o S := a.auxDef_140 (optionDef_28 c o) S / (K.sig * K.J)
  io S S' := A.B.logDef_89 a.q S S' / (K.sig * K.J)
  aux_sym_9982 r f S S' := A.B.normLogSumDef a.q (auxDef_6911 y s K r f) S S' / (K.sig * K.J)
  eval_fld_2 x x' := div_nonneg (K.S.aux_sym_8186.twist.aux_sym_9525 a.q a.Λ _ _ (eval_lem_6 V x)
      (eval_lem_6 V x')).1 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956).le
  aux_sym_1447 r hr f hf S S' := by
    have hle := (K.S.aux_sym_8186.len.le a.q (auxDef_6911 y s K r f) S S' (aux_ne_zero_lem_604 hM aux_sym_6589 hr hf)).2
    rw [auxDef_6911, (h_step_45126 _ _ (aux_lem_15948 aux_sym_6589 hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((h_step_21135 r hr).2 f hf).2.1 hK.aux_lem_27493.le
    refine aux_le_lem_5248 hK.aux_lem_27493 hK.aux_lt_lem_956
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (aux_lem_3755 S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (aux_le_lem_5329 s K f hx0).1 (aux_sym_5417 _)
  aux_sym_7907 r hr f hf S S' S'' := aux_le_lem_10408 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      (K.S.aux_sym_8186.len.aux_sym_9805 a.q _ S S' S'' (aux_ne_zero_lem_604 hM aux_sym_6589 hr hf))
  aux_sym_3769 r hr f hf x x' S := aux_le_lem_3719 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      (K.S.aux_sym_8186.len.index a.q _ _ _ S (aux_ne_zero_lem_604 hM aux_sym_6589 hr hf) (eval_lem_6 V x)
        (eval_lem_6 V x')).1
  aux_sym_1935 r hr f hf x x' S := aux_le_lem_3719 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      (K.S.aux_sym_8186.len.index a.q _ _ _ S (aux_ne_zero_lem_604 hM aux_sym_6589 hr hf) (eval_lem_6 V x)
        (eval_lem_6 V x')).2.1
  top o x hx hw := by
    have h := htop (optionDef_28 c o) (x.map (auxDef_14116 c)) (aux_le_lem_1883 hc.adm o)
      (aux_lem_8470 hc.adm hx) (aux_le_lem_611 hQ hw)
    rw [aux_sym_7815.eval_eq_lem_5] at h
    exact aux_le_lem_3192 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      (mul_nonneg (hK.aux_lt_lem_457 2).le hK.aux_lt_lem_956.le) h (aux_le_lem_4879 hK hQ).1
  aux_sym_9525 o x x' := aux_le_lem_9305 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      (K.S.aux_sym_8186.twist.aux_sym_9525 a.q (a.mv (optionDef_28 c o) • a.Λ) _ _ (eval_lem_6 V x)
        (eval_lem_6 V x')).2 (aux_le_lem_4879 hK hQ).2
  aux_sym_10867 o b hb hf := aux_le_lem_9172 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956)
      (mul_nonneg (hK.aux_lt_lem_457 2).le hK.aux_lt_lem_956.le)
      (h_step_55425 (optionDef_28 c o) (auxDef_14116 c b) (aux_le_lem_1883 hc.adm o) (aux_lem_4059 hc.adm hb)
        (option_eq_zero_lem (aux_eq_zero_lem_556 aux_sym_6589 hc) hc.small o b hb hf)) (aux_le_lem_4879 hK hQ).1
  con r hr f hf := by
    obtain ⟨-, aux_sym_7039⟩ := h_step_21135 r hr
    obtain ⟨h_step_32633, hg0, h_step_16691⟩ := aux_sym_7039 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.aux_lem_27493.le
    obtain ⟨aux_sym_8036, hdvd⟩ := aux_ne_zero_lem_320 hM aux_sym_6589 hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (auxDef_12023 s K f) (f.g * s.N)
      (G.aux_sym_5 T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.aux_sym_788.aux_sym_73 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) h_step_32633 aux_sym_8036 hdvd (h_step_45126 _ _ (aux_lem_15948 aux_sym_6589 hr hf)).1 h_step_16691 (aux_le_lem_5329 s K f hx0).1
      (aux_le_lem_5329 s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← finset_mem_lem_27 (aux_eq_zero_lem_556 aux_sym_6589 hc) s f.ϖ f.g r.θ] at h
    exact aux_le_lem_1006 (mul_pos hK.aux_lem_27493 hK.aux_lt_lem_956) h (aux_le_lem_4879 hK hQ).1
  aux_sym_1049 r hr x x' hx hx' _ _ hw hβ h_step_26491 :=
    eval_sum_le_lem_2 V s m hK hT aux_sym_3753 hQ hM h_step_45126 aux_sym_6589 hS hc h_step_42523 aux_sym_5417 h_step_21135 hr x x' hx hx' hw hβ h_step_26491

end Laws

end AuxNs3569

open AuxNs3569 in
theorem aux_lem_5550 : auxDef_2561 := by
  intro h_step_6378 h_step_19888 A T K a V s m Q' M m₀ aux_sym_2516 y e c hK hT aux_sym_3753 hQ hM h_step_45126 aux_sym_6589 hS hc htop h_step_55425 hcon
    h_step_42523
  obtain ⟨-, -, -, h_step_21135, -⟩ := h_step_19888 T K s m hT hQ
  exact ⟨aux_decl_722 V s m hK hT aux_sym_3753 hQ hM h_step_45126 aux_sym_6589 hS hc htop h_step_55425 hcon h_step_42523
      (fun x => (h_step_6378 x x).1) h_step_21135,
    fun x => congrArg AuxStruct315.val (aux_sym_7815.eval_eq_lem_5 V.val (auxDef_14116 c) x).symm⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
