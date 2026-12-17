module
public import Proofs.Finset.FinsetCardOptionEqZero3

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

lemma aux_eq_lem_9053 {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, aux_sym_9419 (a · i))
    (hb : ∀ i, aux_sym_9419 (b · i)) (aux_sym_6589 : aux_sym_9419 v) (ho : aux_sym_9419 o) :
    aux_sym_5976 (10 * n + 5) fun x => aux_sym_294 (o x = aux_sym_294 (v x = 1 ∧ a x = b x)) := by
  have hA : ∀ i, aux_sym_9419 fun z : ι ⊕ Fin 2 → F => a (fun j => z (.inl j)) i := fun i => (ha i).aux_sym_9758 Sum.inl
  have hB : ∀ i, aux_sym_9419 fun z : ι ⊕ Fin 2 → F => b (fun j => z (.inl j)) i := fun i => (hb i).aux_sym_9758 Sum.inl
  have c1 := ZmodFinsetNs5.aux_iff_lem_1013 n hA hB ((Comp.aux_sym_9419.aux_sym_353 (.inr 0)).map fun _ => 0) (Comp.aux_sym_9419.aux_sym_353 (.inr 0))
  have c2 := ZmodFinsetNs5.aux_iff_lem_1013 n hA hB (aux_sym_6589.aux_sym_9758 Sum.inl) (Comp.aux_sym_9419.aux_sym_353 (.inr 1))
  have aux_sym_10146 := aux_sym_8141 (Comp.aux_sym_9419.aux_sym_353 (.inr 0 : ι ⊕ Fin 2)) (Comp.aux_sym_9419.aux_sym_353 (.inr 1)) (ho.aux_sym_9758 Sum.inl)
    fun e₁ e₂ o => (o = 1 ↔ e₁ ≠ 1 ∧ e₂ = 1)
  have := card_lem_40 (q := fun x => o x = aux_sym_294 (v x = 1 ∧ a x = b x)) (aux_lem_26413 (aux_lem_26413 c1 c2) aux_sym_10146)
    (fun x => ![aux_sym_294 (aux_sym_8261 (a x) < aux_sym_8261 (b x)), aux_sym_294 (aux_sym_8261 (a x) < aux_sym_8261 (b x) ∨ aux_sym_8261 (a x) = aux_sym_8261 (b x) ∧ v x = 1)]) (by
      intro x e
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [funext_iff, Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [aux_iff_lem_858, aux_iff_lem_858, aux_iff_lem_858, ← aux_injective_lem_145.eq_iff]
      have aux_sym_3145 : ¬ (0 : F) = 1 := zero_ne_one
      generalize aux_sym_8261 (a x) = A, aux_sym_8261 (b x) = B, v x = V, o x = O, e 0 = E₀, e 1 = E₁
      rcases lt_trichotomy A B with h | h | h
      · have h' : A ≠ B := h.ne
        tauto
      · have h' : ¬ A < B := by omega
        tauto
      · have h' : ¬ A < B := by omega
        have h'' : A ≠ B := by omega
        tauto)
  exact aux_lem_18852 this (by simp; omega)

namespace aux_sym_4874
variable (𝓛 : aux_sym_4874)
abbrev aux_sym_1921 := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.aux_sym_2428 ⊕ 𝓛.aux_sym_4462 × Fin 𝓛.b ⊕ Fin 𝓛.aux_sym_9152
abbrev aux_sym_3535 := ((𝓛.aux_sym_1921 ⊕ Option 𝓛.auxDef_232) ⊕ 𝓛.AuxNs1051) ⊕ Fin 𝓛.T

def auxDef_12399 (y : 𝓛.aux_sym_1921 → F) (ok : F) (rw : 𝓛.auxDef_232 → F) (ar : 𝓛.AuxNs1051 → F) (ad : zmodDef 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.auxDef_119 c rw (𝓛.auxDef_3822 c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def auxDef_12391 (rw : 𝓛.auxDef_232 → F) (ar : 𝓛.AuxNs1051 → F) (ad : zmodDef 𝓛.T) :
    𝓛.aux_sym_4462 × Fin 𝓛.b ⊕ (𝓛.aux_sym_4462 ⊕ 𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4644) × 𝓛.AuxNs3567 → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.auxDef_3805 rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.aux_sym_1921 → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.auxDef_232 → F}
  {ar : (ι → F) → 𝓛.AuxNs1051 → F} {ad : (ι → F) → zmodDef 𝓛.T}

lemma aux_lem_13738 (hrw : ∀ k, aux_sym_9419 (rw · k)) (aux_sym_5150 : ∀ k, aux_sym_9419 (ad · k)) (u k) :
    aux_sym_9419 fun x => 𝓛.auxDef_3805 (rw x) (ad x) u k := by
  rcases k with o | t | t
  · exact hrw _
  · exact aux_sym_5150 _
  · exact Comp.aux_sym_9419.const (ι := ι) (𝓛.cn u t)
lemma aux_lem_29132 (hrw : ∀ k, aux_sym_9419 (rw · k)) (aux_sym_9696 : ∀ k, aux_sym_9419 (ar · k)) (aux_sym_5150 : ∀ k, aux_sym_9419 (ad · k)) (c i k) :
    aux_sym_9419 fun x => 𝓛.auxDef_3822 c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | k
    · exact hrw _
    · exact Comp.aux_sym_9419.const (ι := ι) (aux_sym_7789 𝓛.b c t)
    · exact hrw _
  · exact aux_sym_9696 _
  · exact aux_sym_9696 _
  · exact aux_lem_13738 hrw aux_sym_5150 _ _
lemma aux_lem_16987 (hrw : ∀ k, aux_sym_9419 (rw · k)) (aux_sym_9696 : ∀ k, aux_sym_9419 (ar · k)) (aux_sym_5150 : ∀ k, aux_sym_9419 (ad · k)) (k) :
    aux_sym_9419 fun x => 𝓛.auxDef_12391 (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  · exact hrw _
  · exact aux_lem_13738 hrw aux_sym_5150 _ _
  · exact aux_sym_9696 _

lemma aux_eq_lem_7662 (c) {d : (ι → F) → 𝓛.aux_sym_8743 → 𝓛.AuxNs3567 → F} {z : (ι → F) → 𝓛.aux_sym_2428 → F} (hrw : ∀ k, aux_sym_9419 (rw · k))
    (hd : ∀ i k, aux_sym_9419 (d · i k)) (hz : ∀ k, aux_sym_9419 (z · k)) (k) :
    aux_sym_5976 (10 * 𝓛.b + 5) fun x => aux_sym_294 (z x k = 𝓛.auxDef_119 c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, a | t⟩
  · exact aux_lem_18852 (aux_sym_8141 (hz _) (hrw _) (hz (.inl k)) fun u w _ => u = w) (by omega)
  · cases a
    · exact aux_lem_18852 (aux_sym_8141 (hz _) (hz (.inr (i, .inl true))) (hz (.inr (i, .inl true)))
        fun u w _ => u = (aux_sym_294 (i.isLeft = true) : F) * w) (by omega)
    · exact aux_eq_lem_9053 (a := fun x t => d x i (.inl (some t))) (b := fun _ => aux_sym_7789 𝓛.b c)
        (fun t => hd i _) (fun t => Comp.aux_sym_9419.const (ι := ι) _) (hd i _) (hz _)
  · exact aux_lem_18852 (aux_sym_8141 (hz _) (hz (.inr (i, .inl true))) (hd i (.inr t)) fun u w r => u = w * r) (by omega)

lemma card_lem_146 (hy : ∀ k, aux_sym_9419 (y · k)) (h_step_6258 : aux_sym_9419 ok) (hrw : ∀ k, aux_sym_9419 (rw · k)) (aux_sym_9696 : ∀ k, aux_sym_9419 (ar · k))
    (aux_sym_5150 : ∀ k, aux_sym_9419 (ad · k)) :
    aux_sym_5976 (1 + ((𝓛.H + 1) * (card 𝓛.aux_sym_2428 * (10 * 𝓛.b + 5)) + (card 𝓛.aux_sym_4462 * 𝓛.b + 𝓛.aux_sym_9152)))
      fun x => aux_sym_294 (𝓛.auxDef_12399 (y x) (ok x) (rw x) (ar x) (ad x)) := by
  refine aux_lem_18852 (aux_lem_26413 (aux_sym_8141 h_step_6258 h_step_6258 h_step_6258 fun u _ _ => u = 1) (aux_lem_26413
    (card_lem_107 fun c => card_lem_107 fun k => aux_eq_lem_7662 c (d := fun x => 𝓛.auxDef_3822 c (rw x) (ad x) (ar x))
      (z := fun x k => y x (.inr (.inl (c, k)))) hrw (fun i k => aux_lem_29132 hrw aux_sym_9696 aux_sym_5150 c i k) (fun _ => hy _) k)
    (aux_lem_26413 (card_lem_107 fun q => card_lem_107 fun t => aux_sym_8141 (hy _) (hrw _) h_step_6258 fun u w _ => u = w)
      (card_lem_107 fun r => aux_sym_8141 (hy _) (hrw _) h_step_6258 fun u w _ => u = w)))) ?_
  simp
end
end aux_sym_4874

namespace aux_sym_3711
variable {𝓛 : aux_sym_4874} {p : aux_sym_3711 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.AuxNs149)
include hb ok

lemma aux_iff_lem_1269 (hψ : 𝓛.aux_decl_714) (g : zmodDef 𝓛.T) (y : 𝓛.aux_sym_1921 → F) :
    𝓛.auxDef_12399 y 1 (p.aux_decl_451 g) (p.aux_decl_423 g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.aux_sym_6388 c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.aux_sym_110 (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = aux_sym_294 (p.aux_sym_935 (g, .inr (.inl (r, false))) ≠ none) := by
  have ht : ∀ r, p.aux_decl_451 g (.inr (.inr (.inl (r, false)), none)) = aux_sym_294 (p.aux_sym_935 (g, .inr (.inl (r, false))) ≠ none) := by
    intro r
    simp only [aux_sym_3711.aux_decl_451, Sum.elim_inr]
    cases p.aux_sym_935 (g, .inr (.inl (r, false))) <;> simp [aux_sym_294]
  simp only [aux_sym_4874.auxDef_12399, true_and, aux_eq_lem_13659 ok, ht]
  exact and_congr_left' (forall_congr' fun c => p.aux_iff_lem_461 (aux_lem_14057 hb ok hψ c g) _)

lemma aux_eq_lem_10249 {Θ : (zmodDef 𝓛.T → 𝓛.aux_sym_4462 × Fin 𝓛.b ⊕ (𝓛.aux_sym_4462 ⊕ 𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4644) × 𝓛.AuxNs3567 → F) → aux_sym_7418}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : zmodDef 𝓛.T × 𝓛.aux_sym_4462 | aux_sym_8261 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : zmodDef 𝓛.T × 𝓛.aux_sym_4462, aux_sym_8261 (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = aux_sym_294 (∀ g p v, x g (.inr (.inr p, v)) = aux_sym_864 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : zmodDef 𝓛.T → 𝓛.AuxNs1051 → F) : Θ (fun g => 𝓛.auxDef_12391 (p.aux_decl_451 g) (ar g) g) = aux_sym_294 (ar = p.aux_decl_423) := by
  have hk : ∀ (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) t, 𝓛.auxDef_12391 (p.aux_decl_451 o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.aux_sym_110 o t :=
    fun o t => aux_eq_lem_13659 ok o.1 o.2 t
  rw [hΘ _ (fun γ => by simpa only [hk] using aux_le_lem_10488 hb ok γ) (fun o => by simpa only [hk] using aux_lt_lem_584 hb ok o)]
  refine aux_eq_lem_4920 ?_
  simp only [hk]
  constructor
  · intro h; funext g ⟨a, v⟩; exact h g a v
  · rintro rfl g a v; rfl
end aux_sym_3711

lemma aux_sym_4874.card_le_lem_377 (𝓛 : aux_sym_4874) (aux_sym_10106 : 𝓛.b ≤ 𝓛.T) : card 𝓛.auxDef_232 ≤ (𝓛.H + 1) * card 𝓛.aux_sym_2428 := by
  simp only [aux_sym_4874.auxDef_232, aux_sym_4874.aux_sym_2428, aux_sym_4874.aux_sym_8743, aux_sym_4874.AuxStruct65, aux_sym_4874.AuxStruct224, aux_sym_4874.aux_sym_4462, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
  have : ((𝓛.H + 1) * 𝓛.π + 𝓛.aux_sym_9152 * 2 + 𝓛.aux_sym_4055) * (𝓛.b + 1) ≤
      ((𝓛.H + 1) * (𝓛.π + 𝓛.aux_sym_4644 + 𝓛.aux_sym_9152 * 2 + 𝓛.aux_sym_4055)) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_9112)]
lemma aux_sym_4874.card_le_lem_25 (𝓛 : aux_sym_4874) : 𝓛.aux_sym_4644 + 𝓛.aux_sym_9152 ≤ card 𝓛.aux_sym_2428 := by
  simp only [aux_sym_4874.aux_sym_2428, aux_sym_4874.aux_sym_8743, aux_sym_4874.AuxStruct224, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith [Nat.zero_le (card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_899), Nat.zero_le (card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_9112)]

lemma aux_sym_4874.card_option_le_lem_7 {𝓛 : aux_sym_4874} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (aux_sym_10106 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.aux_sym_2428 + 1) + (c + 1) * (card 𝓛.aux_sym_4462 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.auxDef_232) < x ∧ card 𝓛.AuxNs1051 ≤ x ∧
      c * card 𝓛.aux_sym_4462 * (card 𝓛.AuxNs3567 + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.aux_sym_2428 * (10 * 𝓛.b + 5)) + (card 𝓛.aux_sym_4462 * 𝓛.b + 𝓛.aux_sym_9152)) ≤ x := by
  have hT : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow (by norm_num) _
  have key : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.aux_sym_2428 + 1) + (c + 1) * (card 𝓛.aux_sym_4462 + 1) →
      e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x := fun a e ha he => (Nat.mul_le_mul ha (he.trans hT)).trans h7
  have hR := 𝓛.card_le_lem_377 aux_sym_10106
  have hB := 𝓛.card_le_lem_25
  have aux_sym_6448 : card 𝓛.AuxNs3567 ≤ 4 * 𝓛.T := by
    simp only [aux_sym_4874.AuxNs3567, aux_sym_4874.AuxStruct224, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have aux_sym_2708 : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 := by
    have := Nat.pow_le_pow_left (show 𝓛.T + 1 ≤ 2 * 𝓛.T by omega) 4
    rw [mul_pow] at this; norm_num at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key (𝓛.k₀ + (𝓛.H + 1) * card 𝓛.aux_sym_2428 + 2) 1 (by nlinarith) (by nlinarith)
    simp only [Fintype.card_fin, Fintype.card_option]; omega
  · rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact key _ _ (by nlinarith) (by nlinarith)
  · exact key _ _ (by nlinarith) (by nlinarith)
  · have := key ((𝓛.H + 1) * card 𝓛.aux_sym_2428 + card 𝓛.aux_sym_4462 + 1) (10 * 𝓛.b + 6) (by nlinarith) (by nlinarith)
    nlinarith

theorem ne_of_card_lem_4 {𝓛 : aux_sym_4874} {x c : ℕ} (hψ : 𝓛.aux_decl_714) (hn : 𝓛.cardDef_81 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (aux_sym_10106 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.aux_sym_2428 + 1) + (c + 1) * (card 𝓛.aux_sym_4462 + 1)) * 𝓛.T ^ 5 ≤ x)
    (h_step_21241 : x ≤ 2 ^ 𝓛.T) : aux_sym_4497 (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : AuxNs405 𝓛 x) (y : zmodDef 𝓛.T → 𝓛.aux_sym_1921 → F) =>
      aux_sym_294 (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.aux_sym_8509 fun g k => y g (.inl k)).aux_sym_6388 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.aux_sym_8509 fun g k => y g (.inl k)).aux_sym_110 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          aux_sym_294 ((P.aux_sym_8509 fun g k => y g (.inl k)).aux_sym_935 (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨Θ, hΘ, h_step_42604⟩ := hn 𝓛.AuxNs3567
  obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858⟩ := 𝓛.card_option_le_lem_7 h5 aux_sym_10106 h7
  have hl := aux_sym_4497.aux_decl_367 (I := AuxNs405 𝓛 x) (T := 𝓛.T) (aux_sym_4874.card_lem_146 (ι := 𝓛.aux_sym_3535)
    (y := fun z k => z (.inl (.inl (.inl k)))) (ok := fun z => z (.inl (.inl (.inr none))))
    (rw := fun z r => z (.inl (.inl (.inr (some r))))) (ar := fun z a => z (.inl (.inr a)))
    (ad := fun z t => z (.inr t)) (fun _ => Comp.aux_sym_9419.aux_sym_353 _) (Comp.aux_sym_9419.aux_sym_353 _) (fun _ => Comp.aux_sym_9419.aux_sym_353 _)
    (fun _ => Comp.aux_sym_9419.aux_sym_353 _) (fun _ => Comp.aux_sym_9419.aux_sym_353 _))
  have hp := (aux_sym_4497.aux_decl_157 (I := AuxNs405 𝓛 x) hΘ).comp
    (fun (z : 𝓛.aux_sym_3535 → F) k => 𝓛.auxDef_12391 (fun r => z (.inl (.inl (.inr (some r))))) (fun a => z (.inl (.inr a)))
      (fun t => z (.inr t)) k)
    (aux_sym_4874.aux_lem_16987 (fun _ => Comp.aux_sym_9419.aux_sym_353 _) (fun _ => Comp.aux_sym_9419.aux_sym_353 _) (fun _ => Comp.aux_sym_9419.aux_sym_353 _))
  have h4 := (((hl.mul hp).aux_sym_6069 fun _ g => g).aux_sym_39).aux_sym_262 h5 (fun k : Fin 𝓛.k₀ => (.inl k : 𝓛.aux_sym_1921))
    (fun (P : AuxNs405 𝓛 x) κ p => aux_sym_294 (P.good fun g k => κ (g, k)) * p.2.elim 1 ((P.aux_sym_8509 fun g k => κ (g, k)).aux_decl_451 p.1))
    (fun P => P.fn) (by simpa using s1) h_step_21241
  refine aux_sym_4497.mono h4 ?_ ?_ ?_
  · have : 1 ≤ 𝓛.T ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [Fintype.card_fin, zero_add]
    have : 𝓛.T ≤ 𝓛.T ^ 2 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ x := by simp at s1; omega
    nlinarith
  · intro P y
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim]
    by_cases hg : P.good fun g k => y g (.inl k)
    · have h_step_6258 := P.ok _ hg
      simp only [aux_eq_lem_2840 hg, one_mul, mul_one]
      rw [Finset.sum_congr rfl fun b _ => by rw [aux_sym_3711.aux_eq_lem_10249 hb h_step_6258 h_step_42604 b, mul_comm], sum_eq_lem_921, prod_eq_lem_128]
      exact aux_eq_lem_4920 ⟨fun h => ⟨hg, fun g => (aux_sym_3711.aux_iff_lem_1269 hb h_step_6258 hψ g (y g)).1 (h g)⟩,
        fun h g => (aux_sym_3711.aux_iff_lem_1269 hb h_step_6258 hψ g (y g)).2 (h.2 g)⟩
    · simp only [aux_sym_7818 hg, zero_mul]
      rw [aux_sym_7818 fun h => hg h.1]
      refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ 0) ?_) _
      exact aux_sym_7818 fun h => zero_ne_one h.1

end
end aux_sym_4249.AuxNs385
