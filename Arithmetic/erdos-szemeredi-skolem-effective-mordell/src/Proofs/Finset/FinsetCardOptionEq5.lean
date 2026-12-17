module

public import Proofs.Finset.FinsetCardOptionEq6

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
  have w : ∀ t, aux_sym_9419 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have cmp := fun {ci : (ι ⊕ Bool → F) → F} (h : aux_sym_9419 ci) t => AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 n (fun i => (ha i).aux_sym_9758 Sum.inl)
    (fun i => (hb i).aux_sym_9758 Sum.inl) h (w t)
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413 (cmp (aux_sym_9419.const 0) false) (cmp (aux_sym_6589.aux_sym_9758 Sum.inl) true))
    (aux_sym_8141 (ho.aux_sym_9758 Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => aux_sym_294 (aux_sym_8261 (a x) < aux_sym_8261 (b x) ∨ aux_sym_8261 (a x) = aux_sym_8261 (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, aux_iff_lem_858,
    ← aux_injective_lem_145.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize aux_sym_8261 (a x) = A, aux_sym_8261 (b x) = B
  have : ¬ (0 : F) = 1 := zero_ne_one
  grind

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
  exacts [hrw _, aux_sym_5150 _, aux_sym_9419.const (𝓛.cn u t)]
lemma aux_lem_29132 (hrw : ∀ k, aux_sym_9419 (rw · k)) (aux_sym_9696 : ∀ k, aux_sym_9419 (ar · k)) (aux_sym_5150 : ∀ k, aux_sym_9419 (ad · k)) (c i k) :
    aux_sym_9419 fun x => 𝓛.auxDef_3822 c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, aux_sym_9419.const _, hrw _]
  exacts [aux_sym_9696 _, aux_sym_9696 _, aux_lem_13738 hrw aux_sym_5150 _ _]
lemma aux_lem_16987 (hrw : ∀ k, aux_sym_9419 (rw · k)) (aux_sym_9696 : ∀ k, aux_sym_9419 (ar · k)) (aux_sym_5150 : ∀ k, aux_sym_9419 (ad · k)) (k) :
    aux_sym_9419 fun x => 𝓛.auxDef_12391 (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, aux_lem_13738 hrw aux_sym_5150 _ _, aux_sym_9696 _]

lemma aux_eq_lem_7662 (c) {d : (ι → F) → 𝓛.aux_sym_8743 → 𝓛.AuxNs3567 → F} {z : (ι → F) → 𝓛.aux_sym_2428 → F} (hrw : ∀ k, aux_sym_9419 (rw · k))
    (hd : ∀ i k, aux_sym_9419 (d · i k)) (hz : ∀ k, aux_sym_9419 (z · k)) (k) :
    aux_sym_5976 (10 * 𝓛.b + 5) fun x => aux_sym_294 (z x k = 𝓛.auxDef_119 c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact aux_lem_18852 (aux_sym_8141 (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact aux_lem_18852 (aux_sym_8141 (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = aux_sym_294 i.isLeft * b) (by omega)
  · exact aux_eq_lem_9053 (fun t => hd i (.inl (some t))) (fun t => aux_sym_9419.const (aux_sym_7789 𝓛.b c t)) (hd _ _) (hz _)
  · exact aux_lem_18852 (aux_sym_8141 (hz _) (hz _) (hd _ _) fun a b c => a = b * c) (by omega)

lemma card_lem_146 (hy : ∀ k, aux_sym_9419 (y · k)) (h_step_6258 : aux_sym_9419 ok) (hrw : ∀ k, aux_sym_9419 (rw · k)) (aux_sym_9696 : ∀ k, aux_sym_9419 (ar · k))
    (aux_sym_5150 : ∀ k, aux_sym_9419 (ad · k)) :
    aux_sym_5976 (1 + ((𝓛.H + 1) * (card 𝓛.aux_sym_2428 * (10 * 𝓛.b + 5)) + (card 𝓛.aux_sym_4462 * 𝓛.b + 𝓛.aux_sym_9152)))
      fun x => aux_sym_294 (𝓛.auxDef_12399 (y x) (ok x) (rw x) (ar x) (ad x)) :=
  aux_lem_18852 (aux_lem_26413 (aux_sym_8141 h_step_6258 h_step_6258 h_step_6258 fun a _ _ => a = 1) (aux_lem_26413
    (card_lem_107 fun c => card_lem_107 fun k =>
      aux_eq_lem_7662 c hrw (aux_lem_29132 hrw aux_sym_9696 aux_sym_5150 c) (fun k => hy (.inr (.inl (c, k)))) k) (aux_lem_26413
    (card_lem_107 fun q => card_lem_107 fun t => aux_sym_8141 (hy _) (hrw _) h_step_6258 fun a b _ => a = b)
    (card_lem_107 fun r => aux_sym_8141 (hy _) (hrw _) h_step_6258 fun a b _ => a = b)))) (by simp)
end
end aux_sym_4874

namespace aux_sym_3711
variable {𝓛 : aux_sym_4874} {p : aux_sym_3711 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.AuxNs149)
include hb ok

lemma aux_iff_lem_1269 (hψ : 𝓛.aux_decl_714) (g : zmodDef 𝓛.T) (y : 𝓛.aux_sym_1921 → F) :
    𝓛.auxDef_12399 y 1 (p.aux_decl_451 g) (p.aux_decl_423 g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.aux_sym_6388 c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.aux_sym_110 (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = aux_sym_294 (p.aux_sym_935 (g, .inr (.inl (r, false))) ≠ none) := by
  have tag : ∀ u, p.aux_decl_451 g (.inr (u, none)) = aux_sym_294 (p.aux_sym_935 (g, u) ≠ none) := fun u => by
    simp only [aux_decl_451, Sum.elim_inr]
    rcases p.aux_sym_935 (g, u) with _ | c <;> simp
  simp only [aux_sym_4874.auxDef_12399, true_and, aux_eq_lem_13659 ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.aux_iff_lem_461 (aux_lem_14057 hb ok hψ c g) fun k => y (.inr (.inl (c, k))))

lemma aux_eq_lem_10249 {Θ : (zmodDef 𝓛.T → 𝓛.aux_sym_4462 × Fin 𝓛.b ⊕ (𝓛.aux_sym_4462 ⊕ 𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4644) × 𝓛.AuxNs3567 → F) → aux_sym_7418}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : zmodDef 𝓛.T × 𝓛.aux_sym_4462 | aux_sym_8261 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : zmodDef 𝓛.T × 𝓛.aux_sym_4462, aux_sym_8261 (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = aux_sym_294 (∀ g p v, x g (.inr (.inr p, v)) = aux_sym_864 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : zmodDef 𝓛.T → 𝓛.AuxNs1051 → F) : Θ (fun g => 𝓛.auxDef_12391 (p.aux_decl_451 g) (ar g) g) = aux_sym_294 (ar = p.aux_decl_423) := by
  have key : ∀ (o : zmodDef 𝓛.T × 𝓛.aux_sym_4462) t, 𝓛.auxDef_12391 (p.aux_decl_451 o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.aux_sym_110 o t :=
    fun o t => aux_eq_lem_13659 ok ..
  rw [hΘ _ (by simpa only [key] using aux_le_lem_10488 hb ok) (by simpa only [key] using aux_lt_lem_584 hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end aux_sym_3711

lemma aux_sym_4874.card_le_lem_377 (𝓛 : aux_sym_4874) (aux_sym_10106 : 𝓛.b ≤ 𝓛.T) : card 𝓛.auxDef_232 ≤ (𝓛.H + 1) * card 𝓛.aux_sym_2428 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.aux_sym_5425 = w, card 𝓛.aux_sym_899 = l, card 𝓛.aux_sym_9112 = s
  have a1 : ((𝓛.H + 1) * 𝓛.π + (𝓛.aux_sym_9152 * 2 + 𝓛.aux_sym_4055)) * (𝓛.b + 1) ≤
      (𝓛.H + 1) * (𝓛.π + (𝓛.aux_sym_4644 + (𝓛.aux_sym_9152 * 2 + 𝓛.aux_sym_4055))) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H * (𝓛.aux_sym_4644 + (𝓛.aux_sym_9152 * 2 + 𝓛.aux_sym_4055)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * w * s)]
lemma aux_sym_4874.card_le_lem_25 (𝓛 : aux_sym_4874) : 𝓛.aux_sym_4644 + 𝓛.aux_sym_9152 ≤ card 𝓛.aux_sym_2428 := by
  have : card 𝓛.aux_sym_8743 * 1 ≤ card 𝓛.aux_sym_8743 * card (Bool ⊕ 𝓛.AuxStruct224) := Nat.mul_le_mul_left _ Fintype.card_pos
  have : 𝓛.aux_sym_4644 + 𝓛.aux_sym_9152 ≤ card 𝓛.aux_sym_8743 := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.aux_sym_8743]; omega

lemma aux_sym_4874.card_option_le_lem_7 {𝓛 : aux_sym_4874} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (aux_sym_10106 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.aux_sym_2428 + 1) + (c + 1) * (card 𝓛.aux_sym_4462 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.auxDef_232) < x ∧ card 𝓛.AuxNs1051 ≤ x ∧
      c * card 𝓛.aux_sym_4462 * (card 𝓛.AuxNs3567 + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.aux_sym_2428 * (10 * 𝓛.b + 5)) + (card 𝓛.aux_sym_4462 * 𝓛.b + 𝓛.aux_sym_9152)) ≤ x := by
  have raw := 𝓛.card_le_lem_377 aux_sym_10106
  have aux_sym_5047 : 𝓛.aux_sym_4644 + 𝓛.aux_sym_9152 ≤ (𝓛.H + 1) * card 𝓛.aux_sym_2428 := 𝓛.card_le_lem_25.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec' : card 𝓛.AuxNs3567 ≤ 4 * 𝓛.T := by simp; omega
  have arr : card 𝓛.AuxNs1051 = (card 𝓛.aux_sym_4462 + 𝓛.aux_sym_4644) * card 𝓛.AuxNs3567 := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have aux_sym_2364 : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 :=
    (Nat.pow_le_pow_left (by omega : _ ≤ 2 * 𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow four_ne_zero _
  have aux_sym_7726 : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * card 𝓛.aux_sym_2428 + c * card 𝓛.aux_sym_4462 + card 𝓛.aux_sym_4462 + 2 → e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans aux_sym_7726)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H + 1) * card 𝓛.aux_sym_2428 + card 𝓛.aux_sym_4462 + 1) (10 * 𝓛.b + 6)
      (by omega) (by omega))⟩
  generalize (𝓛.H + 1) * card 𝓛.aux_sym_2428 = n, card 𝓛.aux_sym_4462 = w at *
  nlinarith [Nat.zero_le (w * 𝓛.b)]

theorem ne_of_card_lem_4 {𝓛 : aux_sym_4874} {x c : ℕ} (hψ : 𝓛.aux_decl_714) (hn : 𝓛.cardDef_81 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (aux_sym_10106 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.aux_sym_2428 + 1) + (c + 1) * (card 𝓛.aux_sym_4462 + 1)) * 𝓛.T ^ 5 ≤ x)
    (h_step_21241 : x ≤ 2 ^ 𝓛.T) : aux_sym_4497 (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : AuxNs405 𝓛 x) (y : zmodDef 𝓛.T → 𝓛.aux_sym_1921 → F) =>
      aux_sym_294 (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.aux_sym_8509 fun g k => y g (.inl k)).aux_sym_6388 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.aux_sym_8509 fun g k => y g (.inl k)).aux_sym_110 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          aux_sym_294 ((P.aux_sym_8509 fun g k => y g (.inl k)).aux_sym_935 (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858⟩ := aux_sym_4874.card_option_le_lem_7 h5 aux_sym_10106 h7
  obtain ⟨Θ, hΘ, h_step_49177⟩ := hn 𝓛.AuxNs3567
  have hrw : ∀ k, aux_sym_9419 fun z : 𝓛.aux_sym_3535 → F => z (.inl (.inl (.inr (some k)))) := fun _ => aux_sym_9419.aux_sym_353 _
  have aux_sym_9696 : ∀ k, aux_sym_9419 fun z : 𝓛.aux_sym_3535 → F => z (.inl (.inr k)) := fun _ => aux_sym_9419.aux_sym_353 _
  have aux_sym_5150 : ∀ k, aux_sym_9419 fun z : 𝓛.aux_sym_3535 → F => z (.inr k) := fun _ => aux_sym_9419.aux_sym_353 _
  have loc := aux_sym_4497.aux_decl_367 (T := 𝓛.T) (I := AuxNs405 𝓛 x) (aux_lem_18852 (aux_sym_4874.card_lem_146 (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 (.inl (.inl (.inr none)))) hrw aux_sym_9696 aux_sym_5150) aux_sym_9858)
  have psi := (aux_sym_4497.aux_decl_157 (I := AuxNs405 𝓛 x) (aux_sym_267.mono hΘ aux_sym_7098)).comp _ (aux_sym_4874.aux_lem_16987 hrw aux_sym_9696 aux_sym_5150)
  refine (aux_sym_4497.aux_sym_262 h5 ((psi.mul loc).aux_sym_6069 fun _ g => g).aux_sym_39 Sum.inl _ (fun P => P.fn) s1 h_step_21241).mono ?_ ?_ fun P y => ?_
  · have : x * 1 ≤ x * 𝓛.T ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have : 1 * 𝓛.T ≤ x * 𝓛.T ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, prod_eq_lem_128, Option.elim]
  by_cases hg : P.good fun g k => y g (.inl k)
  · simp only [hg, aux_eq_lem_14101, one_mul, aux_sym_3711.aux_eq_lem_10249 hb (P.ok _ hg) h_step_49177, sum_eq_lem_921, aux_sym_3711.aux_iff_lem_1269 hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, aux_eq_zero_lem_1899, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [aux_sym_7818 fun h => zero_ne_one (h 0).1, mul_zero]

end
end aux_sym_4249.AuxNs385
