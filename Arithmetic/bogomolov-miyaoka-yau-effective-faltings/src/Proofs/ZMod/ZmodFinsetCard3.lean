module

public import Proofs.Finset.FinsetCardOptionLe2
public import Proofs.Finset.FinsetCardSumLe7
import Proofs.Finset.FinsetCard12

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
set_option maxRecDepth 8000
variable {l a n aux_sym_1352 : ℕ} {𝓜 : aux_sym_10920 l} (e : ∀ k, 𝓜.aux_sym_6599 k ↪ Fin a) (cd : 𝓜.aux_sym_2821 → Fin aux_sym_1352 → F)
abbrev aux_sym_5898 (aux_sym_1352 l a n : ℕ) := Fin aux_sym_1352 ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def auxDef_274 (h_step_13632 : Fin aux_sym_1352 → F) (sh : Fin a × Fin l → F) (u : Fin a → aux_sym_7815 l) : aux_sym_7418 :=
  ∏ k, if h_step_13632 = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def aux_sym_3535 {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma iff_of_option_lem_5 {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0) (t : J → Option A)
    (v : J → V) : aux_sym_3535 (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  simp only [aux_sym_3535, Option.forall, Option.elim_none, Option.elim_some, ← hc, c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h : ∃ j, t j = some i then v h.choose else 0,
    fun i hi => dif_neg (not_exists.2 hi), fun j => ?_⟩, fun ⟨w, _, h⟩ => ?_⟩
  · rcases ht : t j with _ | i
    · exact (h.2 j).1 ht
    · have : ∃ j, t j = some i := ⟨j, ht⟩
      rw [Option.elim_some, dif_pos this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial, fun j e => by rw [← e]; rfl⟩, fun j => ⟨fun e => by rw [e]; rfl, fun j' e => by rw [e]⟩⟩

variable {aux_sym_9075 aux_sym_8519 : Type} [Fintype aux_sym_9075] [Fintype aux_sym_8519]
def aux_sym_9184 (aux_sym_4711 : aux_sym_9075 → aux_sym_5898 aux_sym_1352 l a n → F) (aux_sym_9054 : aux_sym_8519 → Fin n → F) (w : aux_sym_8519 → aux_sym_7815 l) : aux_sym_7418 :=
  ∑ u : aux_sym_9075 × Fin a → aux_sym_7815 l, aux_sym_294 (aux_sym_3535 (Sum.elim (fun j k => aux_sym_4711 j.1 (.inr (.inr (j.2, k)))) aux_sym_9054) (Sum.elim u w)) *
    ∏ j, auxDef_274 e cd (fun k => aux_sym_4711 j (.inl k)) (fun k => aux_sym_4711 j (.inr (.inl k))) fun r => u (j, r)

private lemma card_lem_126 [Val] {ι : Type} {s : ℕ} (h : ∀ k, aux_sym_1448 s (𝓜.base k)) (h_step_13632 : Fin aux_sym_1352 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → zmodDef l → ι) :
    aux_sym_5976 (card 𝓜.aux_sym_2821 + (card 𝓜.aux_sym_2821 * (5 * aux_sym_1352 + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.aux_sym_2821 * (10 * s))))) fun x =>
      auxDef_274 e cd (fun k => x (h_step_13632 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have h_step_39848 := aux_sym_6047.aux_decl_424 (g := fun (x : ι → F) k => aux_sym_294 ((fun i => x (h_step_13632 i)) = cd k)) fun k => aux_eq_lem_15559 h_step_13632 (cd k)
  have args := aux_sym_6047.aux_decl_151 fun r => aux_lem_14206 (ι := ι ⊕ 𝓜.aux_sym_2821) (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := card_prod_lem_3 fun k => aux_lem_18076 ((ι ⊕ 𝓜.aux_sym_2821) ⊕ Fin a × zmodDef l) _ _ _ (aux_sym_9419.aux_sym_353 (.inl (.inr k)))
    (aux_lem_20789 (h k) fun p => .inr (e k p.1, p.2))
  refine (h_step_39848.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [auxDef_274, Sum.elim_inl, Sum.elim_inr, aux_sym_9302]

private lemma of_card_lem_31 [Val] {ι : Type} {s q : ℕ} (h : ∀ k, aux_sym_1448 s (𝓜.base k)) (h_step_13632 : Fin aux_sym_1352 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → zmodDef l → ι) (h2 : card 𝓜.aux_sym_2821 + aux_sym_1352 ≤ q) (h3 : a + 999 ≤ q)
    (h_step_54981 : 1000 ≤ q) (h4 : l ≤ q) (aux_sym_10106 : 2 ^ l ≤ s) : aux_sym_5976 (s * q ^ 25) fun x =>
      auxDef_274 e cd (fun k => x (h_step_13632 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  refine aux_lem_18852 (card_lem_126 e cd h h_step_13632 sh u) ?_
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  have hk : 5 * aux_sym_1352 + 1 ≤ q ^ 2 := by nlinarith
  have h_step_39848 : card 𝓜.aux_sym_2821 + card 𝓜.aux_sym_2821 * (5 * aux_sym_1352 + 1) ≤ s * q ^ 5 :=
    le_trans (le_trans (by pb) (aux_sym_2007 (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2 ^ l = L at *
  nb

private lemma of_card_lem_14 [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, aux_sym_1448 s (𝓜.base k))
    (aux_sym_4711 : aux_sym_9075 → aux_sym_5898 aux_sym_1352 l a n → ι) (aux_sym_9054 : aux_sym_8519 → Fin n → ι) (w : aux_sym_8519 → zmodDef l → ι) (hi : card aux_sym_9075 ≤ N) (ho : card aux_sym_8519 ≤ N)
    (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2) (h2 : card 𝓜.aux_sym_2821 + aux_sym_1352 ≤ q) (h3 : a + 999 ≤ q)
    (h_step_54981 : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l) (aux_sym_10106 : 2 ^ l ≤ s) : aux_sym_5976 (N * (s * q ^ 50)) fun x =>
      aux_sym_9184 e cd (fun j k => x (aux_sym_4711 j k)) (fun j k => x (aux_sym_9054 j k)) fun j k => x (w j k) := by
  have aux_sym_10824 : card (Option (aux_sym_9075 × Fin a ⊕ aux_sym_8519)) ≤ N * (a + 2) := by simp; nlinarith
  have cons := aux_lem_30474 (ι ⊕ (aux_sym_9075 × Fin a) × zmodDef l) _ (Fin n) (zmodDef l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (aux_sym_4711 j.1 (.inr (.inr (j.2, k)))))) fun j k => x (.inl (aux_sym_9054 j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j, p))) fun j p => x (.inl (w j p)))) (aux_sym_10824.trans hσ)
    (by rintro (_ | _ | _) _; exacts [aux_sym_9419.const _, aux_sym_9419.aux_sym_353 _, aux_sym_9419.aux_sym_353 _])
    (by rintro (_ | _ | _) _; exacts [aux_sym_9419.const _, aux_sym_9419.aux_sym_353 _, aux_sym_9419.aux_sym_353 _])
  have h_step_27457 := card_prod_lem_3 fun j => of_card_lem_31 (ι := ι ⊕ (aux_sym_9075 × Fin a) × zmodDef l) e cd h (fun k => .inl (aux_sym_4711 j (.inl k)))
    (fun k => .inl (aux_sym_4711 j (.inr (.inl k)))) (fun r p => .inr ((j, r), p)) h2 h3 h_step_54981 h4 aux_sym_10106
  refine (card_sum_lem_7 (cons.mul h_step_27457)).mono ?_ fun x => by rw [aux_sym_9184, ← sum_eq_lem_59]; rfl
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = L at *
  have h_step_26737 := le_refl (s * q ^ 25)
  calc _ ≤ N * a * L + (1000 * (N * (a + 2)) * (n + L + 1) * (σ + 1) ^ 2 + N * (s * q ^ 25)) := by gcongr
    _ = N * (a * L + (1000 * (a + 2) * (n + L + 1) * (σ + 1) ^ 2 + s * q ^ 25)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nb)

private lemma aux_sym_4073 (hc : cd.Injective) (h_step_13632 sh u) :
    auxDef_274 e cd h_step_13632 sh u = 1 ∨ ∃ k x, auxDef_274 e cd h_step_13632 sh u = 𝓜.base k x := by
  by_cases h : ∃ k, h_step_13632 = cd k
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, _, by simp only [auxDef_274, hc.eq_iff, Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩)

private lemma aux_lem_22645 {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, AuxNs6840 lo hi (𝓜.base k x)) (aux_sym_4711 : aux_sym_9075 → aux_sym_5898 aux_sym_1352 l a n → F)
    (aux_sym_9054 : aux_sym_8519 → Fin n → F) (w : aux_sym_8519 → aux_sym_7815 l) : AuxNs6840 lo hi (aux_sym_9184 e cd aux_sym_4711 aux_sym_9054 w) := by
  refine AuxNs6840.aux_sym_39 fun u _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun j _ => ?_)
  rcases aux_sym_4073 e cd hc _ _ _ with h1 | ⟨k, x, h1⟩ <;> rw [h1]
  exacts [AuxNs5954.aux_sym_62.aux_sym_2, h k x]

private lemma card_le_lem_216 {D aux_sym_1403 : ℕ} (hc : cd.Injective) (h : ∀ k x, aux_sym_2804 D (𝓜.base k x) ≤ 2 ^ aux_sym_1403)
    (aux_sym_4711 : aux_sym_9075 → aux_sym_5898 aux_sym_1352 l a n → F) (aux_sym_9054 : aux_sym_8519 → Fin n → F) (w : aux_sym_8519 → aux_sym_7815 l) :
    aux_sym_2804 D (aux_sym_9184 e cd aux_sym_4711 aux_sym_9054 w) ≤ 2 ^ (card aux_sym_9075 * (a * 2 ^ l + aux_sym_1403)) := by
  have h_step_30497 : ∀ h_step_13632 sh u, aux_sym_2804 D (auxDef_274 e cd h_step_13632 sh u) ≤ 2 ^ aux_sym_1403 := fun h_step_13632 sh u => by
    rcases aux_sym_4073 e cd hc h_step_13632 sh u with h1 | ⟨k, x, h1⟩ <;> rw [h1]
    exacts [aux_eq_lem_15970.trans_le (one_le_pow₀ one_le_two), h k x]
  have term : ∀ (p : Prop) (f : aux_sym_9075 → aux_sym_7418), (∀ j, aux_sym_2804 D (f j) ≤ 2 ^ aux_sym_1403) →
      aux_sym_2804 D (aux_sym_294 p * ∏ j, f j) ≤ 2 ^ (card aux_sym_9075 * aux_sym_1403) := fun p f hf =>
    calc _ ≤ aux_sym_2804 D (aux_sym_294 p) * aux_sym_2804 D (∏ j, f j) := aux_le_lem_1846
      _ ≤ 1 * ∏ _j : aux_sym_9075, (2 : ℝ) ^ aux_sym_1403 := mul_le_mul (aux_le_lem_3759 p)
          ((prod_le_of_finset_lem_17 _ _).trans (prod_le_prod₀ (fun j _ => aux_sym_6881 _ _) fun j _ => hf j))
          (aux_sym_6881 _ _) zero_le_one
      _ = _ := by simp [← pow_mul, mul_comm]
  refine (sum_le_of_finset_lem_74 _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => h_step_30497 _ _ _).trans_eq ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring

private lemma aux_eq_lem_673 (h0 : ∀ k, cd k ≠ 0) : aux_sym_9184 e cd (0 : aux_sym_9075 → aux_sym_5898 aux_sym_1352 l a n → F) (0 : aux_sym_8519 → Fin n → F) 0 = 1 := by
  have h_step_29300 : ∀ sh u, auxDef_274 e cd (fun _ => 0) sh u = 1 := fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have aux_sym_7755 : ∀ u : aux_sym_9075 × Fin a → aux_sym_7815 l, aux_sym_3535 (Sum.elim (fun (_ : aux_sym_9075 × Fin a) (_ : Fin n) => (0 : F)) (0 : aux_sym_8519 → Fin n → F))
      (Sum.elim u (0 : aux_sym_8519 → aux_sym_7815 l)) ↔ u = 0 := fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [aux_sym_9184, Pi.zero_apply, h_step_29300, aux_sym_7755]
  exact (sum_eq_lem_921 0 _).trans prod_const_one

variable (J M γ : ℕ)
abbrev auxDef_9078 := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev auxDef_3888 := Σ p : auxDef_9078 J M, Fin (2 ^ p.1.1 * 1)
abbrev aux_sym_567 (aux_sym_1352 l a : ℕ) := auxDef_9078 J M × Bool × Fin (2 ^ J * γ + 1) × aux_sym_5898 aux_sym_1352 l a J
end
noncomputable section
variable {l a aux_sym_1352 : ℕ} {𝓜 : aux_sym_10920 l} (e : ∀ k, 𝓜.aux_sym_6599 k ↪ Fin (a + 1)) (cd : 𝓜.aux_sym_2821 → Fin aux_sym_1352 → F) (J M γ : ℕ)
def aux_sym_7342 (x : aux_sym_567 J M γ aux_sym_1352 l (a + 1) ⊕ auxDef_3888 J M × zmodDef l → F) : aux_sym_7418 :=
  ∏ p : auxDef_9078 J M, aux_sym_9184 e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_eq_lem_559 (h : J ≤ M) (t : ℕ) : ∑ p : auxDef_9078 J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have cls : ∀ j : Fin (J + 1), ∑ _p : Fin (2 ^ (M - j)), 2 ^ j.1 * t = 2 ^ M * t := fun j => by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma, cls]
  simp [mul_assoc]
lemma card_eq_lem_138 (h : J ≤ M) : card (auxDef_3888 J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin, mul_one] using sum_eq_lem_559 h 1
lemma card_le_lem_50 (h : J ≤ M) :
    card (aux_sym_567 J M γ aux_sym_1352 l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (aux_sym_1352 + a * (l + J)) := by
  have aux_sym_7738 : card (auxDef_9078 J M) ≤ card (auxDef_3888 J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p, 0, by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod, mul_assoc _ (2 * _), ← card_eq_lem_138 h]
  exact Nat.mul_le_mul aux_sym_7738 (by simp [mul_assoc, mul_add a])
lemma aux_eq_lem_5378 (h0 : ∀ k, cd k ≠ 0) : aux_sym_7342 e cd J M γ 0 = 1 := prod_eq_one fun p _ => aux_eq_lem_673 e cd h0
theorem of_card_lem_64 [Val] {s q : ℕ} (h : ∀ k, aux_sym_1448 s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ) (h1 : 2 ^ J * γ ≤ 2 ^ l)
    (h2 : card 𝓜.aux_sym_2821 + aux_sym_1352 ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q) (h5 : J ≤ l) (aux_sym_10106 : 2 ^ l ≤ s) :
    aux_sym_5976 ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (aux_sym_7342 e cd J M γ) := by
  have : Nonempty (aux_sym_567 J M γ aux_sym_1352 l (a + 1) ⊕ auxDef_3888 J M × zmodDef l) :=
    ⟨.inr (⟨⟨0, 0, by positivity⟩, 0, by positivity⟩, 0)⟩
  have aux_sym_5952 : J ≤ 2 ^ l := h5.trans Nat.lt_two_pow_self.le
  have aux_sym_7415 : ∀ p : auxDef_9078 J M, 2 ^ p.1.1 * γ * (a + 1 + 2) ≤ 2 ^ (l + q) := fun p => by
    have := Nat.mul_le_mul_right γ (aux_decl_287 (by omega : p.1.1 ≤ J))
    have := Nat.lt_two_pow_self (n := q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine aux_lem_18852 (aux_sym_5976.aux_sym_5300 fun p : auxDef_9078 J M => of_card_lem_14 e cd h (N := 2 ^ p.1.1 * γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (aux_sym_7415 p) (by nlinarith) h2 (by omega) (by omega) h4 aux_sym_5952 aux_sym_10106) ?_
  simp only [mul_assoc (2 ^ _) γ, sum_eq_lem_559 hM, mul_assoc _ γ, le_refl]
theorem aux_le_lem_184 {D aux_sym_1403 lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, aux_sym_2804 D (𝓜.base k x) ≤ 2 ^ aux_sym_1403 ∧ AuxNs6840 lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) : aux_sym_2804 D (aux_sym_7342 e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + aux_sym_1403)) ∧
      AuxNs6840 lo hi (aux_sym_7342 e cd J M γ x) := by
  refine ⟨(prod_le_of_finset_lem_17 _ _).trans ?_, AuxNs6840.aux_decl_100 fun p _ => aux_lem_22645 e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => aux_sym_6881 _ _) fun p _ => card_le_lem_216 e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum, Fintype.card_fin, mul_assoc (2 ^ _) γ, sum_eq_lem_559 hM, mul_assoc _ γ]

end
end aux_sym_4249.AuxNs385
