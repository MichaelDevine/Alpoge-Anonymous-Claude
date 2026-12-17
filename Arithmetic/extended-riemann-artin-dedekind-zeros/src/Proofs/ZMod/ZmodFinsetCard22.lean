module

public import Proofs.Finset.FinsetCardOptionLe2
public import Proofs.ZMod.ZmodFinsetCardLe13
import Proofs.Finset.FinsetCard38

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
lemma iff_of_option_lem_5 {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0)
    (t : J → Option A)
    (v : J → V) : aux_sym_3535 (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  have e1 : ∀ j : Option J, j.elim 0 (fun j => c (t j)) = c (j.bind t) := by
    rintro (_ | j) <;> simp [hc]
  constructor
  · intro h
    refine ⟨fun i => if hi : ∃ j, t j = some i then v hi.choose else 0,
      fun i hi => dif_neg fun ⟨j, hj⟩ => hi j hj, fun j => ?_⟩
    cases aux_sym_3332 : t j with
    | none => simpa using h (some j) none (by simp [aux_sym_3332, hc])
    | some i =>
      have hi : ∃ j, t j = some i := ⟨j, aux_sym_3332⟩
      simp only [Option.elim_some, dif_pos hi]
      exact h (some j) (some hi.choose) (by simp [aux_sym_3332, hi.choose_spec])
  · rintro ⟨w, -, hw⟩ j j' h
    have e2 : ∀ j : Option J, j.elim 0 v = (j.bind t).elim 0 w := by
      rintro (_ | j) <;> simp [hw]
    simp only [e1, c.injective.eq_iff] at h
    rw [e2, e2, h]

variable {aux_sym_9075 aux_sym_8519 : Type} [Fintype aux_sym_9075] [Fintype aux_sym_8519]
def aux_sym_9184 (aux_sym_4711 : aux_sym_9075 → aux_sym_5898 aux_sym_1352 l a n → F) (aux_sym_9054 : aux_sym_8519 → Fin n → F) (w : aux_sym_8519 → aux_sym_7815 l) : aux_sym_7418 :=
  ∑ u : aux_sym_9075 × Fin a → aux_sym_7815 l, aux_sym_294 (aux_sym_3535 (Sum.elim (fun j k => aux_sym_4711 j.1 (.inr (.inr (j.2, k)))) aux_sym_9054)
      (Sum.elim u w)) *
    ∏ j, auxDef_274 e cd (fun k => aux_sym_4711 j (.inl k)) (fun k => aux_sym_4711 j (.inr (.inl k))) fun r => u (j, r)

private lemma card_lem_126 [Val] {ι : Type} {s : ℕ} (h : ∀ k, aux_sym_1448 s (𝓜.base k)) (h_step_13632 : Fin aux_sym_1352 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → zmodDef l → ι) :
    aux_sym_5976 (card 𝓜.aux_sym_2821 + (card 𝓜.aux_sym_2821 * (5 * aux_sym_1352 + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.aux_sym_2821 * (10 * s)))))
    fun x =>
      auxDef_274 e cd (fun k => x (h_step_13632 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have h_step_39848 := aux_sym_6047.aux_decl_424 fun k => aux_eq_lem_15559 h_step_13632 (cd k)
  have args := aux_sym_6047.aux_decl_151 fun r => aux_lem_14206 (ι := ι ⊕ 𝓜.aux_sym_2821)
    (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := card_prod_lem_3 fun k => aux_lem_18076 _ _ _
    (fun z : (ι ⊕ 𝓜.aux_sym_2821) ⊕ Fin a × zmodDef l → F => z (.inl (.inr k))) (aux_sym_9419.aux_sym_353 _)
    (aux_lem_20789 (h k) fun aux_sym_5381 : 𝓜.aux_sym_6599 k × zmodDef l => .inr (e k aux_sym_5381.1, aux_sym_5381.2))
  refine (h_step_39848.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [auxDef_274]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : (fun i => x (h_step_13632 i)) = cd k <;> simp [hk]

private lemma of_card_lem_31 [Val] {ι : Type} {s q : ℕ} (h : ∀ k, aux_sym_1448 s (𝓜.base k)) (h_step_13632 : Fin aux_sym_1352 → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → zmodDef l → ι) (h2 : card 𝓜.aux_sym_2821 + aux_sym_1352 ≤ q) (h3 : a + 999 ≤ q)
    (h_step_54981 : 1000 ≤ q) (h4 : l ≤ q) (aux_sym_10106 : 2 ^ l ≤ s) : aux_sym_5976 (s * q ^ 25) fun x =>
      auxDef_274 e cd (fun k => x (h_step_13632 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  refine aux_lem_18852 (card_lem_126 e cd h h_step_13632 sh u) ?_
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow aux_sym_10106
  have hK : card 𝓜.aux_sym_2821 ≤ s * q ^ 1 := by nlinarith
  have aux_sym_8713 : 5 * aux_sym_1352 + 1 ≤ q ^ 2 := by nlinarith
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  generalize 2 ^ l = t at *
  refine aux_le_lem_186 (aux_le_lem_2300 hK (aux_le_lem_2300 (aux_sym_4977 hK aux_sym_8713) (aux_le_lem_2300 (aux_sym_8017 (aux_sym_6918 aux_sym_10106) (aux_le_lem_6887 (by omega)))
    (aux_le_lem_2300 (aux_sym_8017 (aux_sym_4977 (aux_sym_4977 (aux_sym_8017 (aux_le_lem_2300 (aux_sym_6918 aux_sym_10106) (aux_sym_6918 aux_sym_10106)) (aux_le_lem_6887 h_step_54981)) hl) (aux_le_lem_9658 2 hl)) (aux_le_lem_6887 (by omega)))
      (aux_sym_8017 (aux_sym_8017 (aux_sym_6918 le_rfl) (aux_le_lem_6887 (by omega))) (aux_le_lem_6887 (by omega))))))) (by omega)

private lemma of_card_lem_14 [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, aux_sym_1448 s (𝓜.base k))
    (aux_sym_4711 : aux_sym_9075 → aux_sym_5898 aux_sym_1352 l a n → ι) (aux_sym_9054 : aux_sym_8519 → Fin n → ι) (w : aux_sym_8519 → zmodDef l → ι) (hi : card aux_sym_9075 ≤ N)
    (ho : card aux_sym_8519 ≤ N) (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2)
    (h2 : card 𝓜.aux_sym_2821 + aux_sym_1352 ≤ q) (h3 : a + 999 ≤ q) (h_step_54981 : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l)
    (aux_sym_10106 : 2 ^ l ≤ s) : aux_sym_5976 (N * (s * q ^ 50)) fun x =>
      aux_sym_9184 e cd (fun j k => x (aux_sym_4711 j k)) (fun j k => x (aux_sym_9054 j k)) fun j k => x (w j k) := by
  have cons := aux_lem_30474 (ι ⊕ (aux_sym_9075 × Fin a) × zmodDef l) (Option (aux_sym_9075 × Fin a ⊕ aux_sym_8519)) (Fin n) (zmodDef l) σ
    (fun y j => j.elim 0 (Sum.elim (fun aux_sym_10170 k => y (.inl (aux_sym_4711 aux_sym_10170.1 (.inr (.inr (aux_sym_10170.2, k))))))
      fun o k => y (.inl (aux_sym_9054 o k))))
    (fun y j => j.elim 0 (Sum.elim (fun aux_sym_10170 p => y (.inr (aux_sym_10170, p))) fun o p => y (.inl (w o p))))
    (by simp; nlinarith [Nat.mul_le_mul_right a hi])
    (by rintro (_ | (_ | _)) k <;> first | exact aux_sym_9419.const 0 | exact aux_sym_9419.aux_sym_353 _)
    (by rintro (_ | (_ | _)) p <;> first | exact aux_sym_9419.const 0 | exact aux_sym_9419.aux_sym_353 _)
  have ops := card_prod_lem_3 fun j : aux_sym_9075 => of_card_lem_31 e cd (ι := ι ⊕ (aux_sym_9075 × Fin a) × zmodDef l) h
    (fun k => .inl (aux_sym_4711 j (.inl k))) (fun k => .inl (aux_sym_4711 j (.inr (.inl k))))
    (fun r p => .inr ((j, r), p)) h2 h3 h_step_54981 h4 aux_sym_10106
  refine (card_sum_lem_7 (aux_sym_5976.mul cons ops)).mono ?_ fun x => by
    rw [aux_sym_9184, ← sum_eq_lem_59 (A := aux_sym_9075 × Fin a) (B := zmodDef l)]; rfl
  have e1 : card aux_sym_9075 * a + card aux_sym_8519 + 1 ≤ N * (a + 2) := by nlinarith [Nat.mul_le_mul_right a hi]
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow aux_sym_10106
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  calc _ ≤ N * a * 2 ^ l + (1000 * (N * (a + 2)) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 +
        N * (s * q ^ 25)) := by gcongr
    _ = N * (a * 2 ^ l + 1000 * (a + 2) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 + s * q ^ 25) := by ring
    _ ≤ N * (s * q ^ 50) := Nat.mul_le_mul_left _ (by
      generalize 2 ^ l = t at *
      exact aux_le_lem_186 (aux_le_lem_2300 (aux_le_lem_2300 (aux_sym_8017 (aux_sym_6918 aux_sym_10106) (aux_le_lem_6887 (by omega))) (aux_sym_4977 (aux_sym_8017 (aux_le_lem_2300 (aux_le_lem_2300 (aux_sym_6918 (by omega))
        (aux_sym_6918 aux_sym_10106)) (aux_sym_6918 hs1)) (aux_lem_1546 (aux_le_lem_6887 h_step_54981) (aux_le_lem_6887 (by omega)))) (aux_le_lem_9658 2 hσ')))
        (aux_sym_4977 (aux_sym_6918 le_rfl) le_rfl)) (by omega))

private lemma aux_sym_4073 (hc : cd.Injective) (h_step_13632 sh u) :
    auxDef_274 e cd h_step_13632 sh u = 1 ∨ ∃ k x, auxDef_274 e cd h_step_13632 sh u = 𝓜.base k x := by
  unfold auxDef_274
  by_cases h : ∃ k, h_step_13632 = cd k
  · obtain ⟨k, hk⟩ := h
    exact .inr ⟨k, _, (Fintype.prod_eq_single k fun k' hk' =>
      if_neg fun h' => hk' (hc (h'.symm.trans hk))).trans (if_pos hk)⟩
  · exact .inl (prod_eq_one fun k _ => if_neg fun h' => h ⟨k, h'⟩)

private lemma aux_lem_22645 {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, AuxNs6840 lo hi (𝓜.base k x))
    (aux_sym_4711 : aux_sym_9075 → aux_sym_5898 aux_sym_1352 l a n → F)
    (aux_sym_9054 : aux_sym_8519 → Fin n → F) (w : aux_sym_8519 → aux_sym_7815 l) : AuxNs6840 lo hi (aux_sym_9184 e cd aux_sym_4711 aux_sym_9054 w) := by
  have hs : ∀ h_step_13632 sh u, AuxNs6840 lo hi (auxDef_274 e cd h_step_13632 sh u) := fun h_step_13632 sh u => by
    rcases aux_sym_4073 e cd hc h_step_13632 sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [AuxNs5954.aux_sym_62.aux_sym_2, h k x]
  unfold aux_sym_9184
  exact AuxNs6840.aux_sym_39 fun u _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun j _ => hs _ _ _)

private lemma card_le_lem_216 {D aux_sym_1403 : ℕ} (hc : cd.Injective) (h : ∀ k x, aux_sym_2804 D (𝓜.base k x) ≤ 2 ^ aux_sym_1403)
    (aux_sym_4711 : aux_sym_9075 → aux_sym_5898 aux_sym_1352 l a n → F) (aux_sym_9054 : aux_sym_8519 → Fin n → F) (w : aux_sym_8519 → aux_sym_7815 l) :
    aux_sym_2804 D (aux_sym_9184 e cd aux_sym_4711 aux_sym_9054 w) ≤ 2 ^ (card aux_sym_9075 * (a * 2 ^ l + aux_sym_1403)) := by
  have hs : ∀ h_step_13632 sh u, aux_sym_2804 D (auxDef_274 e cd h_step_13632 sh u) ≤ 2 ^ aux_sym_1403 := fun h_step_13632 sh u => by
    rcases aux_sym_4073 e cd hc h_step_13632 sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [by rw [aux_eq_lem_15970]; exact one_le_pow₀ one_le_two, h k x]
  unfold aux_sym_9184
  refine (sum_le_of_finset_lem_74 _ _).trans
    ((sum_le_card_nsmul _ _ (2 ^ (card aux_sym_9075 * aux_sym_1403)) fun u _ => ?_).trans ?_)
  · refine aux_le_lem_1846.trans ((mul_le_of_le_one_left (aux_sym_6881 _ _) (aux_le_lem_3759 _)).trans ?_)
    refine (prod_le_of_finset_lem_17 _ _).trans
      ((prod_le_prod₀ (fun j _ => aux_sym_6881 _ _) fun j _ => hs _ _ _).trans ?_)
    rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · rw [card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_add]
    apply le_of_eq
    congr 1
    ring

private lemma aux_eq_lem_673 (h0 : ∀ k, cd k ≠ 0) :
    aux_sym_9184 e cd (0 : aux_sym_9075 → aux_sym_5898 aux_sym_1352 l a n → F) (0 : aux_sym_8519 → Fin n → F) 0 = 1 := by
  rw [aux_sym_9184, Fintype.sum_eq_single 0 fun u hu => by
    rw [aux_sym_7818, zero_mul]; exact fun h => hu (funext fun j => h (some (.inl j)) none rfl),
    aux_eq_lem_2840, one_mul]
  · exact prod_eq_one fun j _ => prod_eq_one fun k _ => if_neg fun h => h0 k h.symm
  · intro j j' _
    rcases j with _ | (_ | _) <;> rcases j' with _ | (_ | _) <;> rfl

variable (J M γ : ℕ)
abbrev auxDef_9078 := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev auxDef_3888 := Σ p : auxDef_9078 J M, Fin (2 ^ p.1.1 * 1)
abbrev aux_sym_567 (aux_sym_1352 l a : ℕ) := auxDef_9078 J M × Bool × Fin (2 ^ J * γ + 1) × aux_sym_5898 aux_sym_1352 l a J
end
noncomputable section
variable {l a aux_sym_1352 : ℕ} {𝓜 : aux_sym_10920 l} (e : ∀ k, 𝓜.aux_sym_6599 k ↪ Fin (a + 1)) (cd : 𝓜.aux_sym_2821 → Fin aux_sym_1352 → F)
  (J M γ : ℕ)
def aux_sym_7342 (x : aux_sym_567 J M γ aux_sym_1352 l (a + 1) ⊕ auxDef_3888 J M × zmodDef l → F) : aux_sym_7418 :=
  ∏ p : auxDef_9078 J M, aux_sym_9184 e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_eq_lem_559 (h : J ≤ M) (t : ℕ) : ∑ p : auxDef_9078 J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  rw [Fintype.sum_sigma]
  have hj : ∀ j : Fin (J + 1), 2 ^ (M - j) * (2 ^ (j : ℕ) * t) = 2 ^ M * t := fun j => by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := j.2; omega)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hj]
  ring
lemma card_eq_lem_138 (h : J ≤ M) : card (auxDef_3888 J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sum_eq_lem_559 h 1, mul_one]
lemma card_le_lem_50 (h : J ≤ M) :
    card (aux_sym_567 J M γ aux_sym_1352 l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (aux_sym_1352 + a * (l + J)) := by
  have hP : card (auxDef_9078 J M) ≤ (J + 1) * 2 ^ M :=
    (Fintype.card_le_of_injective (fun p => (⟨p, ⟨0, by positivity⟩⟩ : auxDef_3888 J M))
      fun p p' e => congrArg Sigma.fst e).trans (card_eq_lem_138 h).le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum]
  exact (Nat.mul_le_mul_right _ hP).trans (le_of_eq (by ring))
lemma aux_eq_lem_5378 (h0 : ∀ k, cd k ≠ 0) : aux_sym_7342 e cd J M γ 0 = 1 := by
  unfold aux_sym_7342
  exact prod_eq_one fun p _ => aux_eq_lem_673 e cd h0
theorem of_card_lem_64 [Val] {s q : ℕ} (h : ∀ k, aux_sym_1448 s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ)
    (h1 : 2 ^ J * γ ≤ 2 ^ l) (h2 : card 𝓜.aux_sym_2821 + aux_sym_1352 ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q)
    (h5 : J ≤ l) (aux_sym_10106 : 2 ^ l ≤ s) :
    aux_sym_5976 ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (aux_sym_7342 e cd J M γ) := by
  refine (aux_sym_5976.aux_sym_5300 fun p : auxDef_9078 J M => of_card_lem_14 e cd (N := 2 ^ p.1.1 * γ) (σ := l + q) h _ _ _ (by simp)
    (by simp only [Fintype.card_fin, mul_one]; exact Nat.le_mul_of_pos_right _ hγ)
    (Nat.mul_pos (Nat.two_pow_pos _) hγ) ?_ (by nlinarith) h2 (by omega) (by omega) h4
    (h5.trans Nat.lt_two_pow_self.le) aux_sym_10106).mono ?_ fun x => rfl
  · have hp : 2 ^ p.1.1 * γ ≤ 2 ^ l :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2))).trans h1
    rw [pow_add]
    exact Nat.mul_le_mul hp (by have := Nat.lt_two_pow_self (n := q); omega)
  · apply le_of_eq
    simp only [mul_assoc]
    rw [sum_eq_lem_559 hM]
    ring
theorem aux_le_lem_184 {D aux_sym_1403 lo hi : ℕ} (hc : cd.Injective)
    (h : ∀ k x, aux_sym_2804 D (𝓜.base k x) ≤ 2 ^ aux_sym_1403 ∧ AuxNs6840 lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) :
    aux_sym_2804 D (aux_sym_7342 e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + aux_sym_1403)) ∧
      AuxNs6840 lo hi (aux_sym_7342 e cd J M γ x) := by
  unfold aux_sym_7342
  refine ⟨(prod_le_of_finset_lem_17 _ _).trans ?_, AuxNs6840.aux_decl_100 fun p _ => aux_lem_22645 e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => aux_sym_6881 _ _)
    fun p _ => card_le_lem_216 e cd hc (fun k x => (h k x).1) _ _ _).trans ?_
  rw [prod_pow_eq_pow_sum]
  apply le_of_eq
  congr 1
  simp only [Fintype.card_fin, mul_assoc]
  rw [sum_eq_lem_559 hM]
  ring

end
end aux_sym_4249.AuxNs385
