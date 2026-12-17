module
public import Proofs.Finset.FinsetCardOption78
import Proofs.Finset.FinsetCardSumLe24

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aux_sym_209

namespace AuxNs5827
variable {𝓛 : aux_sym_4874} {aux_sym_5128 aux_sym_3127 aux_sym_6157 ι : Type} [Fintype aux_sym_3127] [Fintype aux_sym_6157]

lemma of_option_lem_15 {aux_sym_2924 aux_sym_899 aux_sym_9112 : Type} [Fintype aux_sym_2924] {l : ℕ} {E : (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l → F) → aux_sym_7418} {aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F}
    {tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)} {v : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418} (h : optionSumProdDef_2 E aux_sym_2767 tg v) (τ : Equiv.Perm aux_sym_2924) :
    optionSumProdDef_2 E (fun j => aux_sym_2767 (τ j)) (fun j => tg (τ j)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : ∀ P : aux_sym_2924 × aux_sym_9112 → Prop, (∃! s : aux_sym_2924 × aux_sym_9112, P (τ s.1, s.2)) ↔ ∃! s, P s := fun P =>
    Equiv.existsUnique_congr (τ.prodCongr (Equiv.refl aux_sym_9112)) fun _ => Iff.rfl
  have hn : ∀ t, (∀ j s, tg (τ j) s ≠ some t) ↔ ∀ j s, tg j s ≠ some t := fun t =>
    (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some t)).symm
  refine ⟨fun o => (hu _).2 (h1 o), fun t => ?_, fun x => ?_⟩
  · rcases h2 t with h | h
    · exact .inl fun b => (hu _).2 (h b)
    · exact .inr fun b => (hn _).2 (h b)
  · rw [h3 x]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hn]
    congr 1
    exact (Equiv.prod_comp τ _).symm

variable {ν : aux_sym_5128 ≃ AuxStruct101 𝓛} {aux_sym_4323 : Option aux_sym_3127 ↪ (Option aux_sym_6157 → F)} {AuxStruct77 : (ι → F) → Prop}
  {aux_sym_2767 : (ι → F) → 𝓛.aux_sym_2924 → 𝓛.aux_sym_899 → F} {tg : (ι → F) → 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)}
  {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} {v : (ι → F) → (aux_sym_5128 → aux_sym_7815 (𝓛.l + 1)) → aux_sym_7418} {s N q σ : ℕ}

lemma card_sum_le_lem_58 (hF : aux_sym_6047 s fun x => optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x)) (h1 : AuxNs5324 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card aux_sym_6157 + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.aux_sym_2924,
    aux_sym_6047 (s + N * q ^ 50) (fun x => optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (fun j => aux_sym_2767 x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : zmodDef 𝓛.T × 𝓛.aux_sym_5425, wt (fun s => aux_sym_2738 ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => aux_sym_2738 ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.aux_sym_9112 := by
  have h_step_3077 : 10 ^ 5 ≤ q := by omega
  have h_step_6524 : σ ≤ q := by omega
  have hR : card 𝓛.aux_sym_2924 * card (𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit)) ≤ N * q := h1.option_aux (by omega)
  let ac : 𝓛.aux_sym_9112 ↪ 𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit) :=
    ⟨fun s => .inr (s, .inl (.inl false)), fun a b h => by simpa using h⟩
  let aux_sym_2220 : (zmodDef 𝓛.T × 𝓛.aux_sym_5425) × Fin (𝓛.H + 1) ≃ 𝓛.aux_sym_2924 :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  obtain ⟨σ', hb, hn⟩ := aux_sym_6047.aux_sym_3944 (q := q ^ 2) aux_sym_2220 ac hR h2 (by nlinarith)
  refine ⟨fun x => σ' (optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x)), (hF.comp hn).le ?_ fun x => rfl, fun x c => ?_⟩
  · rw [Fintype.card_prod]
    have e : N * q * (q ^ 2) ^ 20 = N * q ^ 41 := by ring
    have h_step_54323 : q ^ 1 ≤ q ^ 41 := pow_le_pow_right₀ (by omega) (by norm_num)
    have h_step_15049 : q ^ 1 ≤ q ^ 9 := pow_le_pow_right₀ (by omega) (by norm_num)
    rw [pow_one] at h_step_54323 h_step_15049
    have a1 : N * q ≤ N * q ^ 41 := Nat.mul_le_mul_left _ h_step_54323
    have a2 : N * q ^ 41 * 2 ≤ N * q ^ 50 :=
      calc N * q ^ 41 * 2 ≤ N * q ^ 41 * q ^ 9 := Nat.mul_le_mul_left _ (by omega)
        _ = N * q ^ 50 := by ring
    omega
  · have := hb (optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (σ' (optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x)))
      (fun p => wt fun s => aux_sym_2738 ν ((tg x p s).bind Sum.getLeft?))]
    exact this

theorem option_eq_of_card_lem (c0 : aux_sym_4323 none = 0) (c1 : ∀ t, aux_sym_4323 (some t) none = 1)
    (hF : aux_sym_6047 s fun x => optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x)) (hw : ∀ x, AuxStruct77 x → optionSumProdDef_2 E (aux_sym_2767 x) (tg x) (v x))
    (hc : ∀ x, AuxStruct77 x → #{p : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.aux_sym_9152 * 2 ^ 𝓛.T)
    (h1 : AuxNs5324 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card aux_sym_6157 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.aux_sym_9112 ≤ 2 ^ 𝓛.T) : ∃ aux_sym_8509 : (ι → F) → aux_sym_3711 𝓛,
    (∀ x, AuxStruct77 x → (aux_sym_8509 x).AuxNs149 ∧ ∀ w, (aux_sym_8509 x).val E w = v x fun o => w (ν o)) ∧
    AuxNs4318 AuxStruct77 (s + N * q ^ 50 + N * q ^ 100) fun x (y : zmodDef 𝓛.T × Option _) => y.2.elim 1 ((aux_sym_8509 x).aux_decl_451 y.1) := by
  obtain ⟨τ, h_step_4180, h_step_43223⟩ := card_sum_le_lem_58 hF h1 h2 (by omega)
  have hw' : ∀ x, AuxStruct77 x → optionSumProdDef_2 E (fun j => aux_sym_2767 x (τ x j)) (fun j => tg x (τ x j)) (v x) :=
    fun x hx => of_option_lem_15 (hw x hx) (τ x)
  have hc' : ∀ x, AuxStruct77 x → #{p : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 | ∃ t, tg x (τ x p.1) p.2 = some (.inr t)} ≤ 𝓛.aux_sym_9152 * 2 ^ 𝓛.T :=
    fun x hx => (Finset.card_equiv ((τ x).prodCongr (Equiv.refl _)) (by simp)).trans_le (hc x hx)
  have h2' : 3 * N ≤ 2 ^ σ := by nlinarith
  refine ⟨fun x => optionDef_127 ν (optionDef_93 fun j => tg x (τ x j)) (fun j => aux_sym_2767 x (τ x j)) fun j => tg x (τ x j),
    fun x hx => ?_, control hw' c0 c1 h_step_4180 hc' h1 h2' h3⟩
  have ho := of_option_lem_30 (hw' x hx) (hc' x hx)
  exact ⟨of_card_sum_lem_2 ho (hw' x hx) h4 (h_step_43223 x), aux_eq_lem_11497 ho (hw' x hx)⟩

def auxDef_3673 (𝓛 : aux_sym_4874) : 𝓛.aux_sym_360 × zmodDef 𝓛.T' ≃ AuxStruct101 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def aux_sym_4681 (𝓛 : aux_sym_4874) : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) ≃ (Unit → 𝓛.aux_sym_360 × zmodDef 𝓛.T' → aux_sym_7815 (𝓛.l + 1)) where
  toFun y _ o := 𝓛.auxDef_5156 y (auxDef_3673 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [aux_sym_4874.auxDef_5156, auxDef_3673]
  right_inv w := by funext _ o j; simp [aux_sym_4874.auxDef_5156, auxDef_3673]

lemma sum_eq_zero_of_option_lem {P : AuxStruct66} {k : ℕ} {R : Type} [Fintype R] {aux_sym_5829 : R → Option (ℕ × Bool)}
    {f : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418} {V : (R → F) → (𝓛.aux_sym_360 × zmodDef 𝓛.T' → aux_sym_7815 (𝓛.l + 1)) → aux_sym_7418}
    (h : AuxNs62 P k (fun w : 𝓛.aux_sym_360 × zmodDef 𝓛.T' → aux_sym_7815 (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) aux_sym_5829 V) (hQ : 1 ≤ P.Q) (e : R ↪ zmodDef 𝓛.T × Fin 𝓛.k₀)
    (L : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418) (h1 : ∀ y, AuxNs6840 0 P.i₀ (L y)) (h2 : ∑ y, aux_sym_2804 P.aux_sym_2504.D (L y) ≤ 2 ^ P.c) :
    AuxNs1940 (2 * k / 2 ^ P.aux_sym_2504.s) (aux_sym_4773 P.aux_sym_2504.H P.i₀ (∑ y, L y * f y)) (aux_sym_4773 P.aux_sym_2504.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : zmodDef 𝓛.T × Fin 𝓛.k₀ → F, aux_sym_294 ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ AuxNs429.aux_sym_8606 P.σ aux_sym_5829 fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.auxDef_5156 y (auxDef_3673 𝓛 o))) := by
  set W := aux_sym_4681 𝓛
  have H := h.2 Unit (by simpa using hQ) (fun x => L (W.symm x)) (fun x => h1 _)
    (by rw [W.symm.sum_comp (fun y => aux_sym_2804 P.aux_sym_2504.D (L y))]; exact h2)
  have e1 : ∑ y, L y * f y = ∑ x : Unit → 𝓛.aux_sym_360 × zmodDef 𝓛.T' → aux_sym_7815 (𝓛.l + 1), L (W.symm x) *
      ∏ q, f (fun g q' => x q (q', (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, Fintype.prod_unique]
    exact congrArg (L y * f ·) (W.symm_apply_apply y).symm
  have e2 : ∀ y, (∑ κ : zmodDef 𝓛.T × Fin 𝓛.k₀ → F, aux_sym_294 ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      AuxNs429.aux_sym_8606 P.σ aux_sym_5829 fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.auxDef_5156 y (auxDef_3673 𝓛 o)) =
      ∑ κ : Unit → R → F, aux_sym_294 (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ P.σ) * ∏ q, V (κ q) (W y q) := by
    intro y
    rw [← (Equiv.funUnique Unit (R → F)).symm.sum_comp]
    simp only [← aux_eq_lem_2442, mul_assoc]
    rw [sum_eq_lem_564 (0 : F) e e.injective (fun κ => aux_sym_294 (AuxNs429.aux_sym_8606 P.σ aux_sym_5829 κ) * V κ fun o => 𝓛.auxDef_5156 y (auxDef_3673 𝓛 o))]
    refine sum_congr rfl fun κ _ => ?_
    simp [AuxNs429.aux_sym_8606]
    exact .inl rfl
  have aux_sym_7858 : (∑ y, L y * ∑ κ : zmodDef 𝓛.T × Fin 𝓛.k₀ → F, aux_sym_294 ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      AuxNs429.aux_sym_8606 P.σ aux_sym_5829 fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.auxDef_5156 y (auxDef_3673 𝓛 o)) =
      ∑ x, L (W.symm x) * ∑ κ : Unit → R → F, aux_sym_294 (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ P.σ) * ∏ q, V (κ q) (x q) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, e2]
  rw [e1, aux_sym_7858]
  exact H

lemma aux_sym_219 {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.aux_sym_5425 * (u + card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ AuxNs5324 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.aux_sym_2924 * u ≤ A * 2 ^ 𝓛.T := by
  have hW : card 𝓛.aux_sym_2924 = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.aux_sym_5425) := by simp [aux_sym_4874.aux_sym_2924, Fintype.card_prod]
  subst hA
  refine ⟨?_, ?_, ?_⟩
  · have : 1 ≤ (𝓛.H + 1) * (𝓛.π + card 𝓛.aux_sym_5425 * (u + card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · unfold AuxNs5324
    rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 + (𝓛.H + 1) * (𝓛.π + card 𝓛.aux_sym_5425 * (u + card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.aux_sym_5425) * (card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 + 1) +
          2 ^ 𝓛.T * (𝓛.k₀ + k + (𝓛.H + 1) * card 𝓛.aux_sym_5425 * u + 𝓛.H) := by ring
    omega
  · rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 + (𝓛.H + 1) * (𝓛.π + card 𝓛.aux_sym_5425 * (u + card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.aux_sym_5425) * u + 2 ^ 𝓛.T * (𝓛.k₀ + k + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 +
          (𝓛.H + 1) * (𝓛.π + card 𝓛.aux_sym_5425 * (card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 1)) := by ring
    omega

lemma aux_le_lem_3072 {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have hA1 : 1 ≤ A := by omega
  have aux_sym_1386 : 0 < q ^ 1030 := by positivity
  have h_step_55426 : q ^ 1 ≤ q ^ 1030 := pow_le_pow_right₀ hq (by norm_num)
  rw [pow_one] at h_step_55426
  have h_step_4202 : A * q ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ h_step_55426) h
  have hA2 : A ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_step_4202
  have aux_sym_5010 : q ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h_step_4202
  have hT : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have e1 : 2 ^ (2 * T + 1) = 2 * (2 ^ T * 2 ^ T) := by ring
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, mul_comm A, mul_assoc]; gcongr
  · rw [e2]; gcongr
  · rw [e1]; nlinarith
  · nlinarith

lemma aux_le_lem_6021 {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have aux_sym_1386 : 1 ≤ q := by omega
  have p1 : q ^ 1 ≤ q ^ 1020 := pow_le_pow_right₀ aux_sym_1386 (by norm_num)
  rw [pow_one] at p1
  have h_step_18196 : q ^ 50 ≤ q ^ 1020 := pow_le_pow_right₀ aux_sym_1386 (by norm_num)
  have h_step_21729 : q ^ 100 ≤ q ^ 1020 := pow_le_pow_right₀ aux_sym_1386 (by norm_num)
  have h_step_5766 : q ^ 1 ≤ q ^ 10 := pow_le_pow_right₀ aux_sym_1386 (by norm_num)
  rw [pow_one] at h_step_5766
  have h_step_6081 : 1000 ≤ q ^ 10 := le_trans hq h_step_5766
  have e : N * q ^ 1030 = N * q ^ 1020 * q ^ 10 := by ring
  have m1 : N * q ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ p1
  have h_step_21039 : N * q ^ 50 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ h_step_18196
  have h_step_10294 : N * q ^ 100 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ h_step_21729
  have m0 : 1 ≤ N * q ^ 1020 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_8388 : N * q ^ 1020 * 1000 ≤ N * q ^ 1020 * q ^ 10 := Nat.mul_le_mul_left _ h_step_6081
  omega

end AuxNs5827
end
end aux_sym_4249.AuxNs385
