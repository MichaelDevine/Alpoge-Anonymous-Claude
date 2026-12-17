module

public import Proofs.Finset.FinsetCardOption29
import Proofs.Finset.FinsetCardSumLe6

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
  have u : ∀ z, (∃! s : aux_sym_2924 × aux_sym_9112, tg s.1 s.2 = z) → ∃! s : aux_sym_2924 × aux_sym_9112, tg (τ s.1) s.2 = z := fun z =>
    ((τ.prodCongr (Equiv.refl aux_sym_9112)).existsUnique_congr fun _ => Iff.rfl).2
  have n : ∀ t, (∀ b j s, tg (τ j) s ≠ some (.inr (t, b))) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := fun t =>
    forall_congr' fun b => (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some (.inr (t, b)))).symm
  refine ⟨fun o => u _ (h.1 o), fun t => (h.2.1 t).imp (fun a b => u _ (a b)) (n t).2, fun x => ?_⟩
  rw [h.2.2]
  refine sum_congr rfl fun y _ => ?_
  simp only [n]
  exact congrArg _ (Equiv.prod_comp τ fun j => E (Sum.elim (aux_sym_2767 j) fun p =>
    (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)).symm

lemma eq_of_option_lem_10 {aux_sym_2924 aux_sym_9112 : Type} [Fintype aux_sym_2924] [Fintype aux_sym_9112] (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool))
    (τ : Equiv.Perm aux_sym_2924) : #{s : aux_sym_2924 × aux_sym_9112 | ∃ t, tg (τ s.1) s.2 = some (.inr t)} =
      #{s : aux_sym_2924 × aux_sym_9112 | ∃ t, tg s.1 s.2 = some (.inr t)} :=
  card_equiv (τ.prodCongr (Equiv.refl aux_sym_9112)) fun s => by simp

variable {ν : aux_sym_5128 ≃ AuxStruct101 𝓛} {aux_sym_4323 : Option aux_sym_3127 ↪ (Option aux_sym_6157 → F)} {AuxStruct77 : (ι → F) → Prop}
  {aux_sym_2767 : (ι → F) → 𝓛.aux_sym_2924 → 𝓛.aux_sym_899 → F} {tg : (ι → F) → 𝓛.aux_sym_2924 → 𝓛.aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)}
  {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} {v : (ι → F) → (aux_sym_5128 → aux_sym_7815 (𝓛.l + 1)) → aux_sym_7418} {s N q σ : ℕ}

lemma card_sum_le_lem_58 (hF : aux_sym_6047 s fun x => optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x)) (h1 : AuxNs5324 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card aux_sym_6157 + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.aux_sym_2924,
    aux_sym_6047 (s + N * q ^ 50) (fun x => optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (fun j => aux_sym_2767 x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : zmodDef 𝓛.T × 𝓛.aux_sym_5425, wt (fun s => aux_sym_2738 ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => aux_sym_2738 ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.aux_sym_9112 := by
  have hr := h1.option_aux (aux_sym_6157 := aux_sym_6157) (q := q) (by omega)
  obtain ⟨τ, t1, t2⟩ := aux_sym_6047.aux_sym_3944 (q := q ^ 2)
    ((Equiv.prodAssoc (zmodDef 𝓛.T) 𝓛.aux_sym_5425 (Fin (𝓛.H + 1))).trans ((Equiv.refl _).prodCongr (.prodComm ..)))
    (aux_sym_491 := 𝓛.aux_sym_899 ⊕ 𝓛.aux_sym_9112 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ Option aux_sym_6157 ⊕ Unit))
    ⟨fun s => .inr (s, .inl (.inl false)), fun _ _ h => by simpa using h⟩ hr h2 (by nlinarith)
  refine ⟨fun x => τ (optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x)), (hF.comp t2).le ?_ fun x => rfl, fun x c => ?_⟩
  · have : Fact (2 ≤ q) := ⟨by omega⟩
    have : N * q + N * q * (q ^ 2) ^ 20 ≤ N * q ^ 50 := by
      have : N * q ≤ N * q ^ 1 := by simp
      rw [← pow_mul]; nb
    rw [Fintype.card_prod]; omega
  · have := t1 (optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (τ _) fun p => wt fun s => aux_sym_2738 ν ((tg x p s).bind Sum.getLeft?)]
    exact this

theorem option_eq_of_card_lem (c0 : aux_sym_4323 none = 0) (c1 : ∀ t, aux_sym_4323 (some t) none = 1)
    (hF : aux_sym_6047 s fun x => optionDef_29 (aux_sym_8459 ν) aux_sym_4323 (aux_sym_2767 x) (tg x)) (hw : ∀ x, AuxStruct77 x → optionSumProdDef_2 E (aux_sym_2767 x) (tg x) (v x))
    (hc : ∀ x, AuxStruct77 x → #{p : 𝓛.aux_sym_2924 × 𝓛.aux_sym_9112 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.aux_sym_9152 * 2 ^ 𝓛.T)
    (h1 : AuxNs5324 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card aux_sym_6157 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.aux_sym_9112 ≤ 2 ^ 𝓛.T) : ∃ aux_sym_8509 : (ι → F) → aux_sym_3711 𝓛,
    (∀ x, AuxStruct77 x → (aux_sym_8509 x).AuxNs149 ∧ ∀ w, (aux_sym_8509 x).val E w = v x fun o => w (ν o)) ∧
    AuxNs4318 AuxStruct77 (s + N * q ^ 50 + N * q ^ 100) fun x (y : zmodDef 𝓛.T × Option _) => y.2.elim 1 ((aux_sym_8509 x).aux_decl_451 y.1) := by
  obtain ⟨τ, t1, t2⟩ := card_sum_le_lem_58 hF h1 h2 (by omega)
  have hw' := fun x hx => of_option_lem_15 (hw x hx) (τ x)
  have hc' := fun x hx => (eq_of_option_lem_10 (tg x) (τ x)).trans_le (hc x hx)
  have ho := fun x hx => of_option_lem_30 (hw' x hx) (hc' x hx)
  exact ⟨_, fun x hx => ⟨of_card_sum_lem_2 (ho x hx) (hw' x hx) h4 (t2 x), aux_eq_lem_11497 (ho x hx) (hw' x hx)⟩,
    control hw' c0 c1 t1 hc' h1 (le_trans (by nlinarith) h2) h3⟩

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
  have H := h.2 Unit (by simpa) (fun w => L ((aux_sym_4681 𝓛).symm w)) (fun _ => h1 _)
    (by rwa [(aux_sym_4681 𝓛).symm.sum_comp fun y => aux_sym_2804 P.aux_sym_2504.D (L y)])
  rw [← (aux_sym_4681 𝓛).sum_comp, ← (aux_sym_4681 𝓛).sum_comp] at H
  simp only [Equiv.symm_apply_apply, Fintype.prod_unique, Fintype.sum_unique] at H
  convert H using 4 with y _ y
  · exact congrArg f ((aux_sym_4681 𝓛).left_inv y).symm
  simp only [← aux_eq_lem_2442, mul_assoc]
  rw [sum_eq_lem_564 0 e e.injective fun κ => aux_sym_294 (AuxNs429.aux_sym_8606 P.σ aux_sym_5829 κ) * V κ fun o => 𝓛.auxDef_5156 y (auxDef_3673 𝓛 o)]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ => rfl).symm

lemma aux_sym_219 {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.aux_sym_5425 * (u + card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ AuxNs5324 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.aux_sym_2924 * u ≤ A * 2 ^ 𝓛.T := by
  have aux_sym_3954 : card 𝓛.aux_sym_2924 = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.aux_sym_5425) := by simp
  have e : A = 𝓛.k₀ + k + 𝓛.aux_sym_9152 + 𝓛.aux_sym_4055 + (𝓛.H + 1) * 𝓛.π + (𝓛.H + 1) * card 𝓛.aux_sym_5425 * u +
      (𝓛.H + 1) * card 𝓛.aux_sym_5425 * (card 𝓛.aux_sym_899 + card 𝓛.aux_sym_9112) + (𝓛.H + 1) := by rw [← hA]; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [AuxNs5324, aux_sym_3954, mul_assoc, ← mul_add, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [aux_sym_3954, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

lemma aux_le_lem_3072 {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have h_step_37499 : A * q ≤ 2 ^ T := (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega) q)).trans h
  have hA2 : A ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ hq).trans h_step_37499
  have aux_sym_5010 : q ≤ 2 ^ T := (Nat.le_mul_of_pos_left _ (by omega)).trans h_step_37499
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by rw [two_mul, pow_add]
  clear h
  refine ⟨?_, by rw [e2]; gcongr, aux_sym_5010.trans (aux_decl_287 (by omega)), ?_⟩
  · rw [pow_succ, e2, mul_right_comm A, mul_comm 2]; gcongr
  · have h1 := Nat.mul_le_mul_right (2 ^ T) hA
    have h2 := Nat.le_mul_of_pos_right (k + 1) (Nat.two_pow_pos T)
    rw [add_assoc, add_mul] at h1
    omega

lemma aux_le_lem_6021 {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have p : ∀ i j, i ≤ j → N * q ^ i ≤ N * q ^ j := fun i j h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have h0 := p 0 1020 (by omega)
  have h1 := p 1 1020 (by omega)
  have h2 := p 50 1020 (by omega)
  have h3 := p 100 1020 (by omega)
  have h4 := p (1020 + 1) 1030 (by omega)
  have h5 := Nat.mul_le_mul_left (N * q ^ 1020) hq
  rw [pow_succ, ← mul_assoc] at h4
  rw [pow_zero] at h0
  rw [pow_one] at h1
  omega

end AuxNs5827
end
end aux_sym_4249.AuxNs385
