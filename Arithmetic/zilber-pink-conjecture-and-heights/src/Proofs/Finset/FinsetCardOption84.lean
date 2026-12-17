module

public import Proofs.ZMod.ZmodFinsetCard22
public import Proofs.Finset.FinsetCardOption95
import Proofs.Finset.FinsetCardOption54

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

open AuxNs429

def optionSumProdDef_2 {aux_sym_5128 aux_sym_3127 aux_sym_2924 aux_sym_899 aux_sym_9112 : Type} [Fintype aux_sym_3127] [Fintype aux_sym_2924] {l : ℕ}
    (E : (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l → F) → aux_sym_7418)
    (aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F) (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (v : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418) : Prop :=
  (∀ o, ∃! s : aux_sym_2924 × aux_sym_9112, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : aux_sym_2924 × aux_sym_9112, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some
      (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : aux_sym_3127 → aux_sym_7815 l, aux_sym_294 (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (aux_sym_2767 j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def optionDef_29 {aux_sym_5128 aux_sym_3127 aux_sym_2924 aux_sym_899 aux_sym_9112 aux_sym_3296 aux_sym_6157 : Type} (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (aux_sym_4323 : Option aux_sym_3127 → aux_sym_6157 → F)
    (aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F)
    (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) (y : aux_sym_2924 × (aux_sym_899 ⊕ aux_sym_9112 × (aux_sym_3296 ⊕ aux_sym_6157 ⊕ Unit))) : F :=
  y.2.elim (aux_sym_2767 y.1) fun z => z.2.elim (aux_sym_9065 ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (aux_sym_4323 (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      aux_sym_294 (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def AuxNs55 (P : AuxStruct66) (k σ₁ nR aux_sym_10039 G q₀ u : ℕ) (aux_sym_8227 : Bool → ℕ) {aux_sym_5128 aux_sym_899 aux_sym_9112 : Type} [Fintype aux_sym_5128]
    [Fintype aux_sym_9112] {l : ℕ}
    (E : (aux_sym_899 ⊕ aux_sym_9112 × zmodDef l → F) → aux_sym_7418) (f : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418) : Prop :=
  ∃ (R aux_sym_3127 : Type) (_ : Fintype R) (_ : Fintype aux_sym_3127) (aux_sym_5829 : R → Option (ℕ × Bool))
      (V : (R → F) → (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418),
    AuxNs62 P k f aux_sym_5829 V ∧ card R ≤ nR ∧ card aux_sym_3127 ≤ nR ∧
    ∀ (aux_sym_7269 : Bool) (aux_sym_2924 aux_sym_3296 aux_sym_6157 : Type) [Fintype aux_sym_2924] [Fintype aux_sym_3296] [Fintype aux_sym_6157]
        (aux_sym_9065 : Option aux_sym_5128 ↪ (aux_sym_3296 → F))
      (aux_sym_4323 : Option aux_sym_3127 ↪ (aux_sym_6157 → F)) (N q σ : ℕ), aux_sym_9065 none = 0 → aux_sym_4323 none = 0 → aux_sym_8227 aux_sym_7269 ≤ card aux_sym_2924
               → card aux_sym_2924 * u ≤ N →
      q₀ + card aux_sym_3296 + card aux_sym_6157 + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (aux_sym_2767 : (R → F) → aux_sym_2924 → aux_sym_899 → F) (tg : (R → F) → aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)),
        aux_sym_6047 (N * q ^ 1020) (fun κ => optionDef_29 aux_sym_9065 aux_sym_4323 (aux_sym_2767 κ) (tg κ)) ∧
        (∀ κ, aux_sym_8606 σ₁ aux_sym_5829 κ → G * #{s : aux_sym_2924 × aux_sym_9112 | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ aux_sym_10039) ∧
        ∀ κ, aux_sym_7269 = true ∨ aux_sym_8606 σ₁ aux_sym_5829 κ → optionSumProdDef_2 E (aux_sym_2767 κ) (tg κ) (V κ)

private def aux_sym_7904 {aux_sym_5128 aux_sym_3127 aux_sym_3296 aux_sym_6157 : Type} (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F) (aux_sym_4323 : Option aux_sym_3127 → aux_sym_6157 → F)
    (o : Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) : aux_sym_3296 ⊕ aux_sym_6157 ⊕ Unit → F :=
  Sum.elim (aux_sym_9065 (o.bind Sum.getLeft?)) (Sum.elim (aux_sym_4323 ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    aux_sym_294 ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma eq_zero_of_option_lem {aux_sym_5128 aux_sym_3127 aux_sym_3296 aux_sym_6157 : Type} {aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F} {aux_sym_4323 : Option aux_sym_3127 → aux_sym_6157 → F}
    (hL : aux_sym_9065 none = 0) (hw : aux_sym_4323 none = 0) : aux_sym_7904 aux_sym_9065 aux_sym_4323 none = 0 := by
  funext z; rcases z with z | z | z <;> simp [aux_sym_7904, hL, hw, aux_sym_7818]

private lemma eq_of_option_lem_69 {aux_sym_5128 aux_sym_3127 aux_sym_2924 aux_sym_899 aux_sym_9112 aux_sym_3296 aux_sym_6157 : Type} (aux_sym_9065 : Option aux_sym_5128 → aux_sym_3296 → F)
    (aux_sym_4323 : Option aux_sym_3127 → aux_sym_6157 → F)
    (aux_sym_2767 : aux_sym_2924 → aux_sym_899 → F) (tg : aux_sym_2924 → aux_sym_9112 → Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)) :
    optionDef_29 aux_sym_9065 aux_sym_4323 aux_sym_2767 tg = fun y => y.2.elim (aux_sym_2767 y.1) fun z => aux_sym_7904 aux_sym_9065 aux_sym_4323 (tg y.1 z.1) z.2 := rfl

private lemma of_option_sum_lem {l a aux_sym_1352 J M γ : ℕ} {𝓜 : aux_sym_10920 l} (e : ∀ k, 𝓜.aux_sym_6599 k ↪ Fin (a + 1))
    {cd : 𝓜.aux_sym_2821 → Fin aux_sym_1352 → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C aux_sym_5128 aux_sym_3127 aux_sym_2924 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype aux_sym_3127] [Fintype aux_sym_2924]
    {st : X → Λ → Option (Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool))} {op : X → C → (Λ → aux_sym_7815 l) → aux_sym_7418}
        {v : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418}
    (h : AuxNs5211.auxDef_13073 γ st op aux_sym_2924 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (aux_sym_9255 : ∀ v c, op v c = 1 ∨ 𝓜.aux_sym_6738 Λ (op v c))
        (aux_sym_7472 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (aux_sym_1552 : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (aux_sym_6589 : ∀ x, v x = ∑ y : aux_sym_3127 → aux_sym_7815 l, aux_sym_294
             (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, AuxNs5211.optionSumProdDef st op (Sum.elim x fun t => y t.1) v) :
    optionSumProdDef_2 (aux_sym_7342 e cd J M γ) (AuxNs5211.optionDef_34 (aux_sym_2924 := aux_sym_2924) e cd γ st op cl) (AuxNs5211.optionDef_75 γ st op) v := by
  refine ⟨fun o => AuxNs5211.aux_eq_lem_8274 h (aux_sym_7472 o), fun t => (aux_sym_1552 t).imp
    (fun h' b => AuxNs5211.aux_eq_lem_8274 h (h' b)) fun h' b => (AuxNs5211.aux_iff_lem_207 h _).2 (h' b),
    fun x => ?_⟩
  simp_rw [aux_sym_6589, AuxNs5211.aux_iff_lem_207 h, AuxNs5211.prod_of_option_lem e cd h hl hc h0 hγ aux_sym_9255]

private lemma card_sum_le_of_option_lem {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C aux_sym_5128 aux_sym_3127 : Type} [Fintype X]
    [Fintype Λ] [Fintype C]
    [Fintype aux_sym_5128] {st : X → Λ → Option (Option (aux_sym_5128 ⊕ aux_sym_3127))} {op : X → C → (Λ → aux_sym_7815 l) → aux_sym_7418}
    (hX : 2 ^ I * card X ≤ a * n) (aux_sym_7472 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + aux_decl_458 (AuxNs5211.auxDef_5192 st op v true)) + aux_decl_458 (AuxNs5211.auxDef_5192 st op v false)) ≤
      a * (I + 2) * n + γ * card aux_sym_5128 := by
  have := AuxNs5211.card_le_of_option_lem aux_sym_7472
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, AuxNs5211.sum_ne_lem_3, AuxNs5211.sum_eq_lem_137, sum_const,
    card_univ, smul_eq_mul, mul_one]
  nlinarith [Nat.mul_le_mul_left γ this, (Nat.mul_le_mul_right _ hG).trans hX,
      (Nat.mul_le_mul_right _ hG).trans h2]

theorem aux_sym_8493 {l a a' aux_sym_1352 I n₀ k σ₁ J M γ : ℕ} {𝓜 : aux_sym_10920 l} {P : AuxStruct66}
    (e : ∀ k, 𝓜.aux_sym_6599 k ↪ Fin (a' + 1))
    {cd : 𝓜.aux_sym_2821 → Fin aux_sym_1352 → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {aux_sym_5128 : Type} [Fintype aux_sym_5128]
    {f : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418} (h : cardOptionSumDef_5 𝓜 P k σ₁ a I n₀ f) (aux_sym_5952 : J = a * I + 1) (hγ : 1 ≤ γ)
        (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (aux_sym_8227 : Bool → ℕ)
        (h2 : 2 * (a * (I + 2) * n₀ + γ * card aux_sym_5128) ≤ aux_sym_8227 false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ aux_sym_8227 true * 2 ^ M) :
    AuxNs55 P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I)
        (10 ^ 5 + 4 * 2 ^ J * γ + aux_sym_1352 + (a' + 1) * (l + J)) (2 ^ M) aux_sym_8227
      (aux_sym_7342 e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, aux_sym_3127, _, _, _, _, _, st, op, aux_sym_5829, V, hR, hcR, h_step_7668, hX, hΛ, hC, hst, aux_sym_9255, h_step_49482,
    hgd, aux_sym_7472, aux_sym_1552, hV⟩ := h
  refine ⟨R, aux_sym_3127, inferInstance, inferInstance, aux_sym_5829, V, hR, hcR, h_step_7668,
    fun aux_sym_7269 aux_sym_2924 aux_sym_3296 aux_sym_6157 _ _ _ aux_sym_9065 aux_sym_4323 N q σ hL hw hcap hN hq hσ hq₀ => ?_⟩
  have h_step_5195 : card X ≤ a * n₀ := le_trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow) hX
  have aux_sym_5944 : 0 < 2 ^ (a * I) := by positivity
  have h_step_5542 : card (C ⊕ Λ) ≤ 2 ^ J := by rw [Fintype.card_sum, aux_sym_5952, pow_succ]; omega
  obtain ⟨cl, aux_sym_446⟩ := option_eq_zero_of_card_lem (A := Λ) (K := Fin J) (by rw [Fintype.card_fin, aux_sym_5952, pow_succ]; omega)
  have h_step_34582 : card X ≤ card aux_sym_2924 * 2 ^ M := by
    cases aux_sym_7269
    · refine Nat.le_of_mul_le_mul_right (c := γ) ?_ hγ
      linarith [Nat.mul_le_mul_right (card X) hG, Nat.mul_le_mul_right (2 ^ M * γ) hcap,
        Nat.zero_le (a * I * n₀), Nat.zero_le (γ * card aux_sym_5128)]
    · linarith [Nat.mul_le_mul_left (a * n₀) (Nat.one_le_two_pow (n := a * I)),
        Nat.mul_le_mul_right (2 ^ M) hcap]
  have hpk : ∀ κ, aux_sym_7269 = true ∨ aux_sym_8606 σ₁ aux_sym_5829 κ → AuxNs5211.auxDef_13073 γ (st · · κ) (op · · κ) aux_sym_2924 J M := by
    refine fun κ hκ => AuxNs5211.of_card_sum_lem_4 hγ h1 h_step_5542 ?_
    cases aux_sym_7269
    · obtain ⟨g1, g2⟩ := hgd κ (by simpa using hκ)
      have := card_sum_le_of_option_lem (st := (st · · κ)) (op := (op · · κ)) hG hX (aux_sym_7472 κ) g1 (by convert g2)
      linarith [Nat.mul_le_mul_right (2 ^ M * γ) hcap]
    · have := AuxNs5211.card_sum_le_lem_19 (st := (st · · κ)) (op := (op · · κ)) hγ (Z := 2 ^ (a * I)) aux_sym_5944
        (by rw [Fintype.card_sum]; omega)
      linarith [Nat.mul_le_mul_right (5 * 2 ^ (a * I) * γ) h_step_5195, Nat.mul_le_mul_right γ h3,
        Nat.mul_le_mul_right (2 ^ M * γ) hcap, Nat.zero_le (a * n₀ * 2 ^ (a * I) * γ)]
  refine ⟨fun κ => AuxNs5211.optionDef_34 e cd γ (st · · κ) (op · · κ) cl,
    fun κ => AuxNs5211.optionDef_75 γ (st · · κ) (op · · κ), ?_, fun κ hg => ?_,
    fun κ hκ => of_option_sum_lem e hc h0 hγ (hpk κ hκ) aux_sym_446 (h_step_49482 · · κ) (aux_sym_7472 κ) (aux_sym_1552 κ) (hV κ)⟩
  · rw [mul_assoc 4] at hq hq₀
    rw [mul_add] at hq
    have aux_sym_10106 : card (aux_sym_5898 aux_sym_1352 l (a' + 1) J) + card (aux_sym_3296 ⊕ aux_sym_6157 ⊕ Unit) ≤ q := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega
    exact AuxNs5211.of_card_option_lem_6 (q := q) e cd hst aux_sym_9255 aux_sym_5952 hΛ hC cl (eq_zero_of_option_lem hL hw) hγ h1 hN
      (h_step_34582.trans hN) (by omega) aux_sym_10106 (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hgd κ hg).2
    convert AuxNs5211.aux_le_lem_8997 (st := (st · · κ)) (op := (op · · κ)) (hpk κ (.inr hg))
        (Sum.inr (α := aux_sym_5128))

end
end aux_sym_4249.AuxNs385
