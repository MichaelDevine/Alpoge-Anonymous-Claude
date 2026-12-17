module

public import Proofs.Finset.SqrtFinsetCard
public import Proofs.Finset.FinsetCard5
public import Proofs.Norm.NormFinsetCardLe
import Proofs.Finset.FinsetCardOption42
import Proofs.Finset.FinsetCardOption31
import Proofs.Finset.FinsetCardDefs2

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def cardOptionSumDef_5 {l} (𝓜 : aux_sym_10920 l) (P : AuxStruct66) (k σ₁ a I n : ℕ) {aux_sym_5128 : Type} [Fintype aux_sym_5128] (f : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418) : Prop :=
  ∃ (R X Λ C aux_sym_3127 : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C) (_ : Fintype aux_sym_3127)
    (st : X → Λ → (R → F) → Option (Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool))) (op : X → C → (R → F) → (Λ → aux_sym_7815 l) → aux_sym_7418)
    (aux_sym_5829 : R → Option (ℕ × Bool)) (V : (R → F) → (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418), AuxNs62 P k f aux_sym_5829 V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card aux_sym_3127 ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, AuxNs4362 (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, AuxNs4362 (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.aux_sym_6738 Λ (op v c κ)) ∧
    (∀ κ, aux_sym_8606 σ₁ aux_sym_5829 κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : aux_sym_3127 → aux_sym_7815 l, aux_sym_294 (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → aux_sym_7815 l, aux_sym_294 (∀ i, aux_sym_305 (Sum.elim x fun t => y t.1) (st v i κ) (w i)) * ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop :=
  ∀ (aux_sym_5750 V : Val) (D i₀ l s I : ℕ) (p : AuxNs841), 0 < D → aux_sym_5750.Le V → aux_sym_5750.AuxNs149 D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I → aux_sym_5750.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @aux_sym_6308 V D j p l s ∧ @aux_sym_7208 V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : aux_sym_10920 l, card 𝓜.aux_sym_2821 ≤ card (@aux_sym_1505 aux_sym_5750) + a * I ∧ (∀ k, card (𝓜.aux_sym_6599 k) ≤ aux_sym_5750.a + a) ∧
      (∀ k, @aux_sym_1448 V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (Pl : Type) [Fintype Pl] (P : AuxStruct66), 1 ≤ y →
        card Pl ≤ y → n = (aux_sym_5750.a + 3) ^ 2 * y * 2 ^ T' → (aux_sym_5750.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.aux_sym_2504.D → P.i₀ = i₀ → P.aux_sym_2504.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.aux_sym_2504.s ≤ P.h →
        p.AuxNs1035 P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (zmodDef T → Pl → F) → aux_sym_7418, @AuxNs5964 aux_sym_5750 _ _ y f → cardOptionSumDef_5 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × zmodDef T' → aux_sym_7815 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma of_option_lem_5 {p : AuxStruct66} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → aux_sym_7418}
    {aux_sym_5829 : R → Option (ℕ × Bool)} {V : (R → F) → X → aux_sym_7418} (H : AuxNs62 p k f aux_sym_5829 V) (he : ∀ κ x, AuxNs6840 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.aux_sym_2504.Flat p.i₀ (p.i₀ + (k + k')) p.h) : AuxNs62 p (k + k') f aux_sym_5829 V := by
  induction k' with
  | zero => exact H
  | succ n ih =>
    exact (ih ⟨hF.1, hF.2.1, fun j h1 h2 => hF.2.2 j h1 (by omega)⟩).aux_decl_60 hF fun κ x => (he κ x).mono le_rfl (by omega)

private lemma aux_lem_324 {l D₀ aux_sym_1403 z k k' km σ₁ h_step_47375 nR N K aux_sym_4386 s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : aux_sym_10920 l} {aux_sym_5750 : Val}
    {h : AuxNs2525 𝓜 aux_sym_5750} {aux_sym_5128 D : Type} [Fintype aux_sym_5128] [Fintype D] {Γ : aux_sym_190 (Fin z) z} {P : AuxStruct66} {p : AuxNs841}
    {f : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418}
    (H : aux_sym_4958 ⟨aux_sym_2050 h D₀ aux_sym_1403, aux_sym_5128, z, Γ, P, p, k, km, σ₁, h_step_47375, f⟩ 0 D nR N K aux_sym_4386 s (B / 2 ^ I) ((B' / 2 ^ I) ^ 2))
    (hF : P.aux_sym_2504.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n) (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)) (h5 : N + 4 * B' ≤ a * I * n)
    (aux_sym_10106 : 2 * B' ≤ a * n) : cardOptionSumDef_5 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, a1, -, ⟨R, Λ, _, _, cl, m, aux_sym_5829, V, a2, hR, ⟨C, _, st, op, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029⟩,
    a3, -, aux_sym_6438⟩, aux_sym_6135⟩ := H
  dsimp only at *
  have c0 : Γ.aux_decl_53 0 = Γ.S + 1 := by simp [aux_sym_190.aux_decl_53]
  have aux_sym_10146 : Γ.aux_decl_53 0 ≤ 2 ^ (a * I) := by omega
  have aux_sym_10046 : z ^ (0 + 2) ≤ 2 ^ (a * I) := le_of_add_le_right h4
  have c1 : 2 ^ I * card X ≤ B := by
    rw [le_div_iff₀' (by positivity)] at a1
    exact_mod_cast a1
  have c2 : ∀ κ, aux_sym_8606 σ₁ aux_sym_5829 κ → 2 ^ I * ∑ k, ∑ o, m k o κ ≤ B' := fun κ hκ =>
    sum_le_of_card_lem_14 (aux_sym_6438 κ hκ) (by exact_mod_cast aux_sym_6135)
  have he : ∀ κ x, AuxNs6840 0 (P.i₀ + k) (V κ x) := fun κ x => h_step_40029 κ x ▸ AuxNs6840.aux_sym_39 fun a _ =>
    (AuxNs6840.aux_decl_100 fun v _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun j _ => (aux_sym_7089 v j κ).2.1 _)).mul (AuxNs5954.aux_sym_294 _).aux_sym_2
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => AuxNs2194.aux_sym_3238 π (m · · κ) (st · · κ) v i,
    fun v j κ => AuxNs2194.aux_sym_7660 π cl (m · · κ) (op · · κ) v j, aux_sym_5829, V, of_option_lem_5 hR he k' hF, a2.trans h1, le_trans ?_ h2,
    c1.trans h3, by simp; omega, by simp; omega, ?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩,
    fun κ o => AuxNs2194.aux_eq_lem_16286 _ _ _ (aux_sym_3940 κ o), fun κ t => AuxNs2194.aux_ne_lem_203 .., fun κ x => (h_step_40029 κ x).trans ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    gcongr
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans c1
  · rintro v (i | i)
    exacts [(AuxStruct4.map (aux_sym_5404 v i) (Option.map (·.map Sum.inl))).aux_sym_7055 aux_sym_10146 aux_sym_10146,
      (AuxStruct4.map (a3 ..) (AuxNs2194.aux_sym_4236 π aux_sym_5128 v i)).aux_sym_7055 aux_sym_10046 aux_sym_10146]
  · rintro v (i | i)
    exacts [(AuxStruct4.map (aux_sym_9087 v i) fun f (w : _ ⊕ _ → _) => f fun i => w (.inl i)).aux_sym_7055 aux_sym_10146 aux_sym_10146,
      (AuxStruct4.map (a3 ..) (AuxNs2194.aux_sym_8631 cl (aux_sym_7815 l) i)).aux_sym_7055 aux_sym_10046 aux_sym_10146]
  · rintro v (i | i) κ
    · exact ((aux_sym_7089 v i κ).aux_sym_9758 fun j => some (Sum.inl j)).1
    · simp only [AuxNs2194.aux_sym_7660, AuxNs2194.aux_sym_8631, Sum.elim_inr]
      split_ifs
      exacts [(AuxNs5922.eq (D := D₀) (aux_sym_1403 := aux_sym_1403) (i := 0) h ..).1, .inl rfl]
  · have aux_sym_5336 := (Nat.le_mul_of_pos_left _ (by positivity)).trans (c2 κ hκ)
    have aux_sym_5555 := AuxNs2194.aux_le_lem_100 π cl (m · · κ) (st · · κ) (op · · κ)
    have aux_sym_3657 := aux_sym_4226 κ hκ
    rw [← aux_eq_lem_13941, ← aux_eq_lem_13941]
    exact aux_sym_5555.trans (by omega)
  · rw [← aux_eq_lem_13941]
    refine (Nat.mul_le_mul_left _ (AuxNs2194.sum_le_lem_150 π (m · · κ) (st · · κ))).trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (c2 κ hκ)).trans aux_sym_10106
  · exact AuxNs2194.aux_sym_42 π cl (m · · κ) (st · · κ) (op · · κ) x

private lemma aux_sym_5798 {hyp : AuxNs3363 → AuxNs841 → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ} (hD : 4 ≤ card D)
    (h : AuxNs4126 hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a) (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : aux_sym_10920 l} {aux_sym_5750 : Val} (hM : AuxNs2525 𝓜 aux_sym_5750) {p : AuxNs841} {P : AuxStruct66}
    (hV : aux_sym_5750.AuxNs149 P.aux_sym_2504.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : aux_sym_5750.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (aux_sym_2050 hM P.aux_sym_2504.D (2 * s)) p j) {T' T y n σ₁ : ℕ}
    (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (aux_sym_5750.a + 3) ^ 2 * y * 2 ^ T') (hT : (aux_sym_5750.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.aux_sym_2504.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.aux_sym_2504.s ≤ P.h)
    (hp : p.AuxNs1035 P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (zmodDef T → Pl → F) → aux_sym_7418} (hφ : @AuxNs5964 aux_sym_5750 _ _ y φ) :
    cardOptionSumDef_5 𝓜 P ((e + 1) * I) σ₁ a I n fun x : Pl × zmodDef T' → aux_sym_7815 l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  obtain ⟨z, S⟩ : ∃ z, AuxNs6858 c (card D) a I z := ⟨_, aux_decl_373 hI a1⟩
  have : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hs'⟩ := aux_sym_7415 a3 (Nat.le_add_left ..) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have scale : ∀ {t u}, t ≤ 2 ^ (a * I) → u = t * n → u ≤ 2 ^ (a * I) * n := fun h e =>
    e.trans_le (Nat.mul_le_mul_right _ h)
  have aux_sym_3389 : 0 + c * I * B * z ≤ 2 ^ (a * I) * n := scale S.index (by rw [hB]; ring)
  have aux_sym_8407 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := scale S.cells (by rw [hB]; ring)
  have aux_sym_6691 : c * 2 ^ I * (z * σ₁) ≤ B :=
    calc c * 2 ^ I * (z * σ₁) = c * 2 ^ I * z * σ₁ := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ S.aux_sym_8943).trans hσ
      _ ≤ B := by rw [hB]; nlinarith
  have aux_sym_5404 : card D * (B * z) ≤ 2 ^ (a * I) * n := scale S.tags (by rw [hB]; ring)
  have aux_sym_6527 : (e + 1) * I = 0 + e * I + I := by ring
  obtain ⟨Γ, hΓ, H⟩ := h I (aux_decl_516 hM P.aux_sym_2504.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _) _ _ _ _ s' B
    ⟨rfl, hF, hc, hp⟩ hg (aux_sym_6527.ge.trans' (Nat.le_add_right ..)) (S.load _ hα) hs' aux_sym_3389 aux_sym_8407 aux_sym_6691
    (aux_sym_697 hM (Nat.mul_le_mul_left 2 hs) (hα.trans S.arity) hV hD ε hy hP hφ (hn ▸ hB))
  have aux_sym_9087 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I) := le_trans (by gcongr) S.last
  rw [← Nat.cast_mul] at H
  rw [aux_sym_6527] at hF ⊢
  have hB' : B = card D * 2 * n := by rw [hB]; ring
  refine aux_lem_324 (h := hM) H hF aux_sym_3389 aux_sym_5404 ?_ aux_sym_9087 ?_ ?_
  all_goals
    rw [hB']
    generalize card D * 2 = d at a2
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans a2)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a2))
    linarith [Nat.mul_le_mul_left (d * n) hI, Nat.mul_le_mul_left (c * (d * n)) hI]
  · refine le_trans ?_ (Nat.mul_le_mul_right _ a2)
    rw [mul_assoc, add_mul, mul_assoc]
    omega

theorem aux_sym_216 (hR : auxDef_1158) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (zmodDef k))
    (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, h⟩ := hR C
  refine ⟨n, k₀, fun k hk G _ fl β ld g1 g2 aux_sym_8244 aux_sym_10718 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, h⟩ := h k hk G fl β ld g1 g2 aux_sym_8244 aux_sym_10718
  obtain ⟨a, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ : ∃ a, (c + 3) * (2 * c + 2 * card D + 20) ≤ a ∧ (5 * c + 1) * (card D * 2) ≤ a ∧
      c + f + 1 ≤ a ∧ (e + 1) * (16 + 3 * card (zmodDef k) ^ 2) ≤ a ∧
      16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (zmodDef k))) ≤ a := by
    have key : ∀ t₁ t₂ t₃ t₄ t₅ : ℕ, ∃ a, t₁ ≤ a ∧ t₂ ≤ a ∧ t₃ ≤ a ∧ t₄ ≤ a ∧ t₅ ≤ a := fun t₁ t₂ t₃ t₄ t₅ =>
      ⟨t₁ + t₂ + t₃ + t₄ + t₅, by omega⟩
    exact key ..
  refine ⟨a, e + 1, by omega, by omega, fun aux_sym_5750 V D₀ i₀ l s I p h_step_19176 hle hV hs hI hα hg => ?_⟩
  obtain ⟨𝓜, hM, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_le_lem_3627 fl β ld h_step_19176 hle hs hg
  refine ⟨𝓜, m1.trans (Nat.add_le_add_left ?_ _), fun k => (aux_sym_1112 k).trans (Nat.add_le_add_left aux_sym_6135 _), aux_sym_9946, ?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ aux_sym_6438
  rintro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ h_step_42762 rfl hF hc hp φ hφ
  exact aux_sym_5798 hD h a1 a2 (by omega) hM
    (fun t => ⟨(hV t).1, (hV t).2.1, fun v => ((hV t).2.2 v).trans (Nat.cast_le.2 h_step_42762)⟩) hs hI hα (aux_sym_3185 _ h_step_42762) ε hy hP
    hn hT hσ hF hc hp hφ

end
end aux_sym_4249.AuxNs385.AuxNs429
