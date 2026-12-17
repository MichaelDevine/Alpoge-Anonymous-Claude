module

public import Proofs.ZMod.ZmodSqrtFinset
public import Proofs.Finset.FinsetCard31
public import Proofs.Norm.NormFinsetCardLe3
import Proofs.Finset.FinsetCardOption92
import Proofs.Finset.FinsetCardOption81
import Proofs.Finset.FinsetCardDefs5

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

def cardOptionSumDef_5 {l} (𝓜 : aux_sym_10920 l) (P : AuxStruct66) (k σ₁ a I n : ℕ) {aux_sym_5128 : Type} [Fintype aux_sym_5128]
    (f : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418) : Prop :=
  ∃ (R X Λ C aux_sym_3127 : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C)
    (_ : Fintype aux_sym_3127)
    (st : X → Λ → (R → F) → Option (Option (aux_sym_5128 ⊕ aux_sym_3127 × Bool)))
    (op : X → C → (R → F) → (Λ → aux_sym_7815 l) → aux_sym_7418)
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
    ∀ κ x, V κ x = ∑ y : aux_sym_3127 → aux_sym_7815 l,
      aux_sym_294 (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → aux_sym_7815 l, aux_sym_294 (∀ i, aux_sym_305 (Sum.elim x fun t => y t.1) (st v i κ) (w i)) *
        ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop :=
  ∀ (aux_sym_5750 V : Val) (D i₀ l s I : ℕ) (p : AuxNs841), 0 < D → aux_sym_5750.Le V → aux_sym_5750.AuxNs149 D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I →
      aux_sym_5750.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @aux_sym_6308 V D j p l s ∧ @aux_sym_7208 V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : aux_sym_10920 l, card 𝓜.aux_sym_2821 ≤ card (@aux_sym_1505 aux_sym_5750) + a * I ∧ (∀ k, card (𝓜.aux_sym_6599 k) ≤ aux_sym_5750.a + a) ∧
      (∀ k, @aux_sym_1448 V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (Pl : Type) [Fintype Pl] (P : AuxStruct66),
        1 ≤ y →
        card Pl ≤ y → n = (aux_sym_5750.a + 3) ^ 2 * y * 2 ^ T' → (aux_sym_5750.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.aux_sym_2504.D → P.i₀ = i₀ → P.aux_sym_2504.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.aux_sym_2504.s ≤ P.h →
        p.AuxNs1035 P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (zmodDef T → Pl → F) → aux_sym_7418, @AuxNs5964 aux_sym_5750 _ _ y f → cardOptionSumDef_5 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × zmodDef T' → aux_sym_7815 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma of_option_lem_5 {p : AuxStruct66} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → aux_sym_7418}
    {aux_sym_5829 : R → Option (ℕ × Bool)} {V : (R → F) → X → aux_sym_7418} (H : AuxNs62 p k f aux_sym_5829 V)
    (he : ∀ κ x, AuxNs6840 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.aux_sym_2504.Flat p.i₀ (p.i₀ + (k + k')) p.h) : AuxNs62 p (k + k') f aux_sym_5829 V := by
  induction k' with
  | zero => exact H
  | succ k' ih =>
    exact (ih (hF.aux_sym_60 le_rfl (by omega) (by omega))).aux_decl_60 (hF.aux_sym_60 le_rfl (by omega) (by omega))
      fun κ x => (he κ x).mono le_rfl (by omega)

private lemma aux_lem_324 {l D₀ aux_sym_1403 z k k' km σ₁ h_step_47375 nR N K aux_sym_4386 s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : aux_sym_10920 l}
    {aux_sym_5750 : Val}
    {h : AuxNs2525 𝓜 aux_sym_5750} {aux_sym_5128 D : Type} [Fintype aux_sym_5128] [Fintype D] {Γ : aux_sym_190 (Fin z) z} {P : AuxStruct66}
    {p : AuxNs841}
    {f : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418}
    (H : aux_sym_4958 ⟨aux_sym_2050 h D₀ aux_sym_1403, aux_sym_5128, z, Γ, P, p, k, km, σ₁, h_step_47375, f⟩ 0 D nR N K aux_sym_4386 s (B / 2 ^ I)
      ((B' / 2 ^ I) ^ 2))
    (hF : P.aux_sym_2504.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n)
    (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I))
    (h5 : N + 4 * B' ≤ a * I * n)
    (aux_sym_10106 : 2 * B' ≤ a * n) : cardOptionSumDef_5 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, hX, -, ⟨R, Λ, _, _, cl, m, aux_sym_5829, V, hR, h_step_35311,
    ⟨C, _, st, op, hΛ, hC, hst, aux_sym_9255, h_step_31185, hN, h_step_39948, hV⟩, hm, -, hΨ⟩, h_step_10456⟩ := H
  have aux_sym_2965 : Γ.aux_decl_53 0 = Γ.S + 1 := by simp [aux_sym_190.aux_decl_53]
  rw [aux_sym_2965] at hΛ hC
  rw [le_div_iff₀ (by positivity)] at hX
  have hX2 : 2 ^ I * card X ≤ B := by exact_mod_cast (by linarith : (2 ^ I * card X : ℝ) ≤ B)
  have hs0 : Γ.aux_decl_53 0 ≤ 2 ^ (a * I) := by omega
  have hz2 : z ^ 2 ≤ 2 ^ (a * I) := by omega
  have he : ∀ κ x, AuxNs6840 0 (P.i₀ + k) (V κ x) := fun κ x => by
    rw [hV]
    exact AuxNs6840.aux_sym_39 fun a _ => (AuxNs6840.aux_decl_100 fun v _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul
      (AuxNs6840.aux_decl_100 fun j _ => (show AuxNs5922 𝓜 D₀ aux_sym_1403 _ _ _ from h_step_31185 v j κ).2.1 _)).mul (AuxNs5954.aux_sym_294 _).aux_sym_2
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance,
      inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => AuxNs2194.aux_sym_3238 π (m · · κ) (st · · κ) v i,
    fun v c κ => AuxNs2194.aux_sym_7660 π cl (m · · κ) (op · · κ) v c, aux_sym_5829, V, of_option_lem_5 h_step_35311 he k' hF,
    hR.trans h1,
    by simpa using (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hX2))).trans h2, hX2.trans h3,
    by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, fun κ o => AuxNs2194.aux_eq_lem_16286 _ _ _ (h_step_39948 κ o),
    fun κ t => AuxNs2194.aux_ne_lem_203 _ _ _ t, fun κ x => (hV κ x).trans (AuxNs2194.aux_sym_42 ..)⟩
  · rintro v (i | i)
    exacts [((hst v i).map fun o => o.map (·.map Sum.inl)).aux_sym_7055 hs0 hs0,
      ((hm i.1 _).map (AuxNs2194.aux_sym_4236 π aux_sym_5128 v i)).aux_sym_7055 hz2 hs0]
  · rintro v (j | i)
    exacts [((aux_sym_9255 v j).map fun g (w : Λ ⊕ D × Bool × Fin z → aux_sym_7815 l) => g (w ∘ Sum.inl)).aux_sym_7055 hs0 hs0,
        ((hm i.1 _).map (AuxNs2194.aux_sym_8631 cl (aux_sym_7815 l) i)).aux_sym_7055 hz2 hs0]
  · rintro v (j | i) κ
    exacts [(AuxNs5922.aux_sym_9758 (show AuxNs5922 𝓜 D₀ aux_sym_1403 _ _ _ from h_step_31185 v j κ)
      fun i => some (Sum.inl i : Λ ⊕ D × Bool × Fin z)).1, by
      show AuxNs2194.aux_sym_8631 cl (aux_sym_7815 l) i _ = 1 ∨ 𝓜.aux_sym_6738 _ (AuxNs2194.aux_sym_8631 cl (aux_sym_7815 l) i _)
      unfold AuxNs2194.aux_sym_8631; split_ifs
      exacts [(AuxNs5922.eq (D := 0) (aux_sym_1403 := 0) (i := 0) h _ _).1, .inl rfl]]
  · intro κ hκ
    have hl := sum_le_of_card_lem_14 (hΨ κ hκ) h_step_10456
    have c1 := AuxNs2194.aux_le_lem_100 (z := z) π cl (m · · κ) (st · · κ) (op · · κ)
    have c2 := AuxNs2194.sum_le_lem_150 (z := z) π (m · · κ) (st · · κ)
    rw [aux_eq_lem_13941, aux_eq_lem_13941] at c1
    rw [aux_eq_lem_13941] at c2
    refine ⟨(c1.trans (Nat.add_le_add (hN κ hκ) (Nat.mul_le_mul_left 4
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hl)))).trans h5, ?_⟩
    convert (Nat.mul_le_mul_left (2 ^ I) c2).trans
      (by rw [mul_left_comm]; omega : 2 ^ I * (2 * ∑ k, ∑ o, m k o κ) ≤ a * n)

private lemma aux_sym_5798 {hyp : AuxNs3363 → AuxNs841 → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ}
    (hD : 4 ≤ card D)
    (h : AuxNs4126 hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a)
    (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : aux_sym_10920 l} {aux_sym_5750 : Val} (hM : AuxNs2525 𝓜 aux_sym_5750) {p : AuxNs841} {P : AuxStruct66}
    (hV : aux_sym_5750.AuxNs149 P.aux_sym_2504.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : aux_sym_5750.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (aux_sym_2050 hM P.aux_sym_2504.D (2 * s)) p j)
    {T' T y n σ₁ : ℕ}
    (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (aux_sym_5750.a + 3) ^ 2 * y * 2 ^ T') (hT : (aux_sym_5750.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T')
    (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.aux_sym_2504.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.aux_sym_2504.s ≤ P.h)
    (hp : p.AuxNs1035 P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (zmodDef T → Pl → F) → aux_sym_7418}
    (hφ : @AuxNs5964 aux_sym_5750 _ _ y φ) :
    cardOptionSumDef_5 𝓜 P ((e + 1) * I) σ₁ a I n
      fun x : Pl × zmodDef T' → aux_sym_7815 l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  have S := aux_decl_373 (d := card D) hI a1
  generalize 2 ^ ((c + 3) * I) = z at S
  haveI : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hY⟩ := aux_sym_7415 (α := aux_sym_5750.a + 3) a3 (by omega) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have f1 : c * I * B * z ≤ 2 ^ (a * I) * n := by rw [hB]; linarith [Nat.mul_le_mul_right n S.index]
  have f2 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.cells]
  have aux_sym_2616 : c * 2 ^ I * (z * σ₁) ≤ B := by
    rw [hB]; linarith [Nat.mul_le_mul_right σ₁ S.aux_sym_8943, Nat.mul_le_mul_right (2 * n) hD]
  have aux_sym_9157 : card D * (B * z) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.tags]
  have aux_sym_2090 : (5 * c + 1) * B ≤ a * n := by rw [hB]; linarith [Nat.mul_le_mul_right n a2]
  obtain ⟨Γ, hΓ, H⟩ := h I (aux_decl_516 hM P.aux_sym_2504.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _)
    _ _ _ _ _ _
    ⟨rfl, hF, hc, hp⟩ hg (show 0 + e * I ≤ (e + 1) * I by rw [Nat.succ_mul]; omega) (S.load _ hα) hY
    ((zero_add _).trans_le f1) f2 aux_sym_2616 (aux_sym_697 hM (by omega) (hα.trans S.arity) hV hD ε hy hP hφ
      (by rw [hB, hn]))
  rw [← Nat.cast_mul] at H
  have key : B + c * I * B + 4 * (c * B) ≤ (5 * c + 1) * B * I := by
    obtain ⟨I', rfl⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
    linarith [Nat.zero_le (c * I' * B), Nat.zero_le (I' * B)]
  rw [show (e + 1) * I = 0 + e * I + I by ring] at hF ⊢
  exact aux_lem_324 (h := hM) (z := z) (k' := I) (B' := c * B) H hF ((zero_add _).trans_le f1) aux_sym_9157
    (by linarith [Nat.zero_le (c * B)])
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hΓ _) _) _).trans S.last)
    (key.trans (by linarith [Nat.mul_le_mul_right I aux_sym_2090])) (by linarith [Nat.zero_le (c * B)])

theorem aux_sym_216 (hR : auxDef_1158) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G]
    (fl : G → Equiv.Perm (zmodDef k)) (β ld : ℕ),
    0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, hk⟩ := hR C
  refine ⟨n, k₀, fun k hk₀ G _ fl β ld hG h_step_49339 hβ h_step_42921 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, hS⟩ := hk k hk₀ G fl β ld hG h_step_49339 hβ h_step_42921
  refine ⟨(c + 3) * (2 * c + 2 * card D + 20) + (5 * c + 1) * (card D * 2) + (c + f) +
      (e + 1) * (16 + 3 * card (zmodDef k) ^ 2) +
      (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (zmodDef k)))),
    e + 1, Nat.one_le_iff_ne_zero.2 (by positivity), by omega, ?_⟩
  intro aux_sym_5750 V D₀ i₀ l s I p h_step_19176 hle h_step_1174 hs hI hα hg
  obtain ⟨𝓜, hM, h1, h2, h3, h4⟩ := aux_le_lem_3627 fl β ld h_step_19176 hle hs hg
  refine ⟨𝓜, h1.trans (Nat.add_le_add_left ?_ _), fun k => (h2 k).trans (by omega), h3, ?_⟩
  · rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega)
  intro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ h_step_42762 hi hF hc hp φ hφ
  subst hi
  exact aux_sym_5798 hD hS (by omega) (by omega) (by omega) hM
    (fun t => ⟨(h_step_1174 t).1, (h_step_1174 t).2.1, fun v => ((h_step_1174 t).2.2 v).trans (by exact_mod_cast h_step_42762)⟩)
    hs hI hα
    (h4 _ h_step_42762) ε hy hP hn hT hσ hF hc hp hφ

end
end aux_sym_4249.AuxNs385.AuxNs429
