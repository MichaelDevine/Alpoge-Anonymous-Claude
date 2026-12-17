module
public import Proofs.Measure.MeasureZmodPrimeLe86
public import Proofs.Measure.MeasureZmodDistLe83
public import Proofs.Measure.MeasureZmodDist68
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureDistLog11
public import Proofs.Measure.MeasureZmodNnreal34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem aux_lem_15176 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (e : Γ ≃ Δ) :
    AuxNs2909 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

private theorem of_nnreal_lem_307 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (θ : ℝ≥0) :
    AuxNs5949 n fun i μ => min (a i μ) θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

private theorem of_nnreal_lem_9 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (θ : ℝ≥0) :
    AuxNs5949 n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) _, fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

omit [DecidableEq σ] in
private theorem of_nnreal_card_lem_10 {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hx : AuxNs2219 ω S n x)
    (hy : AuxNs2219 ω S n y) (hc : (Fintype.card σ : ℝ) + Fintype.card σ' ≤ S) :
    AuxNs2219 ω S n fun P => Sum.elim (x P) (y P) := by
  refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, ?_, hx.2.2⟩
  · cases β with
    | inl α => exact (hx.1 P hP).1 α
    | inr α => exact (hy.1 P hP).1 α
  · cases β with
    | inl α => exact (hx.1 P hP).2 α m μ
    | inr α => exact (hy.1 P hP).2 α m μ
  · rw [Fintype.card_sum]; push_cast; exact hc

omit [DecidableEq σ] in
private theorem of_nnreal_lem_74 {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : AuxNs2219 ω S n a) (θ : ℝ≥0) : AuxNs2219 ω S n fun P α i μ => min (a P α i μ) θ :=
  ⟨fun P hP => ⟨fun α => of_nnreal_lem_307 ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [DecidableEq σ] in
private theorem of_nnreal_lem_239 {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : AuxNs2219 ω S n a) (θ : ℝ≥0) : AuxNs2219 ω S n fun P α i μ => a P α i μ - θ :=
  ⟨fun P hP => ⟨fun α => of_nnreal_lem_9 ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr tsub_le_self).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem aux_lem_4101 {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ}
    (hq : AuxNs2627 ω S n q) (hq' : AuxNs2627 ω S n q') : AuxNs2627 ω S n (Sum.elim q q') := fun β => by
  cases β with
  | inl α => exact hq α
  | inr α => exact hq' α

private theorem of_nnreal_lem_425 {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : AuxNs2219 ω S n fun P => Sum.elim (x P) (y P)) {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.AuxNs346 ω S n (fun P => Sum.elim (x P) (y P)) (Sum.elim q q') B e) :
    w.AuxNs346 ω S n (fun P => Sum.elim (y P) (x P)) (Sum.elim q' q) B e := by
  intro X hX
  let aux_sym_2220 : ((β : σ' ⊕ σ) → ZMod (Sum.elim q' q β)) ≃ ((β : σ ⊕ σ') → ZMod (Sum.elim q q' β)) :=
    { toFun := fun c β => match β with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c β => match β with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext β; cases β <;> rfl
      right_inv := fun c => by funext β; cases β <;> rfl }
  let Y : (β : σ ⊕ σ') → aux_sym_1797 → ZMod (Sum.elim q q' β) := fun β o => aux_sym_2220 (fun γ => X γ o) β
  have hY : AuxNs2909 fun o β => Y β o := aux_lem_15176 hX aux_sym_2220
  have h1 := (h Y hY).aux_sym_89 hst (Equiv.sumComm σ σ')
  have e1 : (fun P => Sum.elim (y P) (x P)) = fun P => Sum.elim (x P) (y P) ∘ (Equiv.sumComm σ σ').symm := by
    funext P β; cases β <;> rfl
  have e2 : (fun β => aux_sym_1850 (X β)) = (fun β => aux_sym_1850 (Y β)) ∘ (Equiv.sumComm σ σ').symm := by
    funext β; cases β <;> rfl
  rw [e1, e2]; exact h1

private theorem of_nnreal_lem_31 {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a) (hb : AuxNs2219 ω S n b) (hab : AuxNs2219 ω S n (a + b))
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : AuxNs2627 ω S n q) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1)
    (aux_sym_7719 : e' ≤ 1) (h : w.AuxNs346 ω S n a q B e) (h' : w.AuxNs346 ω S n b q B' e') :
    w.AuxNs346 ω S n (a + b) q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  intro X hX
  exact AuxNs1686.AuxNs3528.add hreg (aux_lem_33213 hS ha hq hX) (aux_lem_33213 hS hb hq hX) (aux_lem_33213 hS hab hq hX) hB hB'
    he aux_sym_7719 (h X hX) (h' X hX)

private theorem aux_le_lem_10218 {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) :
    1 ≤ S ∧ S ^ 30 ≤ G ∧ 1 / S ≤ 1 ∧ 0 ≤ G := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h_step_38790 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS (by norm_num)
  have hG := hreg.2.1
  refine ⟨hS, h_step_38790.trans hG, by rw [div_le_one (by linarith)]; exact hS, ?_⟩
  have : (0 : ℝ) ≤ S ^ 50 := by positivity
  linarith

theorem AuxNs1686.AuxNs346.aux_decl_243 {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : AuxNs2627 ω S n q)
    (h_step_40633 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.AuxNs346 ω S n a q B e) :
    w.AuxNs346 ω S n (fun P α i μ => min (a P α i μ) θ) q (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, h_step_38790, hS', h_step_41509⟩ := aux_le_lem_10218 hreg
  have hS0 : (0 : ℝ) < S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra aux_sym_8036
    rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
    have := ω.aux_sym_7409
    simp [aux_sym_8036] at this
  have h_step_14798 : (0 : ℝ) < S ^ 20 := by positivity
  let q' : σ → ℕ := fun α => ⌊(q α : ℝ) / S ^ 20⌋₊
  have h_step_2634 : ∀ α, ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q' α := by
    intro α P hP
    have h_step_21241 := h_step_40633 α P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have h_step_43576 : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ hP1
    have h_step_24726 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hlt := Nat.lt_floor_add_one ((q α : ℝ) / S ^ 20)
    have h_step_31637 : S ^ 40 = S ^ 20 * S ^ 20 := by ring
    have aux_sym_2075 : 8 * (P : ℝ) ^ n * S ^ 20 ≤ (q α : ℝ) / S ^ 20 := by
      rw [le_div_iff₀ h_step_14798]; nlinarith
    have h1 : 1 ≤ (P : ℝ) ^ n * S ^ 20 := by nlinarith
    have : (q' α : ℝ) = (⌊(q α : ℝ) / S ^ 20⌋₊ : ℝ) := rfl
    linarith
  have h_step_27720 : ∀ α, (0 : ℝ) < q' α := fun α => by
    have h := h_step_2634 α P₀ hP₀
    have : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast P₀.prop.pos
    have : 0 < 4 * (P₀ : ℝ) ^ n * S ^ 20 := by positivity
    linarith
  have : ∀ α, NeZero (q' α) := fun α => ⟨fun h0 => by have := h_step_27720 α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have h_step_55426 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α := fun α => by
    have := Nat.floor_le (a := (q α : ℝ) / S ^ 20) (by positivity)
    exact (le_div_iff₀ h_step_14798).mp this
  have hq' : AuxNs2627 ω S n q' := fun α => by
    refine ⟨?_, h_step_2634 α⟩
    have hle : (q' α : ℝ) ≤ q α := by
      have := h_step_55426 α
      have : (q' α : ℝ) ≤ (q' α : ℝ) * S ^ 20 := le_mul_of_one_le_right (h_step_27720 α).le (one_le_pow₀ hS1)
      linarith
    exact (Real.log_le_log (h_step_27720 α) hle).trans (hq α).1
  have aux_sym_2720 := AuxNs1686.AuxNs346.split hreg ha hσ hq hq' h_step_55426 hθ (by linarith) (by linarith) h
  have hst := of_nnreal_card_lem_10 (of_nnreal_lem_74 ha θ) (of_nnreal_lem_239 ha θ) (by linarith)
  have hd := AuxNs1686.AuxNs346.drop hreg (a := fun P α i μ => min (a P α i μ) θ) (a' := fun P α i μ => a P α i μ - θ) hst
    (aux_lem_4101 hq hq') (by linarith) (by linarith) aux_sym_2720
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem AuxNs1686.AuxNs346.aux_sym_23 {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : AuxNs2627 ω S n q) (hq' : AuxNs2627 ω S n q') (h_step_55426 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : w.AuxNs346 ω S n a q B e) :
    w.AuxNs346 ω S n (fun P α i μ => a P α i μ - θ) q' (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, h_step_38790, hS', h_step_41509⟩ := aux_le_lem_10218 hreg
  have aux_sym_2720 := AuxNs1686.AuxNs346.split hreg ha hσ hq hq' h_step_55426 hθ (by linarith) (by linarith) h
  have h_step_12413 := of_nnreal_lem_425 (of_nnreal_card_lem_10 (of_nnreal_lem_74 ha θ) (of_nnreal_lem_239 ha θ) (by linarith)) aux_sym_2720
  have hst := of_nnreal_card_lem_10 (of_nnreal_lem_239 ha θ) (of_nnreal_lem_74 ha θ) (by linarith)
  have hd := AuxNs1686.AuxNs346.drop hreg (a := fun P α i μ => a P α i μ - θ) (a' := fun P α i μ => min (a P α i μ) θ) hst
    (aux_lem_4101 hq' hq) (by linarith) (by linarith) h_step_12413
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem AuxNs1686.AuxNs346.aux_sym_50 {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : AuxNs2627 ω S n q) (hq' : AuxNs2627 ω S n q') (h_step_55426 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.AuxNs346 ω S n a q B e) : w.AuxNs346 ω S n a q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hc := AuxNs1686.AuxNs346.aux_sym_23 hreg ha hσ hq hq' h_step_55426 (θ := 0) (by rw [NNReal.coe_zero]; linarith [hreg.1]) hB he h
  simpa only [tsub_zero] using hc

theorem AuxNs1686.AuxNs346.aux_decl_351 {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hb : AuxNs2219 ω S n b) (hab : AuxNs2219 ω S n (a + b)) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (hq : AuxNs2627 ω S n q) (h_step_40633 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (h_step_45557 : B + B' + S ^ 30 ≤ G) (he : e ≤ 1) (aux_sym_7719 : e' ≤ 1)
    (hee : e + e' + 1 / S ≤ 1) (h : w.AuxNs346 ω S n a q B e) (h' : w.AuxNs346 ω S n b q B' e') :
    w.AuxNs346 ω S n (fun P α i μ => min (a P α i μ + b P α i μ) 1) q (B + B' + 3 * S ^ 30) (e + e' + 3 / S) := by
  obtain ⟨hS1, h_step_38790, hS', h_step_41509⟩ := aux_le_lem_10218 hreg
  have hs := of_nnreal_lem_31 hreg ha hb hab hq hB hB' he aux_sym_7719 h h'
  have hm := AuxNs1686.AuxNs346.aux_decl_243 hreg hab hσ hq h_step_40633 (θ := 1) (by rw [NNReal.coe_one]; exact hS1) h_step_45557 hee hs
  have e1 : B + B' + 3 * S ^ 30 = B + B' + S ^ 30 + 2 * S ^ 30 := by ring
  have e2 : e + e' + 3 / S = e + e' + 1 / S + 2 / S := by ring
  rw [e1, e2]; exact hm

theorem AuxNs1686.AuxNs346.add {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hb : AuxNs2219 ω S n b) (hab : AuxNs2219 ω S n (a + b)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : AuxNs2627 ω S n q)
    {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (aux_sym_7719 : e' ≤ 1) (h : w.AuxNs346 ω S n a q B e)
    (h' : w.AuxNs346 ω S n b q B' e') : w.AuxNs346 ω S n (a + b) q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  exact of_nnreal_lem_31 hreg ha hb hab hq hB hB' he aux_sym_7719 h h'

theorem AuxNs1686.AuxNs346.smul {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : AuxNs2219 ω S n (c • a)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : AuxNs2627 ω S n q) {B e : ℝ}
    (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.AuxNs346 ω S n a q B e) :
    w.AuxNs346 ω S n (c • a) q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  intro X hX
  exact AuxNs1686.AuxNs3528.smul hreg (aux_lem_33213 hS ha hq hX) hc (aux_lem_33213 hS hca hq hX) hB he hce (h X hX)

theorem AuxNs1686.AuxNs346.aux_sym_39 {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {ι : Type} (s : Finset ι) (hs : (s.card : ℝ) ≤ S)
    {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ s, AuxNs2219 ω S n (a i)) (hsum : AuxNs2219 ω S n (∑ i ∈ s, a i))
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : AuxNs2627 ω S n q) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.AuxNs346 ω S n (a i) q (B i) (e i)) :
    w.AuxNs346 ω S n (∑ i ∈ s, a i) q (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  intro X hX
  exact AuxNs1686.AuxNs3528.aux_sym_39 hreg s hs (fun i hi => aux_lem_33213 hS (ha i hi) hq hX) (aux_lem_33213 hS hsum hq hX) hB hBs he
    (fun i hi => h i hi X hX)

end aux_sym_9833
