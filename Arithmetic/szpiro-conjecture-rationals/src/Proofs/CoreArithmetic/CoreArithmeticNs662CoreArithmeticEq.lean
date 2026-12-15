module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic3832
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]

set_option linter.unusedSectionVars false

theorem core_arithmetic_eq_lem_6280 {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

theorem core_arithmetic_eq_lem_17136 {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p := (ite_ne_right_iff.1 h).1

def IsCoreArithmeticEqPred2836 (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then core_arithmetic_prop_lem_1934 S fun v => (z v).2 else if ∀ v, (z v).2 = m₀ then 1 else 0

private def absDef_24 {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) := {i | b (a i)}

private theorem core_arithmetic_eq_lem_7960 {A : Type} [Fintype A] {n : ℕ} (b : A → Bool) (a : Fin n → A) :
    #(absDef_24 b a) = card_le_of_mvpoly_poly_lem_20 b a true := by
  unfold absDef_24 card_le_of_mvpoly_poly_lem_20
  congr

private theorem core_arithmetic_iff_lem_4 (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M) (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  refine ⟨fun P μ k => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm k) else m₀,
    fun P ν i => if h : #P = n₁ ∧ i ∈ P then ν (P.equivFinOfCardEq h.1 ⟨i, h.2⟩) else m₀,
    fun P hP => ⟨fun μ μ' => ?_, fun ν ν' => ⟨fun h => funext fun k => ?_, ?_⟩, fun ν i hi => by simp [hi]⟩⟩
  · simp only [hP, dite_true, funext_iff]
    exact ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩), fun h k => h _ (Subtype.prop _)⟩
  · simpa [hP] using h _ ((P.equivFinOfCardEq hP).symm k).2
  · rintro rfl _ _
    rfl

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem core_arithmetic_mem_lem_1106 (z : ∀ v, Fin n → X v × M) :
    tensorPower n (IsCoreArithmeticEqPred2836 b o S m₀ T) z = tensorPower n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ absDef_24 (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ absDef_24 (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [tensorPower, IsCoreArithmeticEqPred2836, prod_mul_distrib]
  congr 1
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1 = true
    · rw [ite_eq_left hi, core_arithmetic_prop_lem_1934, ite_eq_left fun u hu v core_arithmetic_eq_lem_15176 => h.1 u hu v core_arithmetic_eq_lem_15176 i (by simp [absDef_24, hi])]
    · rw [ite_eq_right hi, ite_eq_left fun v => h.2 v i (by simp [absDef_24, hi])]
  · by_contra coeff_ne_zero_of_val_lem
    have h1 := fun i => prod_ne_zero_iff.1 coeff_ne_zero_of_val_lem i (mem_univ i)
    refine h ⟨fun u hu v core_arithmetic_eq_lem_15176 i hi => ?_, fun v i hi => ?_⟩
    · have h2 := h1 i
      rw [ite_eq_left (by simpa [absDef_24] using hi), core_arithmetic_prop_lem_1934] at h2
      exact core_arithmetic_eq_lem_17136 h2 u hu v core_arithmetic_eq_lem_15176
    · have h2 := h1 i
      rw [ite_eq_right (by simpa [absDef_24] using hi)] at h2
      exact core_arithmetic_eq_lem_17136 h2 v

private theorem core_arithmetic_eq_lem_24976 (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : tensorPower n T x ≠ 0) (v : V) : absDef_24 (b v) (x v) = absDef_24 (b o) (x o) :=
  filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem sum_eq_lem_1148 (wt : ∀ v, X v → ℝ) (c : ℝ) (x : ∀ v, Fin n → X v) :
    ∑ v, ∑ i, (wt v (x v i) + if v = o ∧ b v (x v i) then c else 0) =
      ∑ v, ∑ i, wt v (x v i) + #(absDef_24 (b o) (x o)) * c := by
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]) (by simp)]
  simp [absDef_24, ← sum_filter]

theorem core_arithmetic_ne_zero_lem_524 (h0 : T ≠ 0) : IsCoreArithmeticEqPred2836 b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [IsCoreArithmeticEqPred2836, core_arithmetic_prop_lem_1934] using hx⟩

private theorem log_card_eq_lem_10 (n₁ : ℕ) :
    Real.log (Fintype.card (Fin n₁ → M)) = n₁ * Real.log (Fintype.card M) := by simp

private theorem log_card_le_lem_294 (φ : CoreArithmeticNs1488 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.IsAbsExistsPred88 (IsCoreArithmeticEqPred2836 b o S m₀ T) (fun v a => wt v a.1) ≤
      φ.IsAbsExistsPred88 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.core_arithmetic_le_lem_1420 (core_arithmetic_ne_zero_lem_524 h0) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := core_arithmetic_eq_lem_23474 hz
  set τ : ∀ v, X v → ℕ := fun v => card_le_of_mvpoly_poly_lem_20 Prod.fst (z v)
  set n₁ := #(absDef_24 (b o) fun i => (z o i).1) with hn₁
  obtain ⟨enc, _, h_exp_eq_hyp_4⟩ := core_arithmetic_iff_lem_4 m₀ n n₁
  have core_arithmetic_le_lem_6836 (x : ∀ v, Fin n → X v × M) (hx : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (x v) = σ v) :
      poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ (fun v i => (x v i).1) = tensorPower n T fun v i => (x v i).1 :=
    core_arithmetic_eq_lem_2220 _ _ fun v => core_arithmetic_eq_lem_19602 Prod.fst ((hx v).trans (hσ v).symm)
  have hτ : poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ (fun v i => (z v i).1) ≠ 0 := by
    have h1 := sum_ne_zero_lem_68 hz
    rw [core_arithmetic_mem_lem_1106] at h1
    exact core_arithmetic_le_lem_6836 z hσ ▸ left_ne_zero_of_mul h1
  have hτ' : poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ ≠ 0 := Function.ne_iff.2 ⟨_, hτ⟩
  have hres : CoreArithmeticNs1646 (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) (IsCoreArithmeticEqPred2836 b o S m₀ T) n σ)
      (tensorKronecker (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) (core_arithmetic_prop_lem_1934 (A := Fin n₁ → M) S)) := by
    refine core_arithmetic_prop_lem_974 (fun v a => (fun i => (a i).1, enc (absDef_24 (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => card_le_of_mvpoly_poly_lem_20 (fun a => a) a = σ v ∧ ∀ i ∉ absDef_24 (b v) fun i => (a i).1, (a i).2 = m₀)
      (fun x hx => ?_) fun x hx => ?_
    · rw [core_arithmetic_eq_lem_2220 _ _ fun v => (hx v).1, core_arithmetic_mem_lem_1106, tensorKronecker, core_arithmetic_le_lem_6836 x fun v => (hx v).1]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun coeff_ne_zero_of_val_lem => ?_)
      have hm := core_arithmetic_eq_lem_24976 hb coeff_ne_zero_of_val_lem
      have hcard : #(absDef_24 (b o) fun i => (x o i).1) = n₁ := by
        rw [hn₁, core_arithmetic_eq_lem_7960, core_arithmetic_eq_lem_7960]
        exact congrFun (core_arithmetic_eq_lem_19602 (fun a : X o × M => b o a.1) ((hx o).1.trans (hσ o).symm)) true
      simp only [core_arithmetic_prop_lem_1934, hm, (h_exp_eq_hyp_4 _ hcard).1]
      exact core_arithmetic_eq_lem_6280 (and_iff_left fun v => hm v ▸ (hx v).2)
    · by_contra coeff_ne_zero_of_val_lem
      have h1 := sum_ne_zero_lem_68 coeff_ne_zero_of_val_lem
      rw [core_arithmetic_mem_lem_1106] at h1
      exact hx fun v => ⟨core_arithmetic_eq_lem_23474 coeff_ne_zero_of_val_lem v, core_arithmetic_eq_lem_24976 hb (left_ne_zero_of_mul h1) v ▸
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1.2 v⟩
  have h1 := φ.mono hres hp
  have h2 := φ.core_arithmetic_le_lem_1916 (fun _ a => a)
    (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) T n τ hτ'
  rw [φ.unit S hτ', log_card_eq_lem_10] at h1
  rw [sum_eq_lem_1074 _ (core_arithmetic_eq_lem_23474 hτ), sum_eq_lem_1148] at h2
  rw [sum_eq_lem_1074 _ hσ]
  linarith

private theorem log_card_le_lem_214 (φ : CoreArithmeticNs1488 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    (φ.IsAbsExistsPred88 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) ≤
      φ.IsAbsExistsPred88 (IsCoreArithmeticEqPred2836 b o S m₀ T) fun v a => wt v a.1 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.core_arithmetic_le_lem_1420 h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hτ := core_arithmetic_eq_lem_23474 hz
  set n₁ := #(absDef_24 (b o) (z o)) with hn₁
  obtain ⟨_, dec, h_exp_eq_hyp_4⟩ := core_arithmetic_iff_lem_4 m₀ n n₁
  have h1 := φ.unit (M := Fin n₁ → M) S hp
  have h2 := φ.core_arithmetic_le_of_sum_lem_36 (T := IsCoreArithmeticEqPred2836 b o S m₀ T) (wt := fun v a => wt v a.1) (w := IsSumEqPred24 wt τ)
    (R := tensorKronecker (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) (core_arithmetic_prop_lem_1934 (A := Fin n₁ → M) S))
    (fun v a i => (a.1 i, dec (absDef_24 (b v) a.1) a.2 i)) (fun v a => card_le_of_mvpoly_poly_lem_20 (fun a => a) a.1 = τ v)
    (fun x hx => ?_) (fun x hx => by rw [tensorKronecker, core_arithmetic_eq_zero_lem_242 _ T hx, zero_mul])
    (fun x hx => (sum_eq_lem_1074 wt hx).le) (core_arithmetic_ne_zero_lem_108 hp (core_arithmetic_ne_zero_lem_664 S))
  · rw [log_card_eq_lem_10] at h1
    rw [sum_eq_lem_1074 _ hτ, sum_eq_lem_1148, ← sum_eq_lem_1074 wt hτ]
    linarith
  · rw [tensorKronecker, core_arithmetic_eq_lem_2220 _ T hx, core_arithmetic_mem_lem_1106]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun coeff_ne_zero_of_val_lem => ?_)
    have hm := core_arithmetic_eq_lem_24976 hb coeff_ne_zero_of_val_lem
    have hcard : #(absDef_24 (b o) (x o).1) = n₁ := by
      refine Eq.trans ?_ hn₁.symm
      rw [core_arithmetic_eq_lem_7960, core_arithmetic_eq_lem_7960, core_arithmetic_eq_lem_19602 (b o) ((hx o).trans (hτ o).symm)]
    simp only [core_arithmetic_prop_lem_1934, hm, (h_exp_eq_hyp_4 _ hcard).2.1]
    exact core_arithmetic_eq_lem_6280 (and_iff_left fun v => (h_exp_eq_hyp_4 _ hcard).2.2 _).symm

theorem log_card_eq_lem_8 (φ : CoreArithmeticNs1488 V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.IsAbsExistsPred88 (IsCoreArithmeticEqPred2836 b o S m₀ T) (fun v a => wt v a.1) =
      φ.IsAbsExistsPred88 T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 :=
  le_antisymm (log_card_le_lem_294 φ h0 hb wt) (log_card_le_lem_214 φ h0 hb wt)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
