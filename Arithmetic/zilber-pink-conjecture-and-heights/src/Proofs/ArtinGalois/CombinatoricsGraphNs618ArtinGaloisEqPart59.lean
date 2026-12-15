module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Drop
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureMemPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem artin_galois_eq_lem_4686 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) (e : Γ ≃ Δ) :
    MatrixLinearNs1134 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

private theorem artin_galois_eq_lem_6380 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (θ : ℝ≥0) :
    ConvexMeasureNs1910 n fun i μ => min (a i μ) θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

private theorem artin_galois_eq_lem_208 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (θ : ℝ≥0) :
    ConvexMeasureNs1910 n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) _, fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

omit [DecidableEq σ] in
private theorem artin_galois_eq_of_prime_card_lem_6 {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hx : ConvexMeasureShapesNs ω S n x)
    (hy : ConvexMeasureShapesNs ω S n y) (hc : (Fintype.card σ : ℝ) + Fintype.card σ' ≤ S) :
    ConvexMeasureShapesNs ω S n fun P => Sum.elim (x P) (y P) := by
  refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, ?_, hx.2.2⟩
  · cases γ with
    | inl α => exact (hx.1 P hP).1 α
    | inr α => exact (hy.1 P hP).1 α
  · cases γ with
    | inl α => exact (hx.1 P hP).2 α m μ
    | inr α => exact (hy.1 P hP).2 α m μ
  · rw [Fintype.card_sum]; push_cast; exact hc

omit [DecidableEq σ] in
private theorem artin_galois_eq_of_prime_lem_20 {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : ConvexMeasureShapesNs ω S n a) (θ : ℝ≥0) : ConvexMeasureShapesNs ω S n fun P α i μ => min (a P α i μ) θ :=
  ⟨fun P hP => ⟨fun α => artin_galois_eq_lem_6380 ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [DecidableEq σ] in
private theorem artin_galois_eq_of_prime_lem_66 {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : ConvexMeasureShapesNs ω S n a) (θ : ℝ≥0) : ConvexMeasureShapesNs ω S n fun P α i μ => a P α i μ - θ :=
  ⟨fun P hP => ⟨fun α => artin_galois_eq_lem_208 ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr tsub_le_self).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem artin_galois_prop_lem_398 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ}
    (hq : w.ArtinGaloisNs1154 ω S n q) (hq' : w.ArtinGaloisNs1154 ω S n q') : w.ArtinGaloisNs1154 ω S n (Sum.elim q q') := fun γ => by
  cases γ with
  | inl α => exact hq α
  | inr α => exact hq' α

private theorem artin_galois_eq_of_prime_lem_134 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : ConvexMeasureShapesNs ω S n fun P => Sum.elim (x P) (y P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.ConvexMeasureNs74 ω S n (fun P => Sum.elim (x P) (y P)) β (Sum.elim q q') B e) :
    w.ConvexMeasureNs74 ω S n (fun P => Sum.elim (y P) (x P)) β (Sum.elim q' q) B e := by
  intro X hX
  let matrix_linear_eq_lem_2540 : ((γ : σ' ⊕ σ) → convexMeasureDef_696 w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → convexMeasureDef_696 w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → towerBound → convexMeasureDef_696 w.D (Sum.elim q q' γ) := fun γ o => matrix_linear_eq_lem_2540 (fun δ => X δ o) γ
  have hY : MatrixLinearNs1134 fun o γ => Y γ o := artin_galois_eq_lem_4686 hX matrix_linear_eq_lem_2540
  have h1 := (h Y hY).tensor_liouville_eq_of_matrix_lem hst (Equiv.sumComm σ σ')
  have e1 : (fun P => Sum.elim (y P) (x P)) = fun P => Sum.elim (x P) (y P) ∘ (Equiv.sumComm σ σ').symm := by
    funext P γ; cases γ <;> rfl
  have e2 : (fun γ o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X γ o)) =
      (fun γ o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (Y γ o)) ∘ (Equiv.sumComm σ σ').symm := by
    funext γ; cases γ <;> rfl
  rw [e1, e2]; exact h1

private theorem artin_galois_prop_of_prime_lem_4 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a) (hb : ConvexMeasureShapesNs ω S n b) (hab : ConvexMeasureShapesNs ω S n (a + b))
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.ArtinGaloisNs1154 ω S n q) {B B' e e' : ℝ} (hB : B ≤ G)
    (hB' : B' ≤ G) (he : e ≤ 1) (matrix_linear_eq_zero_lem_1192 : e' ≤ 1) (h : w.ConvexMeasureNs74 ω S n a β q B e) (h' : w.ConvexMeasureNs74 ω S n b β q B' e') :
    w.ConvexMeasureNs74 ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact CombinatoricsGraphNs232.ConvexMeasureNs1088.add hreg (artin_galois_prop_lem_3100 w hS hreg.2.1 ha hq hX) (artin_galois_prop_lem_3100 w hS hreg.2.1 hb hq hX)
    (artin_galois_prop_lem_3100 w hS hreg.2.1 hab hq hX) hB hB' he matrix_linear_eq_zero_lem_1192 (h X hX) (h' X hX)

private theorem artin_galois_le_lem_3596 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) :
    1 ≤ S ∧ S ^ 30 ≤ G ∧ 1 / S ≤ 1 ∧ 0 ≤ G := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h_le_hyp_10858 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS (by norm_num)
  have hG := hreg.1.2.1
  refine ⟨hS, h_le_hyp_10858.trans hG, by rw [div_le_one (by linarith)]; exact hS, ?_⟩
  have : (0 : ℝ) ≤ S ^ 50 := by positivity
  linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.exp_le_of_measurable_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.ArtinGaloisNs1154 ω S n q)
    (h_le_hyp_11334 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.ConvexMeasureNs74 ω S n a β q B e) :
    w.ConvexMeasureNs74 ω S n (fun P α i μ => min (a P α i μ) θ) β q (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, h_le_hyp_10858, hS', h_ne_zero_hyp_1506⟩ := artin_galois_le_lem_3596 hreg
  have hS0 : (0 : ℝ) < S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra coeff_ne_zero_of_val_lem
    rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
    have := ω.artin_galois_eq_of_sum_lem_26
    simp [coeff_ne_zero_of_val_lem] at this
  have h_le_hyp_4048 : (0 : ℝ) < S ^ 20 := by positivity
  let q' : σ → ℕ := fun α => ⌊(q α : ℝ) / S ^ 20⌋₊
  have h_mem_hyp_244 : ∀ α, ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q' α := by
    intro α P hP
    have h_dvd_hyp_98 := h_le_hyp_11334 α P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have h_mem_hyp_3346 : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ hP1
    have h_le_hyp_6874 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hlt := Nat.lt_floor_add_one ((q α : ℝ) / S ^ 20)
    have h_eq_hyp_5498 : S ^ 40 = S ^ 20 * S ^ 20 := by ring
    have log_height_le_lem_26 : 8 * (P : ℝ) ^ n * S ^ 20 ≤ (q α : ℝ) / S ^ 20 := by
      rw [le_div_iff₀ h_le_hyp_4048]; nlinarith
    have h1 : 1 ≤ (P : ℝ) ^ n * S ^ 20 := by nlinarith
    have : (q' α : ℝ) = (⌊(q α : ℝ) / S ^ 20⌋₊ : ℝ) := rfl
    linarith
  have h_le_hyp_7746 : ∀ α, (0 : ℝ) < q' α := fun α => by
    have h := h_mem_hyp_244 α P₀ hP₀
    have : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast P₀.prop.pos
    have : 0 < 4 * (P₀ : ℝ) ^ n * S ^ 20 := by positivity
    linarith
  have : ∀ α, NeZero (q' α) := fun α => ⟨fun h0 => by have := h_le_hyp_7746 α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have h_step_hyp_62604 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α := fun α => by
    have := Nat.floor_le (a := (q α : ℝ) / S ^ 20) (by positivity)
    exact (le_div_iff₀ h_le_hyp_4048).mp this
  have hq' : w.ArtinGaloisNs1154 ω S n q' := fun α => by
    refine ⟨?_, h_mem_hyp_244 α⟩
    have hle : (q' α : ℝ) ≤ q α := by
      have := h_step_hyp_62604 α
      have : (q' α : ℝ) ≤ (q' α : ℝ) * S ^ 20 := le_mul_of_one_le_right (h_le_hyp_7746 α).le (one_le_pow₀ hS1)
      linarith
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (h_le_hyp_7746 α) hle) hd).trans (hq α).1
  have mvpoly_poly_submodule_exists_lem_6 := CombinatoricsGraphNs232.ConvexMeasureNs74.split hreg ha hσ hq hq' h_step_hyp_62604 hθ (by linarith) (by linarith) h
  have hst := artin_galois_eq_of_prime_card_lem_6 (artin_galois_eq_of_prime_lem_20 ha θ) (artin_galois_eq_of_prime_lem_66 ha θ) (by linarith)
  have hd := CombinatoricsGraphNs232.ConvexMeasureNs74.drop hreg (a := fun P α i μ => min (a P α i μ) θ) (a' := fun P α i μ => a P α i μ - θ) hst
    (artin_galois_prop_lem_398 hq hq') (by linarith) (by linarith) mvpoly_poly_submodule_exists_lem_6
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_prop_lem_2 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.ArtinGaloisNs1154 ω S n q) (hq' : w.ArtinGaloisNs1154 ω S n q') (h_step_hyp_62604 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : w.ConvexMeasureNs74 ω S n a β q B e) :
    w.ConvexMeasureNs74 ω S n (fun P α i μ => a P α i μ - θ) β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, h_le_hyp_10858, hS', h_ne_zero_hyp_1506⟩ := artin_galois_le_lem_3596 hreg
  have mvpoly_poly_submodule_exists_lem_6 := CombinatoricsGraphNs232.ConvexMeasureNs74.split hreg ha hσ hq hq' h_step_hyp_62604 hθ (by linarith) (by linarith) h
  have h_step_hyp_14074 := artin_galois_eq_of_prime_lem_134 (artin_galois_eq_of_prime_card_lem_6 (artin_galois_eq_of_prime_lem_20 ha θ) (artin_galois_eq_of_prime_lem_66 ha θ) (by linarith)) mvpoly_poly_submodule_exists_lem_6
  have hst := artin_galois_eq_of_prime_card_lem_6 (artin_galois_eq_of_prime_lem_66 ha θ) (artin_galois_eq_of_prime_lem_20 ha θ) (by linarith)
  have hd := CombinatoricsGraphNs232.ConvexMeasureNs74.drop hreg (a := fun P α i μ => a P α i μ - θ) (a' := fun P α i μ => min (a P α i μ) θ) hst
    (artin_galois_prop_lem_398 hq' hq) (by linarith) (by linarith) h_step_hyp_14074
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.submoduleSubmoduleDef {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.ArtinGaloisNs1154 ω S n q) (hq' : w.ArtinGaloisNs1154 ω S n q') (h_step_hyp_62604 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.ConvexMeasureNs74 ω S n a β q B e) : w.ConvexMeasureNs74 ω S n a β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hc := CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_prop_lem_2 hreg ha hσ hq hq' h_step_hyp_62604 (θ := 0) (by rw [NNReal.coe_zero]; linarith [hreg.1.1]) hB he h
  simpa only [tsub_zero] using hc

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_eq_lem_224 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hb : ConvexMeasureShapesNs ω S n b) (hab : ConvexMeasureShapesNs ω S n (a + b)) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.ArtinGaloisNs1154 ω S n q) (h_le_hyp_11334 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (h_nat_deg_eq_hyp_30 : B + B' + S ^ 30 ≤ G) (he : e ≤ 1) (matrix_linear_eq_zero_lem_1192 : e' ≤ 1)
    (hee : e + e' + 1 / S ≤ 1) (h : w.ConvexMeasureNs74 ω S n a β q B e) (h' : w.ConvexMeasureNs74 ω S n b β q B' e') :
    w.ConvexMeasureNs74 ω S n (fun P α i μ => min (a P α i μ + b P α i μ) 1) β q (B + B' + 3 * S ^ 30) (e + e' + 3 / S) := by
  obtain ⟨hS1, h_le_hyp_10858, hS', h_ne_zero_hyp_1506⟩ := artin_galois_le_lem_3596 hreg
  have hs := artin_galois_prop_of_prime_lem_4 hreg ha hb hab hq hB hB' he matrix_linear_eq_zero_lem_1192 h h'
  have hm := CombinatoricsGraphNs232.ConvexMeasureNs74.exp_le_of_measurable_lem hreg hab hσ hq h_le_hyp_11334 (θ := 1) (by rw [NNReal.coe_one]; exact hS1) h_nat_deg_eq_hyp_30 hee hs
  have e1 : B + B' + 3 * S ^ 30 = B + B' + S ^ 30 + 2 * S ^ 30 := by ring
  have e2 : e + e' + 3 / S = e + e' + 1 / S + 2 / S := by ring
  rw [e1, e2]; exact hm

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.add {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hb : ConvexMeasureShapesNs ω S n b) (hab : ConvexMeasureShapesNs ω S n (a + b)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.ArtinGaloisNs1154 ω S n q) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (matrix_linear_eq_zero_lem_1192 : e' ≤ 1)
    (h : w.ConvexMeasureNs74 ω S n a β q B e) (h' : w.ConvexMeasureNs74 ω S n b β q B' e') :
    w.ConvexMeasureNs74 ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  exact artin_galois_prop_of_prime_lem_4 hreg ha hb hab hq hB hB' he matrix_linear_eq_zero_lem_1192 h h'

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.smul {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : ConvexMeasureShapesNs ω S n (c • a)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.ArtinGaloisNs1154 ω S n q) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.ConvexMeasureNs74 ω S n a β q B e) :
    w.ConvexMeasureNs74 ω S n (c • a) β q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact CombinatoricsGraphNs232.ConvexMeasureNs1088.smul hreg (artin_galois_prop_lem_3100 w hS hreg.2.1 ha hq hX) hc (artin_galois_prop_lem_3100 w hS hreg.2.1 hca hq hX) hB he hce
    (h X hX)

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_prop_lem_8 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, ConvexMeasureShapesNs ω S n (a i)) (hsum : ConvexMeasureShapesNs ω S n (∑ i ∈ s, a i)) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.ArtinGaloisNs1154 ω S n q) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.ConvexMeasureNs74 ω S n (a i) β q (B i) (e i)) :
    w.ConvexMeasureNs74 ω S n (∑ i ∈ s, a i) β q (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact CombinatoricsGraphNs232.ConvexMeasureNs1088.core_arithmetic_prop_lem_8 hreg s hs (fun i hi => artin_galois_prop_lem_3100 w hS hreg.2.1 (ha i hi) hq hX)
    (artin_galois_prop_lem_3100 w hS hreg.2.1 hsum hq hX) hB hBs he (fun i hi => h i hi X hX)

end AnalyticZeroFree.Field.Quantitative
