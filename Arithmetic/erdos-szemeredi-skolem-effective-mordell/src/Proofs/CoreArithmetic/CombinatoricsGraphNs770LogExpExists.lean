module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs770CombinatoricsGraphPred6

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770

section matrix_linear_mem_lem_2650
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}

theorem log_exp_exists_lem_4 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ IsLogAbsExistsPred10 T v := Real.log_natCast_nonneg _

theorem core_arithmetic_le_of_exp_lem_14 (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) : IsLogAbsExistsPred10 T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [IsLogAbsExistsPred10, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx

theorem log_card_le_of_inj_lem {v : Bool ⊕ E} {α : Type} [Fintype α] (f : α → X v) (hf : Function.Injective f)
    (h : ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a) : Real.log (Fintype.card α) ≤ IsLogAbsExistsPred10 T v :=
  log_abs_exists_lem_2 (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)

end matrix_linear_mem_lem_2650

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ} {j n : ℕ}
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

theorem log_exp_card_eq_lem_8 (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem core_arithmetic_nonempty_lem_16 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (CMFieldProperties I j) :=
  let ⟨r, i, ω, _⟩ := core_arithmetic_exists_lem_798 h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem log_card_le_lem_252 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl false) ≤ n * MatrixLinearNs596 I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := core_arithmetic_nonempty_lem_16 hn h
  refine core_arithmetic_le_of_exp_lem_14 h (univ : Finset ((Fin n → CMFieldProperties I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).convexMeasureDef_462 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := core_arithmetic_exists_lem_582 hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, log_exp_card_eq_lem_8, log_exp_card_eq_lem_8, Real.exp_add, MatrixLinearNs596]

private theorem core_arithmetic_le_of_exp_lem_18 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) (W : Finset (Fin n → ρ))
    (hW : ∀ r, card_le_of_mvpoly_poly_lem_20 (fun a => a) r = coreArithmeticDef_404 τ → r ∈ W) {c : ℝ} (hc : #W ≤ Real.exp c) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) ≤ n * MatrixLinearNs596 I j + c := by
  obtain ⟨-, -, _⟩ := core_arithmetic_nonempty_lem_16 hn h
  refine core_arithmetic_le_of_exp_lem_14 h ((univ : Finset (Fin n → CMFieldProperties I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).convexMeasureDef_462 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := core_arithmetic_exists_lem_582 hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, log_exp_card_eq_lem_8, Real.exp_add, MatrixLinearNs596]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem sum_le_lem_214 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) ≤ n * MatrixLinearNs596 I j + n * ∑ r, Real.negMulLog (coreArithmeticDef_404 τ r / n) := by
  classical
  exact core_arithmetic_le_of_exp_lem_18 hn h {r | card_le_of_mvpoly_poly_lem_20 (fun a => a) r = coreArithmeticDef_404 τ} (by simp)
    (exp_sum_le_lem_20 hn _ _ fun _ hr => (mem_filter.1 hr).2)

theorem log_card_le_lem_300 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) ≤ n * MatrixLinearNs596 I j + n * Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := core_arithmetic_nonempty_lem_16 hn h
  exact core_arithmetic_le_of_exp_lem_18 hn h univ (by simp) (log_exp_card_eq_lem_8 ρ n).le

theorem core_arithmetic_le_lem_1432 (h : coreArithmeticDef_476 s I E j n τ ≠ 0) : n * MatrixLinearNs596 I j ≤ IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := core_arithmetic_exists_lem_798 h
  have := log_card_le_of_inj_lem (T := coreArithmeticDef_476 s I E j n τ) (fun ω : Fin n → CMFieldProperties I j => wittSubspaceDef_20 s E r i ω (.inl true))
    (fun _ _ e => (combinatorics_graph_eq_lem_3680 e).2) fun ω => ⟨_, ho.core_arithmetic_ne_zero_lem_814 ω, rfl⟩
  simpa [MatrixLinearNs596] using this

theorem log_card_sum_le_lem_12 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) (e : E) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, coreArithmeticDef_958 τ c * logDef_70 (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := core_arithmetic_nonempty_lem_16 hn h
  let convexMeasureDef_462 : κ → Finset (ConvexMeasureNs544 I j) := fun c => univ.image (CMFieldProperties.convexMeasureDef_462 (s.x c e))
  let W : Finset (Fin n → κ) := {i | card_le_of_mvpoly_poly_lem_20 (fun a => a) i = coreArithmeticDef_958 τ}
  refine core_arithmetic_le_of_exp_lem_14 h (W.sigma fun i => Fintype.piFinset fun k => convexMeasureDef_462 (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := core_arithmetic_exists_lem_582 hx
    refine ⟨⟨i, fun k => (ω k).convexMeasureDef_462 (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.suppSumDef, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have val_fld_5684 (c : κ) : (#(convexMeasureDef_462 c) : ℝ) = Real.exp (logDef_70 (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have h_abs_hyp_36 : ∀ i ∈ W, (#(Fintype.piFinset fun k => convexMeasureDef_462 (i k)) : ℝ) =
        Real.exp (∑ c, coreArithmeticDef_958 τ c * logDef_70 (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => val_fld_5684 (i k), ← Real.exp_sum,
        sum_eq_lem_1362 (fun a => a) i fun c => logDef_70 (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl h_abs_hyp_36, sum_const, nsmul_eq_mul, Real.exp_add, ← log_exp_card_eq_lem_8]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

theorem tendsto_eq_lem_562 (j : ℕ) : absDef_16 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem core_arithmetic_le_lem_3522 (j : ℕ) : absDef_16 j ^ 2 ≤ 2 := by
  rw [tendsto_eq_lem_562]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)

theorem core_arithmetic_le_lem_3084 (j : ℕ) : absDef_16 j ≤ 2 := by nlinarith [core_arithmetic_le_lem_3522 j, sqrt_lt_lem_10 j]

theorem log_card_le_lem_138 (I : Finset matrixDef_658) (j : ℕ) : MatrixLinearNs596 I j * absDef_16 j ^ 2 ≤ 2 * Real.log (Fintype.card (MatrixLinearStruct4 I)) := by
  have h : MatrixLinearNs596 I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixLinearStruct4 I)) := by
    have := log_abs_exists_lem_2 (Fintype.card_le_of_injective (fun ω : CMFieldProperties I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [tendsto_eq_lem_562]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
