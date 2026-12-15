module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs770CombinatoricsGraphPred6Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770

section matrix_linear_mem_lem_2650
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}

theorem log_exp_exists_lem_4 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ IsLogAbsExistsPred10 T v :=
  Real.log_natCast_nonneg _

theorem core_arithmetic_le_of_exp_lem_14 (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) :
    IsLogAbsExistsPred10 T v ≤ c := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine (Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x v, ?_⟩))).2
    ((Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)).trans hc)
  · exact mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  · obtain ⟨-, y, hy, rfl⟩ := mem_filter.1 (mem_coe.1 ha)
    exact h y hy

end matrix_linear_mem_lem_2650

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ} {j n : ℕ}
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

theorem log_exp_card_eq_lem_8 (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp [Fintype.card_fun]

theorem core_arithmetic_nonempty_lem_16 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (CMFieldProperties I j) := by
  obtain ⟨r, i, ω, -⟩ := core_arithmetic_exists_lem_798 h
  exact ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem log_card_le_lem_252 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl false) ≤ n * MatrixLinearNs596 I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, hκ, hW⟩ := core_arithmetic_nonempty_lem_16 hn h
  refine core_arithmetic_le_of_exp_lem_14 h (univ : Finset ((Fin n → CMFieldProperties I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).convexMeasureDef_462 ⊥)) (fun x hx => ?_) (le_of_eq ?_)
  · obtain ⟨r, i, ω, -, rfl⟩ := core_arithmetic_exists_lem_582 hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [MatrixLinearNs596, card_univ, Fintype.card_prod, Nat.cast_mul, log_exp_card_eq_lem_8, log_exp_card_eq_lem_8,
      Real.exp_add]

private theorem core_arithmetic_le_of_exp_lem_18 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0)
    (W : Finset (Fin n → ρ)) (hW : ∀ r, card_le_of_mvpoly_poly_lem_20 (fun a => a) r = coreArithmeticDef_404 τ → r ∈ W) {c : ℝ}
    (hc : #W ≤ Real.exp c) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) ≤ n * MatrixLinearNs596 I j + c := by
  obtain ⟨-, -, hω⟩ := core_arithmetic_nonempty_lem_16 hn h
  refine core_arithmetic_le_of_exp_lem_14 h ((univ : Finset (Fin n → CMFieldProperties I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).convexMeasureDef_462 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := core_arithmetic_exists_lem_582 hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r hr.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, log_exp_card_eq_lem_8, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem sum_le_lem_214 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) ≤
      n * MatrixLinearNs596 I j + n * ∑ r, Real.negMulLog (coreArithmeticDef_404 τ r / n) :=
  core_arithmetic_le_of_exp_lem_18 hn h {u | card_le_of_mvpoly_poly_lem_20 (fun a => a) u = coreArithmeticDef_404 τ}
    (fun r hr => mem_filter.2 ⟨mem_univ r, hr⟩)
    (exp_sum_le_lem_20 hn _ _ fun u hu => (mem_filter.1 hu).2)

theorem log_card_le_lem_300 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) ≤ n * MatrixLinearNs596 I j + n * Real.log (Fintype.card ρ) := by
  obtain ⟨hρ, -, -⟩ := core_arithmetic_nonempty_lem_16 hn h
  exact core_arithmetic_le_of_exp_lem_18 hn h univ (fun r _ => mem_univ r)
    (le_of_eq (by rw [card_univ, log_exp_card_eq_lem_8]))

theorem core_arithmetic_le_lem_1432 (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    n * MatrixLinearNs596 I j ≤ IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inl true) := by
  classical
  obtain ⟨r, i, -, hr⟩ := core_arithmetic_exists_lem_798 h
  rw [IsLogAbsExistsPred10, filter_congr_decidable]
  refine Eq.trans_le ?_ (log_abs_exists_lem_2 (card_le_card_of_injOn (s := univ)
    (fun ω => wittSubspaceDef_20 s E r i ω (.inl true))
    (fun ω _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, _, hr.core_arithmetic_ne_zero_lem_814 ω, rfl⟩))
    fun ω _ ω' _ e => (combinatorics_graph_eq_lem_3680 e).2))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, MatrixLinearNs596]

theorem log_card_sum_le_lem_12 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) (e : E) :
    IsLogAbsExistsPred10 (coreArithmeticDef_476 s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, coreArithmeticDef_958 τ c * logDef_70 (s.x c e) I j := by
  obtain ⟨-, hκ, hω⟩ := core_arithmetic_nonempty_lem_16 hn h
  simp only [mul_comm (coreArithmeticDef_958 τ _ : ℝ)]
  refine core_arithmetic_le_of_exp_lem_14 h (({i | card_le_of_mvpoly_poly_lem_20 (fun a => a) i = coreArithmeticDef_958 τ} : Finset (Fin n → κ)).sigma
    fun i => Fintype.piFinset fun k => univ.image (CMFieldProperties.convexMeasureDef_462 (s.x (i k) e)))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := core_arithmetic_exists_lem_582 hx
    exact ⟨⟨i, _⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hr.suppSumDef⟩,
      Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ (ω k))⟩, rfl⟩
  rw [card_sigma, Nat.cast_sum, Real.exp_add]
  refine (sum_le_card_nsmul _ _ (Real.exp (∑ c, logDef_70 (s.x c e) I j * coreArithmeticDef_958 τ c))
    fun i hi => le_of_eq ?_).trans ?_
  · rw [Fintype.card_piFinset, Nat.cast_prod, ← (mem_filter.1 hi).2, ← sum_eq_lem_1362,
      Real.exp_sum]
    exact prod_congr rfl fun k _ =>
      (Real.exp_log (Nat.cast_pos.2 (univ_nonempty.image _).card_pos)).symm
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.2 (card_le_univ _)).trans (log_exp_card_eq_lem_8 κ n).le) (Real.exp_pos _).le

theorem tendsto_eq_lem_562 (j : ℕ) : absDef_16 j ^ 2 = 2 / 2 ^ j :=
  Real.sq_sqrt (by positivity)

theorem core_arithmetic_le_lem_3522 (j : ℕ) : absDef_16 j ^ 2 ≤ 2 :=
  (tendsto_eq_lem_562 j).trans_le (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem core_arithmetic_le_lem_3084 (j : ℕ) : absDef_16 j ≤ 2 := by
  nlinarith [core_arithmetic_le_lem_3522 j, sqrt_lt_lem_10 j]

theorem log_card_le_lem_138 (I : Finset matrixDef_658) (j : ℕ) :
    MatrixLinearNs596 I j * absDef_16 j ^ 2 ≤ 2 * Real.log (Fintype.card (MatrixLinearStruct4 I)) := by
  have := log_abs_exists_lem_2 (Fintype.card_le_of_injective
    (Subtype.val : CMFieldProperties I j → Fin (2 ^ j) → MatrixLinearStruct4 I) Subtype.val_injective)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  rw [tendsto_eq_lem_562, mul_div_left_comm, MatrixLinearNs596]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact this.trans_eq (mul_comm _ _)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
