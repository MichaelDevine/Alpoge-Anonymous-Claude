module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart5

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

theorem convex_measure_eq_of_sum_lem_26 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Fintype.sum_eq_single ⟨n - 1, by omega⟩ fun j hj => by
    have : (j : ℕ) + 1 ≠ n := fun e => hj (Fin.ext (by simp; omega))
    simp [top, this]]
  simp [top, Nat.sub_add_cancel hn]

theorem sum_lt_lem_50 {n : ℕ} (κ : ℝ) (t : ℝ≥0) : mass_2 n κ (top n t) = t * (n * κ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mass_2]
  · simp only [mass_2, mul_assoc]
    rw [convex_measure_eq_of_sum_lem_26 hn t fun j => ((j : ℝ) + 1) * κ]
    push_cast [Nat.cast_sub hn]
    ring

theorem convex_measure_eq_zero_lem_812 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : core_arithmetic_eq_of_matrix_lem_476 a l = 0 :=
  Finset.sum_eq_zero fun j _ => by have := j.isLt; simp only [ite_eq_right_iff]; omega

theorem abs_lt_lem_486 {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : core_arithmetic_eq_of_matrix_lem_476 a l = a l + core_arithmetic_eq_of_matrix_lem_476 a (l + 1) := by
  simp only [core_arithmetic_eq_of_matrix_lem_476, ← Fintype.sum_ite_eq' l a, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem convex_measure_eq_lem_2026 {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (a + a') l = core_arithmetic_eq_of_matrix_lem_476 a l + core_arithmetic_eq_of_matrix_lem_476 a' l := by
  simp only [core_arithmetic_eq_of_matrix_lem_476, Pi.add_apply, ← Finset.sum_add_distrib, ite_add_zero]

private theorem abs_le_lem_1428 {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 a (l + 1) ≤ core_arithmetic_eq_of_matrix_lem_476 a l :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> first | omega | simp

theorem abs_le_lem_1712 (n : ℕ) (t : ℝ≥0) (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (top n t) l ≤ t := by
  refine (Finset.sum_le_sum fun j _ => (ite_le_sup _ _ _).trans_eq (max_eq_left bot_le)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact_mod_cast (by simpa using convex_measure_eq_of_sum_lem_26 hn t 1 : ∑ j : Fin n, (top n t j : ℝ) = t).le

theorem convex_measure_lt_lem_164 (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j; simp only [wt, top, Pi.add_apply]; split_ifs <;> simp

theorem convex_measure_le_lem_936 (n i : ℕ) : IsConvexMeasureLePred8 (wt n (i + 1)) (wt n i) := by
  intro l
  simp only [convex_measure_lt_lem_164, convex_measure_eq_lem_2026]
  refine ⟨le_self_add, add_le_add le_rfl (abs_le_lem_1712 n 1 l), ?_⟩
  by_cases hl : l + 1 < n
  · have e := abs_lt_lem_486 (wt n i) ⟨l, by omega⟩
    have h1 : wt n i ⟨l, by omega⟩ = 1 := by simp only [wt, ite_eq_right_iff]; omega
    simp only [h1] at e
    rw [e, add_comm 1]
    exact add_le_add le_rfl (abs_le_lem_1712 n 1 _)
  · rw [convex_measure_eq_zero_lem_812 (top n 1) (by omega : n ≤ l + 1), add_zero]
    exact abs_le_lem_1428 _ _

theorem sum_eq_lem_586 {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * matrixMatrixDef_4 σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, matrixMatrixDef_4, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [mul_right_comm]

theorem sum_mem_lem_2078 (m : ℕ) :
    ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have row (m : ℕ) : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j _ => Finset.sum_range_succ _ m,
      Finset.sum_add_distrib, ih, row m, Finset.sum_range_succ, min_self]
    simp only [min_comm m, row m]
    push_cast
    ring

theorem convex_measure_le_of_sum_lem_24 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤
      n ^ 3 / 3 := by
  have hc (j : Fin n) : ((wt n i j : ℝ) - top n i j) = if (j : ℕ) + 1 = n then 0 else 1 := by
    unfold wt top; split_ifs <;> simp
  simp only [hc]
  rcases n with _ | m
  · simp
  have coeff_ne_zero_of_val_lem (j : Fin m) : ¬ ((j : ℕ) + 1 = m + 1) := by have := j.isLt; omega
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, coeff_ne_zero_of_val_lem, ite_false, ite_true,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have key := sum_mem_lem_2078 m
  simp only [Finset.sum_range] at key
  rw [key]
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  push_cast
  nlinarith [mul_nonneg hm hm]

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)
def ConvexMeasureNs1988 {σ : Type} [Fintype σ] (R : ConvexMeasureNs2052) (Z : σ → convexMeasureDef_416) : Prop :=
  (∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) ∧ R.ConvexMeasureNs588 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → convexMeasureDef_416}

theorem ConvexMeasureNs1988.convex_measure_eq_lem_6540 {z} (h : R.ConvexMeasureNs52 Z z) : ConvexMeasureNs1988 R Z :=
  ⟨fun α => ⟨z α, h.core_arithmetic_prop_lem_3572 α⟩, h.convex_measure_eq_lem_3992⟩

theorem ConvexMeasureNs1988.core_arithmetic_eq_lem_236 (h : ConvexMeasureNs1988 R Z) (α i) : Loc (Z α i) :=
  (h.1 α).choose_spec.1 () i

theorem ConvexMeasureNs1988.comp (h : ConvexMeasureNs1988 R Z) (e : τ ↪ σ) : ConvexMeasureNs1988 R (Z ∘ e) :=
  ⟨fun β => h.1 (e β), h.2.comp h.core_arithmetic_eq_lem_236 e⟩

theorem ConvexMeasureNs1988.wittSubspaceDef_454 [DecidableEq σ] (h : ConvexMeasureNs1988 R Z) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) {β χ : convexMeasureDef_58} (hβ : R.ConvexMeasureNs88 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.ConvexMeasureNs40 (β • Z α + χ • Z γ) z) :
    ConvexMeasureNs1988 R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.wittSubspaceDef_454 h.core_arithmetic_eq_lem_236 coeff_ne_zero_of_val_lem hβ h0⟩
  by_cases hδ : δ = α
  · subst hδ
    simpa using hs
  · rw [Function.update_of_ne hδ]
    exact h.1 δ

theorem convex_measure_eq_zero_lem_972 (g : ProjectiveVarieties) : g • (0 : W.X) = 0 := by
  simpa [ConvexMeasureNs1358.zero_smul'] using W.prop_fld_2298 g 0 0

theorem convex_measure_eq_zero_lem_1068 (g : ProjectiveVarieties) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ConvexMeasureNs1358.integral_eq_lem_174, ConvexMeasureNs1358.integral_eq_lem_174, W.convex_measure_eq_lem_3466, W.convex_measure_eq_lem_3466,
    W.convex_measure_eq_lem_3466]

theorem convex_measure_eq_lem_4970 (h : ConvexMeasureNs1988 R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  exact hc ▸ c.combinatorics_graph_eq_lem_6112 a b

theorem convex_measure_eq_lem_2714 (h : ConvexMeasureNs1988 R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  exact hc ▸ c.convex_measure_eq_of_zmod_lem_578 t a

theorem convex_measure_eq_zero_lem_518 (h : ConvexMeasureNs1988 R Z) : W.K Z 0 = 0 := by
  simpa [ConvexMeasureNs1358.zero_smul'] using W.convex_measure_eq_lem_2714 h 0 0

theorem convex_measure_prop_of_sum_lem_8 (h : ConvexMeasureNs1988 R Z) (a b) : tensorLiouvilleDef_126 (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  rw [← hc, c.sum_eq_lem_1476, sum_eq_lem_586]

theorem convex_measure_prop_of_sum_lem_40 (h : ConvexMeasureNs1988 R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n,
    ∑ j' : Fin R.n,
      ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  rw [← hc, c.sum_eq_lem_908, sum_eq_lem_586]

theorem cont_eq_lem_22 (h : ConvexMeasureNs1988 R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  exact hc ▸ c.cont_sum_eq_lem_4

theorem convex_measure_exists_lem_250 (h : ConvexMeasureNs1988 R Z) (e : τ ≃ σ) (a) :
    W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.convex_measure_eq_lem_2208 Z e.toEmbedding a h.1 h.2 fun p hp => absurd ⟨e.symm p.1, by simp⟩ hp).symm

theorem convex_measure_eq_lem_6172 {Z' : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (h' : ConvexMeasureNs1988 R Z') (a)
    (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) : W.K Z a = W.K Z' a := by
  classical
  let ι : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have core_arithmetic_eq_lem_15176 (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : a p = 0 :=
    by_contra fun coeff_ne_zero_of_val_lem => hp ⟨⟨p.1, p.2, coeff_ne_zero_of_val_lem⟩, rfl⟩
  rw [W.convex_measure_eq_lem_2208 Z ι a h.1 h.2 core_arithmetic_eq_lem_15176, W.convex_measure_eq_lem_2208 Z' ι a h'.1 h'.2 core_arithmetic_eq_lem_15176,
    show Z ∘ ι = Z' ∘ ι from funext fun α => e α.1 α.2]

theorem convex_measure_eq_lem_376 [DecidableEq σ] (h : ConvexMeasureNs1988 R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  let ι : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have core_arithmetic_eq_lem_15176 (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : (if p.1 = α then y p.2 else 0) = 0 :=
    ite_eq_right_iff.2 fun hα => absurd ⟨(), hα.symm⟩ hp
  rw [W.convex_measure_eq_lem_2208 Z ι _ h.1 h.2 core_arithmetic_eq_lem_15176]
  exact congrArg (W.K _) (funext fun p => ite_eq_left_iff.2 fun hα => absurd rfl hα)

theorem convex_measure_eq_lem_3824 {X Y : convexMeasureDef_416} (h : ConvexMeasureNs1988 R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) :=
  by
  have hs : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) +
      fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨i, j⟩; fin_cases i <;> simp
  conv_lhs => rw [hs]
  rw [W.convex_measure_eq_lem_4970 h, W.convex_measure_eq_lem_376 h 0 fun j => a (0, j), W.convex_measure_eq_lem_376 h 1 fun j => a (1, j)]
  rfl

theorem convex_measure_eq_lem_1530 {X z} (h : R.ConvexMeasureNs40 X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ConvexMeasureNs1562.ζ, ConvexMeasureNs1562.ζ, ← W.convex_measure_eq_lem_2714 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 (z := fun _ => z) h)]
  congr 1; funext p; simp [top]

theorem convex_measure_eq_lem_5674 (h : ConvexMeasureNs1988 R Z) (a) (α : σ) :
    tensorLiouvilleDef_126 (W.K Z a) (W.ζ 1 (Z α)) = mass_2 R.n W.κ fun j => a (α, j) := by
  classical
  rw [ConvexMeasureNs1562.ζ, ← W.convex_measure_eq_lem_376 h α (top R.n 1), W.convex_measure_prop_of_sum_lem_8 h, Fintype.sum_eq_single α fun β hβ => by
    simp [hβ]]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : 0 < R.n := j.pos
  rw [Fintype.sum_eq_single ⟨R.n - 1, by omega⟩ fun j' hj' => by
    have : (j' : ℕ) + 1 ≠ R.n := fun e => hj' (Fin.ext (by simp; omega))
    simp [top, this]]
  have hm : min (j : ℕ) (R.n - 1) = j := min_eq_left (by omega)
  simp [top, Nat.sub_add_cancel hn, hm, mul_assoc]

theorem convex_measure_eq_lem_6328 {X z} (h : R.ConvexMeasureNs40 X z) (t : ℝ≥0) : norm_integral_eq_of_measurable_lem (W.ζ t X) = t * √W.matrix_linear_ne_zero_lem_38 := by
  have h2 : norm_integral_eq_of_measurable_lem (W.ζ 1 X) ^ 2 = W.matrix_linear_ne_zero_lem_38 := by
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem]
    have := W.convex_measure_eq_lem_5674 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 (z := fun _ => z) h) (fun p => top R.n 1 p.2) ()
    simp only [sum_lt_lem_50, NNReal.coe_one, one_mul] at this
    exact this
  rw [W.convex_measure_eq_lem_1530 h, ConvexMeasureNs1358.convex_measure_eq_lem_6884, ← h2, Real.sqrt_sq dist_nonneg]

theorem convex_measure_le_lem_1824 (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) Empty.elim (fun e => e.elim) x y (fun e => e.elim)
    (by intro e; exact e.elim)
  simp at this
  linarith

theorem witt_subspace_eq_lem_1384 : W.D 0 = 0 := by
  simpa [ConvexMeasureNs1358.zero_smul'] using W.convex_measure_eq_lem_1554 0 0

theorem sum_le_lem_208 {z : σ → ℕ → ℝ} (h : ∀ α, R.ConvexMeasureNs40 (Z α) (z α)) (hi : R.ConvexMeasureNs588 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, mass_2 R.n W.κ (fun j => a (α, j)) * R.matrix_linear_le_lem_4 (z α) := by
  classical
  have hf : ConvexMeasureNs1988 R Z := ⟨fun α => ⟨z α, h α⟩, hi⟩
  let b : σ → σ × Fin R.n → ℝ≥0 := fun α p => if p.1 = α then a (α, p.2) else 0
  have hs (s : Finset σ) : W.D (W.K Z (∑ α ∈ s, b α)) ≤ ∑ α ∈ s, W.D (W.K Z (b α)) := by
    refine Finset.induction_on s (by simp [W.convex_measure_eq_zero_lem_518 hf, W.witt_subspace_eq_lem_1384]) ?_
    intro β s hβ ih
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, W.convex_measure_eq_lem_4970 hf]
    exact (W.convex_measure_le_lem_1824 _ _).trans (add_le_add le_rfl ih)
  have ha : a = ∑ α, b α := by
    funext p; simp [b, Finset.sum_apply]
  calc W.D (W.K Z a) = W.D (W.K Z (∑ α, b α)) := by rw [← ha]
    _ ≤ _ := hs _
    _ ≤ _ := Finset.sum_le_sum fun α _ =>
      (congrArg W.D (W.convex_measure_eq_lem_376 hf α fun j => a (α, j))).trans_le
        (W.convex_measure_le_lem_1230 (Z α) (z α) (fun j => a (α, j)) (h α))

theorem core_arithmetic_eq_lem_90 {Z' : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.ConvexMeasureNs752 Z Z') :
    ∃ g : ProjectiveVarieties, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.ConvexMeasureNs40 (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a =
        W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := ConvexMeasureNs2052.convex_measure_prop_lem_606 l l' hl
  refine ⟨g, fun f hy a => ?_⟩
  rw [W.convex_measure_eq_lem_6206 _ g a hy]
  refine W.convex_measure_eq_lem_920 _ _ a (fun γ => ?_) (fun γ i => (MatrixLinearNs370.Loc.coreArithmeticDef_34 (l' · i)).comp (f γ i))
    fun γ => ConvexMeasureNs2052.ConvexMeasureNs834.comp hg (f γ)
  obtain ⟨y, hy⟩ := hy γ
  exact ⟨y, ConvexMeasureNs2052.ConvexMeasureNs52.smul hy g⟩

end ConvexMeasureNs1562

end PlacedTensorLiouville.Heights
