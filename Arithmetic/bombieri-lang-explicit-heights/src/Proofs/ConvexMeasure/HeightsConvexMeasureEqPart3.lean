module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

theorem convex_measure_eq_of_sum_lem_26 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
theorem sum_lt_lem_50 {n : ℕ} (κ : ℝ) (t : ℝ≥0) : mass_2 n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [mass_2]
  | succ m => simpa [mass_2, mul_assoc] using convex_measure_eq_of_sum_lem_26 m.succ_pos t fun j => (j + 1) * κ
theorem convex_measure_eq_zero_lem_812 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : core_arithmetic_eq_of_matrix_lem_476 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
theorem abs_lt_lem_486 {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : core_arithmetic_eq_of_matrix_lem_476 a l = a l + core_arithmetic_eq_of_matrix_lem_476 a (l + 1) := by
  rw [core_arithmetic_eq_of_matrix_lem_476, core_arithmetic_eq_of_matrix_lem_476, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem convex_measure_eq_lem_2026 {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (a + a') l = core_arithmetic_eq_of_matrix_lem_476 a l + core_arithmetic_eq_of_matrix_lem_476 a' l := by
  rw [core_arithmetic_eq_of_matrix_lem_476, core_arithmetic_eq_of_matrix_lem_476, core_arithmetic_eq_of_matrix_lem_476, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem abs_le_lem_1712 (n : ℕ) (t : ℝ≥0) (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [core_arithmetic_eq_of_matrix_lem_476]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using convex_measure_eq_of_sum_lem_26 hn t fun _ => 1
theorem convex_measure_lt_lem_164 (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
theorem convex_measure_le_lem_936 (n i : ℕ) : IsConvexMeasureLePred8 (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, core_arithmetic_eq_of_matrix_lem_476 (wt n (i + 1)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (wt n i) l + 1 := fun l => by
    rw [convex_measure_lt_lem_164, convex_measure_eq_lem_2026]
    exact add_le_add le_rfl (abs_le_lem_1712 n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [convex_measure_lt_lem_164, convex_measure_eq_lem_2026]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := abs_lt_lem_486 (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [convex_measure_eq_zero_lem_812 _ h]
      exact zero_le
theorem sum_eq_lem_586 {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * matrixMatrixDef_4 σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, matrixMatrixDef_4, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
theorem sum_mem_lem_2078 (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
theorem convex_measure_le_of_sum_lem_24 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := sum_mem_lem_2078 m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)
def ConvexMeasureNs1988 {σ : Type} [Fintype σ] (R : ConvexMeasureNs2052) (Z : σ → convexMeasureDef_416) : Prop := (∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) ∧ R.ConvexMeasureNs588 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → convexMeasureDef_416}
theorem ConvexMeasureNs1988.convex_measure_eq_lem_6540 {z} (h : R.ConvexMeasureNs52 Z z) : ConvexMeasureNs1988 R Z := ⟨fun α => ⟨_, h.core_arithmetic_prop_lem_3572 α⟩, h.convex_measure_eq_lem_3992⟩
theorem ConvexMeasureNs1988.core_arithmetic_eq_lem_236 (h : ConvexMeasureNs1988 R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
theorem ConvexMeasureNs1988.comp (h : ConvexMeasureNs1988 R Z) (e : τ ↪ σ) : ConvexMeasureNs1988 R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.core_arithmetic_eq_lem_236 e⟩
theorem ConvexMeasureNs1988.wittSubspaceDef_454 [DecidableEq σ] (h : ConvexMeasureNs1988 R Z) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) {β χ : convexMeasureDef_58} (hβ : R.ConvexMeasureNs88 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.ConvexMeasureNs40 (β • Z α + χ • Z γ) z) :
    ConvexMeasureNs1988 R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.wittSubspaceDef_454 h.core_arithmetic_eq_lem_236 coeff_ne_zero_of_val_lem hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
theorem convex_measure_eq_zero_lem_972 (g : ProjectiveVarieties) : g • (0 : W.X) = 0 := by
  rw [← ConvexMeasureNs1358.zero_smul' (0 : W.X), W.prop_fld_2298, ConvexMeasureNs1358.zero_smul', ConvexMeasureNs1358.zero_smul']
theorem convex_measure_eq_zero_lem_1068 (g : ProjectiveVarieties) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ConvexMeasureNs1358.integral_eq_lem_174, ConvexMeasureNs1358.integral_eq_lem_174, W.convex_measure_eq_lem_3466, W.convex_measure_eq_lem_3466, W.convex_measure_eq_lem_3466]
theorem convex_measure_eq_zero_lem_518 (h : ConvexMeasureNs1988 R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  rw [← hc, c.sum_eq_zero_lem_160]
theorem convex_measure_eq_lem_4970 (h : ConvexMeasureNs1988 R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  rw [← hc, c.combinatorics_graph_eq_lem_6112]
theorem convex_measure_eq_lem_2714 (h : ConvexMeasureNs1988 R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  rw [← hc, c.convex_measure_eq_of_zmod_lem_578]
theorem convex_measure_prop_of_sum_lem_8 (h : ConvexMeasureNs1988 R Z) (a b) : tensorLiouvilleDef_126 (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  rw [← hc, c.sum_eq_lem_1476, sum_eq_lem_586]
theorem convex_measure_prop_of_sum_lem_40 (h : ConvexMeasureNs1988 R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  rw [← hc, c.sum_eq_lem_908, sum_eq_lem_586]
theorem cont_eq_lem_22 (h : ConvexMeasureNs1988 R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.convex_measure_eq_lem_1290 Z h.1 h.2
  exact hc ▸ c.cont_sum_eq_lem_4
theorem convex_measure_exists_lem_250 (h : ConvexMeasureNs1988 R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.convex_measure_eq_lem_2208 Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
theorem convex_measure_eq_lem_6172 {Z' : σ → convexMeasureDef_416} (h : ConvexMeasureNs1988 R Z) (h' : ConvexMeasureNs1988 R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra coeff_ne_zero_of_val_lem
    exact hp ⟨⟨p.1, p.2, coeff_ne_zero_of_val_lem⟩, rfl⟩
  rw [W.convex_measure_eq_lem_2208 Z i a h.1 h.2 off, W.convex_measure_eq_lem_2208 Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
theorem convex_measure_eq_lem_376 [DecidableEq σ] (h : ConvexMeasureNs1988 R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.convex_measure_eq_lem_2208 Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
theorem convex_measure_eq_lem_3824 {X Y : convexMeasureDef_416} (h : ConvexMeasureNs1988 R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.convex_measure_eq_lem_4970 h, W.convex_measure_eq_lem_376 h 0 fun j => a (0, j), W.convex_measure_eq_lem_376 h 1 fun j => a (1, j)]
  rfl
theorem convex_measure_eq_lem_1530 {X z} (h : R.ConvexMeasureNs40 X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.convex_measure_eq_lem_2714 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
theorem convex_measure_eq_lem_5674 (h : ConvexMeasureNs1988 R Z) (a) (α : σ) : tensorLiouvilleDef_126 (W.K Z a) (W.ζ 1 (Z α)) = mass_2 R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.convex_measure_eq_lem_376 h α (top R.n 1), W.convex_measure_prop_of_sum_lem_8 h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := convex_measure_eq_of_sum_lem_26 j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
theorem convex_measure_eq_lem_6328 {X z} (h : R.ConvexMeasureNs40 X z) (t : ℝ≥0) : norm_integral_eq_of_measurable_lem (W.ζ t X) = t * √W.matrix_linear_ne_zero_lem_38 := by
  have one : norm_integral_eq_of_measurable_lem (W.ζ 1 X) ^ 2 = W.matrix_linear_ne_zero_lem_38 := by
    rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem]
    exact (W.convex_measure_eq_lem_5674 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 h) _ ()).trans ((sum_lt_lem_50 _ _).trans (one_mul _))
  rw [W.convex_measure_eq_lem_1530 h, ConvexMeasureNs1358.convex_measure_eq_lem_6884, ← one, Real.sqrt_sq dist_nonneg]
theorem convex_measure_le_lem_1824 (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
theorem witt_subspace_eq_lem_1384 : W.D 0 = 0 := by
  rw [← ConvexMeasureNs1358.zero_smul' (0 : W.X), W.convex_measure_eq_lem_1554, NNReal.coe_zero, zero_mul]
theorem sum_le_lem_208 {z : σ → ℕ → ℝ} (h : ∀ α, R.ConvexMeasureNs40 (Z α) (z α)) (hi : R.ConvexMeasureNs588 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, mass_2 R.n W.κ (fun j => a (α, j)) * R.matrix_linear_le_lem_4 (z α) := by
  classical
  have IsConvexMeasureExistsPred82 : ConvexMeasureNs1988 R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, mass_2 R.n W.κ (fun j => a (α, j)) * R.matrix_linear_le_lem_4 (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.convex_measure_eq_zero_lem_518 IsConvexMeasureExistsPred82)).trans W.witt_subspace_eq_lem_1384).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.convex_measure_eq_lem_4970 IsConvexMeasureExistsPred82, W.convex_measure_eq_lem_376 IsConvexMeasureExistsPred82 α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.convex_measure_le_lem_1824 _ _).trans (add_le_add (W.convex_measure_le_lem_1230 _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
theorem core_arithmetic_eq_lem_90 {Z' : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.ConvexMeasureNs752 Z Z') :
    ∃ g : ProjectiveVarieties, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.ConvexMeasureNs40 (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := ConvexMeasureNs2052.convex_measure_prop_lem_606 l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.convex_measure_eq_lem_6206 _ g a hf]
  exact W.convex_measure_eq_lem_920 _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun α => l' α i).comp (f γ i)) fun γ => ConvexMeasureNs2052.ConvexMeasureNs834.comp hg (f γ)
end ConvexMeasureNs1562

end PlacedTensorLiouville.Heights
