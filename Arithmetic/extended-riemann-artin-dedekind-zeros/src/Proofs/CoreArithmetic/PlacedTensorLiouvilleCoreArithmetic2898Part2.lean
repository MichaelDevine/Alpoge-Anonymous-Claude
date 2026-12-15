module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleLogCardSumPart2
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCoreArithmetic1930

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

namespace CoreArithmeticNs1708

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem core_arithmetic_prop_lem_2898 (B : Fin j → (TensorLiouvilleTellNs (2 * m * h) → Fin k → Q) → ℚ)
    (z : CoreArithmeticNs2422 m → Fin j → (TensorLiouvilleTellNs (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    sum_eq_lem_390 (X := fun _ _ => _) (fun i => combinatoricsGraphDef_182 q (B i)) z =
      sum_eq_lem_390 (X := fun _ _ => Fin k → Q) B (fun e i => (z (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) i).1 e) *
        tensorPower j (prod_eq_lem_8 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 := by
  simp only [sum_eq_lem_390, combinatoricsGraphDef_182, tensorKronecker, push, tensorPower, prod_mul_distrib]

theorem core_arithmetic_eq_lem_9102 {A : Type} [DecidableEq A] (z : CoreArithmeticNs2422 m → Fin j → Bool → A) :
    tensorPower j (prod_eq_lem_8 m A) z =
      if ∀ e, (fun i => z (tensorLiouvilleDef_98 m e false) i e) = fun i => z (tensorLiouvilleDef_98 m e true) i e then 1
      else 0 := by
  simp only [tensorPower, prod_eq_lem_8, log_card_sum_eq_lem_8, funext_iff, forall_comm (α := Bool)]
  convert Fintype.prod_boole
  infer_instance

theorem abs_sum_exists_lem_2 {L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ} {e b : ℝ} (hL : MatrixLinearNs30 L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ)
      (Z : (CoreArithmeticNs2422 m → Fin j → (TensorLiouvilleTellNs (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ),
      ∀ z,
      |θ * tensorPower j (combinatoricsGraphDef_182 q (polynomial_rings_exists_of_prime_lem (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ abs_le_lem_984 (2 * m * h) k j A A',
        (sum_eq_lem_390 (X := fun _ _ => _) (fun i => combinatoricsGraphDef_182 q (core_arithmetic_prop_of_matrix_lem L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, IsConvexMeasureExistsPred82⟩ := CoreArithmeticNs552.sum_exists_lem_8 _ hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if tensorPower j (prod_eq_lem_8 m _) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) i).1 e else 0, fun z => ?_⟩
  have := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have := hL.one_le
  simp only [core_arithmetic_eq_lem_15606 j (combinatoricsGraphDef_182 _ _), core_arithmetic_prop_lem_2898, core_arithmetic_eq_lem_9102]
  split_ifs <;> simp_all [← sum_mul, core_arithmetic_eq_lem_15606]
  positivity

theorem sum_eq_lem_314 {g A A' M : ℕ} {τ : Fin j → CoreArithmeticNs2632 g k} (hτ : τ ∈ abs_le_lem_984 g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → CoreArithmeticNs2162 g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, absDef_24 (ω i) = M := by
  simp only [abs_le_lem_984, mem_filter, mem_univ, true_and, Fin.sum_univ_three] at hτ
  obtain ⟨hk, h2, h1⟩ := hτ
  have e : ∑ i, ∑ s, ((τ i s 0 : ℕ) + τ i s 1 + τ i s 2) = j * k * g ^ 2 := by
    simp [hk]; ring
  simp only [sum_add_distrib] at e
  obtain ⟨μ, hμ, hM'⟩ := sum_le_lem_948 (fun p : Fin j × ConvexMeasureIncNs g => (τ p.1 p.2 0 : ℕ)) (M := M)
    (by simp only [Fintype.sum_prod_type]; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), by have := hμ (i, s); have := (τ i s 0).2; omega⟩),
    fun s => hμ (i, s)⟩, fun _ => rfl, ?_⟩
  simpa [absDef_24, Fintype.sum_prod_type] using hM'

theorem log_exp_le_lem_80 (g k j A A' : ℕ) :
    (#(abs_le_lem_984 g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  calc (#(abs_le_lem_984 g k j A A') : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 * g ^ 2 * j) := by
        exact_mod_cast (card_le_univ _).trans (by simp [← pow_mul])
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; push_cast; ring_nf

theorem core_arithmetic_eq_of_inj_lem_88 {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f)
    (x : TensorLiouvilleTellNs g → A) : polynomial_rings_exists_of_prime_lem g B (fun e => f (x e)) = polynomial_rings_exists_of_prime_lem g A x := by
  simp only [polynomial_rings_exists_of_prime_lem, hf.eq_iff]

theorem core_arithmetic_eq_lem_15562 [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (TensorLiouvilleTellNs (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (TensorLiouvilleTellNs (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, tensorPower n (combinatorics_graph_lt_lem_2 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        tensorPower j (combinatoricsGraphDef_182 q (polynomial_rings_exists_of_prime_lem (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r₀, hr⟩ := core_arithmetic_eq_lem_11200 (Q := Fin ϱ → Q) (a := 2 * m) (k := k) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty (Fin n × Fin (ϱ * q) ↪ Fin j × Fin (h * (k * ϱ) * q)) :=
    Function.Embedding.nonempty_of_card_le (by simp; nlinarith [Nat.zero_le (ϱ * q)])
  refine ⟨fun y i => (fun e => f (r₀ e (fun a => (y a).1 (matrix_linear_exists_lem_612 e)) i),
    fun b t =>
      Function.extend φ (fun p => (y p.1).2 b p.2) (fun _ => Classical.arbitrary Q) (i, t)),
    fun x => ?_⟩
  simp only [core_arithmetic_eq_lem_15606 j (combinatoricsGraphDef_182 _ _), core_arithmetic_prop_lem_2898]
  rw [show tensorPower n _ x =
      tensorPower n (polynomial_rings_exists_of_prime_lem (2 * m) _) (fun e a => (x (coreArithmeticDef_1678 e) a).1 e) * tensorPower n (prod_eq_lem_8 m _) fun v a => (x v a).2
    by simp only [tensorPower, combinatorics_graph_lt_lem_2, tensorKronecker, push, prod_mul_distrib]]
  congr 1
  · simp only [tensorPower, sum_eq_lem_390, core_arithmetic_eq_of_inj_lem_88 f.injective] at hr ⊢
    exact hr _
  · rw [core_arithmetic_eq_lem_9102, core_arithmetic_eq_lem_9102]
    refine if_congr ⟨fun H e => funext fun i => funext fun t => ?_,
      fun H e => funext fun a => funext fun s => ?_⟩ rfl rfl
    · by_cases hp : ∃ p, φ p = (i, t)
      · obtain ⟨p, hp⟩ := hp
        simp only [← hp, φ.injective.extend_apply]
        exact congrFun (congrFun (H e) p.1) p.2
      · simp [Function.extend_apply' _ _ _ hp]
    · have := congrFun (congrFun (H e) (φ (a, s)).1) (φ (a, s)).2
      simpa [φ.injective.extend_apply] using this

end CoreArithmeticNs1708

end PlacedTensorLiouville
