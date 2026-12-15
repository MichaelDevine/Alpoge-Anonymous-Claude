module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleLogCardSum
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic1930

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
        tensorPower j (prod_eq_lem_8 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 :=
  prod_mul_distrib

theorem core_arithmetic_eq_lem_9102 {A : Type} [DecidableEq A] (z : CoreArithmeticNs2422 m → Fin j → Bool → A) :
    tensorPower j (prod_eq_lem_8 m A) z = if ∀ e, (fun i => z (tensorLiouvilleDef_98 m e false) i e) = fun i => z (tensorLiouvilleDef_98 m e true) i e then 1
      else 0 := by
  simp only [tensorPower, prod_eq_lem_8, log_card_sum_eq_lem_8, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left fun e => h e i
  · obtain ⟨i, hi⟩ := not_forall.1 (mt forall_comm.1 h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem abs_sum_exists_lem_2 {L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ} {e b : ℝ} (hL : MatrixLinearNs30 L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (CoreArithmeticNs2422 m → Fin j → (TensorLiouvilleTellNs (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ), ∀ z,
      |θ * tensorPower j (combinatoricsGraphDef_182 q (polynomial_rings_exists_of_prime_lem (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ abs_le_lem_984 (2 * m * h) k j A A',
        (sum_eq_lem_390 (X := fun _ _ => _) (fun i => combinatoricsGraphDef_182 q (core_arithmetic_prop_of_matrix_lem L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, IsConvexMeasureExistsPred82⟩ := sum_exists_lem_8 L hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if tensorPower j (prod_eq_lem_8 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) i).1 e else 0, fun z => ?_⟩
  have hz := IsConvexMeasureExistsPred82 fun e i => (z (coreArithmeticDef_1678 (matrix_linear_exists_lem_612 e)) i).1 e
  simp only [core_arithmetic_eq_lem_15606 j (combinatoricsGraphDef_182 q _), core_arithmetic_prop_lem_2898, ← core_arithmetic_eq_lem_15606]
  by_cases h1 : tensorPower j (prod_eq_lem_8 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1
  · simpa only [h1, mul_one, ite_true] using hz
  · have h0 : tensorPower j (prod_eq_lem_8 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 0 := by
      rw [core_arithmetic_eq_lem_9102] at h1 ⊢
      exact ite_eq_right fun h => h1 (ite_eq_left h)
    refine le_trans ?_ ((abs_nonneg _).trans hz)
    simp [h0]

theorem sum_eq_lem_314 {g A A' M : ℕ} {τ : Fin j → CoreArithmeticNs2632 g k} (hτ : τ ∈ abs_le_lem_984 g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → CoreArithmeticNs2162 g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, absDef_24 (ω i) = M := by
  obtain ⟨-, hsum, h2, h1⟩ := mem_filter.1 hτ
  have h_le_hyp_7034 : ∑ i, ∑ s, (τ i s 0 : ℕ) + ∑ i, ∑ s, (τ i s 1 : ℕ) + ∑ i, ∑ s, (τ i s 2 : ℕ) = j * k * g ^ 2 := by
    simp only [Fin.sum_univ_three] at hsum
    simp only [← sum_add_distrib, hsum, sum_const, card_univ, card_le_lem_156, smul_eq_mul, Fintype.card_fin]
    ring
  obtain ⟨μ, hμ, hM'⟩ := sum_le_lem_948 (M := M) (fun p : Fin j × ConvexMeasureIncNs g => (τ p.1 p.2 0 : ℕ))
    (by rw [Fintype.sum_prod_type]; dsimp only; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), (hμ (i, s)).trans_lt (τ i s 0).2⟩), fun s => hμ (i, s)⟩,
    fun _ => rfl, ?_⟩
  rw [← hM', Fintype.sum_prod_type]
  rfl

theorem log_exp_le_lem_80 (g k j A A' : ℕ) : (#(abs_le_lem_984 g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  have : #(abs_le_lem_984 g k j A A') ≤ (k + 1) ^ (3 * g ^ 2 * j) := (card_le_univ _).trans_eq (by simp [← pow_mul])
  refine le_trans (by exact_mod_cast this : _ ≤ ((k : ℝ) + 1) ^ (3 * g ^ 2 * j)) (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (k + 1) ^ (3 * g ^ 2 * j)), Real.log_pow]
  congr 1
  push_cast
  ring

theorem core_arithmetic_eq_of_inj_lem_88 {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (x : TensorLiouvilleTellNs g → A) : polynomial_rings_exists_of_prime_lem g B (fun e => f (x e)) = polynomial_rings_exists_of_prime_lem g A x := by
  simp only [polynomial_rings_exists_of_prime_lem, hf.eq_iff]

theorem core_arithmetic_eq_lem_15562 [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (TensorLiouvilleTellNs (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (TensorLiouvilleTellNs (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, tensorPower n (combinatorics_graph_lt_lem_2 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        tensorPower j (combinatoricsGraphDef_182 q (polynomial_rings_exists_of_prime_lem (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r, hr⟩ := core_arithmetic_eq_lem_11200 (Q := Fin ϱ → Q) (a := 2 * m) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty ((Fin n → Fin (ϱ * q) → Q) ↪ (Fin j → Fin (h * (k * ϱ) * q) → Q)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ((Nat.mul_le_mul_left _ hn).trans_eq ?_)
    ring
  refine ⟨fun w i => (fun e => f (r e (fun t => (w t).1 (matrix_linear_exists_lem_612 e)) i), fun b => φ (fun t => (w t).2 b) i),
    fun x => ?_⟩
  have hsrc : tensorPower n (combinatorics_graph_lt_lem_2 m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
      tensorPower n (polynomial_rings_exists_of_prime_lem (2 * m) (Fin ϱ → Q)) (fun e t => (x (coreArithmeticDef_1678 e) t).1 e) *
        tensorPower n (prod_eq_lem_8 m (Fin (ϱ * q) → Q)) fun v t => (x v t).2 := prod_mul_distrib
  rw [hsrc, core_arithmetic_eq_lem_15606 j, core_arithmetic_prop_lem_2898, hr, core_arithmetic_eq_lem_9102, core_arithmetic_eq_lem_9102]
  congr 1
  · exact prod_congr rfl fun i _ => (core_arithmetic_eq_of_inj_lem_88 f.injective _).symm
  · exact if_congr (forall_congr' fun e => φ.injective.eq_iff.symm) rfl rfl

end CoreArithmeticNs1708

end PlacedTensorLiouville
