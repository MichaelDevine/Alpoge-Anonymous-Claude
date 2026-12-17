import Proofs.Matrix.MatrixComplexFilterLe4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs2662
open Matrix Filter Topology Metric AuxNs383.aux_sym_4958
open aux_sym_10665 (aux_sym_364 auxDef_10560)
open aux_sym_10665.P (aux_sym_9938 aux_sym_324 aux_sym_10662 aux_sym_1428 aux_sym_8275 aux_sym_95)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
theorem card_lem_155 {G ι : Type} [Fintype ι] (z : G → ι → ℤ) (hz : Function.Injective z) (ρ : G → ℝ) (C : ℝ) (c : ℕ)
    (h1 : ∀ γ, 1 ≤ ρ γ) (h : ∀ γ i, |(z γ i : ℝ)| ≤ C * ρ γ ^ c) : Summable fun γ => (ρ γ)⁻¹ ^ (c * (Fintype.card ι + 2)) := by
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Option ι)))
  let w : G → L := fun γ => ⟨fun i => ((i.elim 1 (z γ) : ℤ) : ℝ),
    ((Pi.basisFun ℝ (Option ι)).mem_span_iff_repr_mem ℤ _).2 fun i => ⟨_, rfl⟩⟩
  have hw : Function.Injective w := fun γ δ e => hz (funext fun i =>
    Int.cast_injective (α := ℝ) (congrFun (congrArg Subtype.val e) (some i)))
  have hr : Module.finrank ℤ L < Fintype.card ι + 2 :=
    lt_of_le_of_lt (finrank_range_le_card (R := ℤ) (Pi.basisFun ℝ (Option ι))) (by rw [Fintype.card_option]; omega)
  have hs := ((ZLattice.summable_norm_pow_inv (L := L) _ hr).comp_injective hw).mul_left ((1 + |C|) ^ (Fintype.card ι + 2))
  refine hs.of_nonneg_of_le (fun γ => by have := h1 γ; positivity) fun γ => ?_
  have a1 := h1 γ
  have a2 := one_le_pow₀ (n := c) a1
  have a3 : 1 ≤ ‖w γ‖ := le_trans (by simp [w]) (norm_le_pi_norm (w γ).1 none)
  have aux_sym_6438 : ‖w γ‖ ≤ (1 + |C|) * ρ γ ^ c := (pi_norm_le_iff_of_nonneg (x := (w γ).1) (by positivity)).2 (by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans a2)
    rintro (_ | i)
    · exact le_trans (by simp [w]) (one_le_mul_of_one_le_of_one_le (by simp) a2)
    · exact (h γ i).trans (by linarith))
  rw [pow_mul, Function.comp, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rwa [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
theorem aux_sym_8150 (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 3) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (m : ℕ) => ∀ d ≤ n, Summable fun A : aux_sym_5046 d ℤ => (1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)|)⁻¹ ^ m := by
  have o : ∀ d (A : aux_sym_5046 d ℤ), 1 ≤ 1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)| := fun d A => le_add_of_nonneg_right (by positivity)
  have h := fun d => card_lem_155 (fun (A : aux_sym_5046 d ℤ) (p : Fin d × Fin d) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
    congrFun e (i, j)) _ 1 1 (o d) fun A p => by
      linarith [Finset.single_le_sum (f := fun p : Fin d × Fin d => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
  exact ⟨n * n + 2, fun d l => (h d).of_nonneg_of_le (fun _ => by positivity) fun A => pow_le_pow_of_le_one
    (by positivity) (inv_le_one_of_one_le₀ (o d A)) (by rw [one_mul, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add_right (Nat.mul_le_mul l l) 2)⟩
theorem aux_lem_8002 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) : AuxNs3090 := fun n => by
  obtain ⟨m, aux_sym_8150⟩ := aux_sym_8150 n
  refine ⟨4 * m + 2, by omega, fun D l M a k h C _ _ hh b aux_sym_5653 => ?_⟩
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := aux_sym_10665.P.norm_le_lem_318 (D := D) L.aux_lem_25823
  obtain ⟨u, hu, h1⟩ : ∃ u : D.aux_sym_5807 M → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖aux_sym_47 γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, ((aux_sym_8150 _ l).comp_injective (i := fun γ : D.aux_sym_5807 M => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (aux_sym_95 _) (aux_sym_95 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (aux_lem_7335 γ.2) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(aux_sym_10665.aux_decl_156 D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : aux_sym_25 D.X (fun γ : D.aux_sym_5807 M => aux_sym_47 γ.1) (fun γ => D.aux_sym_9256 (aux_sym_364 D γ.1)) (fun y => √(aux_sym_10665.aux_decl_156 D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => aux_sym_9938 (aux_lem_7335 γ.2) u, fun y _ => aux_sym_324 y, fun γ δ y u => ⟨aux_sym_10662 _ _ y,
      (congrArg (D.aux_sym_9256 · y) (aux_sym_1428 γ.1 δ.1)).trans ((aux_sym_8275 cn (aux_lem_7335 δ.2) u).2.1 _)⟩, fun γ y u => by
        rw [← (aux_sym_8275 cn (aux_lem_7335 γ.2) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, aux_sym_95 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, aux_sym_5432, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(aux_sym_10665.aux_decl_156 D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) (show 2 * (a + 2 * m) ≤ k by nlinarith))
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(aux_sym_10665.aux_decl_156 D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : D.aux_sym_5807 M, D.aux_sym_8435 (aux_sym_10665.aux_sym_120 D γ.1 k h) := fun γ => aux_sym_10665.P.aux_lem_2751 (aux_sym_10665.P.aux_mem_lem_2071 c (aux_lem_7335 γ.2) ⟨hh, C, a, b⟩).1
    (aux_sym_10665.P.mem_of_complex_lem_2 cn _).1 (fun y hy => (aux_sym_8275 cn (aux_lem_7335 γ.2) hy).1) k
  have aux_sym_2926 : ∀ γ : D.aux_sym_5807 M, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖aux_sym_10665.aux_sym_120 D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ aux_sym_10665.P.aux_sym_4150)), fun y hy => by
      obtain ⟨aux_sym_6713, g1, -, g2, -⟩ := g y hy
      have aux_sym_5336 := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (aux_sym_95 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (aux_sym_95 y)) m)))) aux_sym_5432))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one aux_sym_6713.le g1 two_ne_zero)) aux_sym_6713.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left aux_sym_5336 (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  obtain ⟨B, hB⟩ := aux_decl_379 K hu h1 aux_sym_5432 hE
  exact ⟨⟨(aux_sym_10665.P.sum_mem_of_complex_norm_lem_2 c ho (hu.mul_left _) aux_sym_2926).1, fun γ i y hy => K.aux_decl_3 k ⟨γ, i⟩ hy⟩, ⟨B ^ 2, fun y hy => by
    rw [← Real.sq_sqrt (g y hy).1.le, pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hB y hy) 2⟩, fun y hy v e => aux_decl_804 c ho (hu.mul_left _) aux_sym_2926 hy e⟩
end aux_sym_6671.aux_sym_10278.AuxNs2662
