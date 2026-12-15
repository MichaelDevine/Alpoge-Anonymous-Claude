import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.CombinatoricsGraph.ArtinGaloisNs2026DetCardEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs2026
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set

theorem mvpoly_poly_sum_exists_lem_2 (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) : UniformBounds.IsCardLePred120 := by
  intro Ω R _ _ _ _ fg κ _ _ y D polynomial_rings_iff_lem_218 M x θ e N finrankDef_12
  have key : ∀ O, MatrixLinearRingNs4 Ω O → ArtinGaloisNs1958 D O e θ (ht x O)⁻¹ ∧
      ∀ a w, w * (Fintype.card κ + 1) ≤ a → ∀ g ∈ IsMultiplicativeSpectrumPoint Ω (D ·) x θ a w, ArtinGaloisNs1958 D O (e * a + w) g 1 := fun O o => by
    have r := (val_exists_lem_172 Ω R fg κ y D polynomial_rings_iff_lem_218 O o).2.2
    have z : ∀ g γ, O.valuation g ≤ γ → ArtinGaloisNs1958 D O 0 g γ := fun g γ h => ⟨0, fun _ => O.zero_mem, by rwa [pow_zero, mul_one]⟩
    obtain ⟨A, hA⟩ : ∃ A : ℕ → O.ValueGroup → Submodule Ω R, ∀ m γ g, g ∈ A m γ ↔ ArtinGaloisNs1958 D O m g γ :=
      ⟨fun m γ => ⟨⟨⟨{g | ArtinGaloisNs1958 D O m g γ}, fun p q => (r _ _ _ p).1 _ q⟩, 0, fun _ => O.zero_mem, (map_zero _).trans_le zero_le⟩,
        fun c g p => by
          rw [Algebra.smul_def]
          exact (r _ _ _ p).2.2 _ _ (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o.2 c)))⟩, fun _ _ _ => Iff.rfl⟩
    have mul : ∀ {U U' m m' γ γ'}, U ≤ A m γ → U' ≤ A m' γ' → U * U' ≤ A (m + m') (γ * γ') := fun p q =>
      mul_le.2 fun _ s _ t => (hA _ _ _).2 ((r _ _ _ ((hA _ _ _).1 (p s))).2.1 _ _ _ ((hA _ _ _).1 (q t)))
    have pow : ∀ {U m γ}, U ≤ A m γ → ∀ n, U ^ n ≤ A (m * n) (γ ^ n) := fun {U m γ} p n => by
      induction n with
      | zero =>
        rw [_root_.pow_zero, _root_.pow_zero]
        exact one_le.2 ((hA _ _ _).2 (z _ _ (map_one _).le))
      | succ n ih =>
        rw [_root_.pow_succ, _root_.pow_succ]
        exact mul ih p
    have le : ∀ i, O.valuation (x i) ≤ ht x O := fun i =>
      (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)).trans (le_max_right _ _)
    obtain ⟨i₁, h₁⟩ := finrankDef_12.mem (mem_insert _ _)
    haveI : Nonempty (Fin M) := ⟨i₁⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (x i)
    have matrixLinearDef_166 : O.valuation (x i) = ht x O := (le i).antisymm
      (max_le (by rw [← map_one O.valuation, ← h₁]; exact hi i₁) (Finset.sup_le fun j _ => hi j))
    have core_arithmetic_ne_zero_lem_264 : ht x O ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    have x0 : x i ≠ 0 := fun h => core_arithmetic_ne_zero_lem_264 (by rw [← matrixLinearDef_166, h, map_zero])
    generalize ht x O = μ at le matrixLinearDef_166 core_arithmetic_ne_zero_lem_264 ⊢
    have s : coreArithmeticDef_62 Ω x ≤ A 0 μ := span_le.2 (range_subset_iff.2 fun j => (hA _ _ _).2 (z _ _ (le j)))
    have W : ArtinGaloisNs2734 Ω (D ·) x ≤ A 1 (μ ^ (Fintype.card κ + 1)) :=
      span_le.2 (range_subset_iff.2 fun J => (hA _ _ _).2 (det_card_val_le_lem D O (x ∘ J) fun b => le _))
    have t : ArtinGaloisNs1958 D O e θ μ⁻¹ := by
      have a := (r _ _ _ ((hA _ _ _).1 (mul (pow W e) (pow s N) (finrankDef_12.cert (mul_mem_mul (mem_span_singleton_self θ)
        (pow_mem_pow (coreArithmeticDef_62 Ω x) (subset_span (mem_range_self i)) _)))))).2.2 (x i ^ (N + e * (Fintype.card κ + 1) + 1))⁻¹ μ⁻¹ (le_of_eq (by
          rw [map_inv₀, map_pow, matrixLinearDef_166, ← pow_mul, ← pow_add, mul_comm _ e, add_comm _ N, _root_.pow_succ, mul_inv, mul_right_comm,
            inv_mul_cancel₀ (pow_ne_zero _ core_arithmetic_ne_zero_lem_264), one_mul]))
      rwa [mul_comm θ, inv_mul_cancel_left₀ (pow_ne_zero _ x0), one_mul, zero_mul, add_zero] at a
    refine ⟨t, fun a w l g hg => ?_⟩
    have T : span Ω {θ ^ a} ≤ A (e * a) (μ⁻¹ ^ a) := (span_singleton_le_iff_mem _ _).2
      (pow le_rfl a (pow_mem_pow _ ((hA _ _ _).2 t) a))
    have b := (hA _ _ _).1 (mul (mul T (pow W w)) (pow s (a - w * (Fintype.card κ + 1))) hg)
    rwa [one_mul, zero_mul, add_zero, mul_assoc, ← pow_mul, ← pow_add, mul_comm _ w, Nat.add_sub_cancel' l, ← mul_pow,
      inv_mul_cancel₀ core_arithmetic_ne_zero_lem_264, _root_.one_pow] at b
  refine ⟨(matrix_linear_mem_of_mvpoly_poly_lem_134 Ω R fg κ y D polynomial_rings_iff_lem_218 _ x).2 ⟨fun a => ?_⟩ e finrankDef_12.pos θ finrankDef_12.ne fun O o => (key O o).1, fun a w l g hg O o => (key O o).2 a w l g hg⟩
  exact isAlgebraic_algebraMap (⟨a, finrankDef_12.top.ge mem_top⟩ : adjoin Ω (range x))

end UniformBounds.ArtinGaloisNs2026
