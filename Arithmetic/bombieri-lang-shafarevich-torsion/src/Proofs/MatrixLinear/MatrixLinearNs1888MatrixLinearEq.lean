import Proofs.ConvexMeasure.ACoreArithmeticNs146
set_option autoImplicit false

namespace PolynomialRingsNs2250.MatrixLinearNs1888
open Submodule PolynomialRingsNs2250.A

theorem matrix_linear_eq_lem_9180 : IdealFinrankPrimeStruct := by
  intro ι p hp B L M
  have f1 : (1 : MatrixLinearNs1520 p).FG := one_eq_span (R := ℂ) (A := CoreArithmeticNs226 ι ⧸ p) ▸ fg_span_singleton _
  have n1 : (1 : MatrixLinearNs1520 p) ≠ ⊥ := one_ne_zero
  have le : B ≤ L → A.Sub B L := fun h => ⟨1, 1, one_ne_zero, n1, f1, by rwa [← one_eq_span, one_mul, mul_one, mul_one]⟩
  have it : ∀ {G N : MatrixLinearNs1520 p}, G * B * N ≤ L * N → ∀ j, G ^ j * B ^ j * N ≤ L ^ j * N := fun {G N} h j => by
    induction j with
    | zero => simp
    | succ j ih => calc
      _ = G * B * (G ^ j * B ^ j * N) := by ring
      _ ≤ L ^ j * (G * B * N) := (mul_le_mul_right ih _).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_right h _).trans_eq (by ring)
  refine ⟨le, fun ⟨g, N, matrixLinearDef_936, MatrixLinearNs996, f, h⟩ ⟨g', N', h_step_hyp_38706, h_ne_zero_hyp_38, f', h'⟩ => ⟨g * g', N * N', mul_ne_zero matrixLinearDef_936 h_step_hyp_38706, mul_ne_zero MatrixLinearNs996 h_ne_zero_hyp_38, f.mul f', ?_⟩,
    fun ⟨g, N, matrixLinearDef_936, MatrixLinearNs996, f, h⟩ => ⟨g, N, matrixLinearDef_936, MatrixLinearNs996, f, (le_of_eq_of_le (by ring) (mul_le_mul_left h M)).trans_eq (by ring)⟩,
    fun ⟨g, N, matrixLinearDef_936, MatrixLinearNs996, f, h⟩ n => ⟨g ^ n, N, pow_ne_zero n matrixLinearDef_936, MatrixLinearNs996, f, by rw [← Set.singleton_pow, ← span_pow]; exact it h n⟩, fun h _ => ?_,
    fun n f h => ?_, fun ⟨g, N, matrixLinearDef_936, MatrixLinearNs996, f, h⟩ => ⟨N, MatrixLinearNs996, f, fun j E artinGaloisDef_1418 fL => ?_⟩, fun κ κ' _ _ s s' => ⟨fg_span (Set.finite_range _),
      span_eq_bot.trans (Set.forall_mem_range.trans (forall_congr' fun _ => Ideal.Quotient.eq_zero_iff_mem)),
      (congrArg _ (Set.ext fun x => ?_)).trans (span_mul_span ℂ _ _).symm, fun I _ μ t => (congrArg _ (Set.ext fun x => ?_)).trans (prod_span _ _).symm⟩⟩
  · rw [← Set.singleton_mul_singleton, ← span_mul_span]
    calc
      _ = span ℂ {g} * B * N * (span ℂ {g'} * N') := by ring
      _ ≤ span ℂ {g'} * L * N' * N := (mul_le_mul_left h _).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_left h' _).trans_eq (by ring)
  · obtain ⟨g, m, matrixLinearDef_936⟩ := exists_mem_ne_zero_of_ne_bot h
    exact ⟨g, 1, matrixLinearDef_936, n1, f1, mul_le_mul_left ((mul_comm _ _).trans_le (mul_le_mul_right ((span_singleton_le_iff_mem _ _).2 m) _)) _⟩
  · by_cases z : B = ⊥
    · exact le (z.trans_le bot_le)
    · exact ⟨1, B ^ n, one_ne_zero, pow_ne_zero n z, f.pow n, by rwa [← one_eq_span, one_mul, ← pow_succ']⟩
  · obtain ⟨x, m, x0⟩ := exists_mem_ne_zero_of_ne_bot MatrixLinearNs996
    have := Module.Finite.iff_fg.2 (((fL.pow j).mul artinGaloisDef_1418).mul f)
    have w : span ℂ {g} ^ j * N * (B ^ j * E) ≤ L ^ j * E * N := (le_of_eq_of_le (by ring) (mul_le_mul_left (it h j) E)).trans_eq (by ring)
    exact LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulLeft ℂ (g ^ j * x)).restrict fun y my =>
      w (mul_mem_mul (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self g) j) m) my))
      fun y y' e => Subtype.ext (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j matrixLinearDef_936) x0) (congrArg Subtype.val e))
  · exact ⟨fun ⟨k, e⟩ => ⟨_, ⟨k.1, rfl⟩, _, ⟨k.2, rfl⟩, e⟩, fun ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ => ⟨(a, b), e⟩⟩
  · refine ⟨fun ⟨k, e⟩ => (Set.mem_fintype_prod _ _).2 ⟨_, fun i => ⟨k i, rfl⟩, (map_prod _ _ _).symm.trans e⟩, fun h => ?_⟩
    obtain ⟨g, a, rfl⟩ := (Set.mem_fintype_prod _ _).1 h
    choose k hk using a
    exact ⟨k, (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => hk i)⟩
end PolynomialRingsNs2250.MatrixLinearNs1888
