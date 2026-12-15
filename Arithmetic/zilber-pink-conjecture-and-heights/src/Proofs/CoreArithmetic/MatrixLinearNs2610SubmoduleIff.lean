import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmetic186
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixEq306

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352.MatrixLinearNs2610
open Matrix PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.MatrixLinearNs1452 PureShimura.L
open PureShimura.Lie (MatrixLinearNs34)

theorem IsSubmoduleIffPred (combinatoricsGraphDef_234 : CoreArithmeticNs3962) {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} (σ : Std H) : ∃ f : CoreArithmeticNs1920 n ℂ → Fin n → Fin n,
    ∀ g g', MatrixLinearNs34 H.L g → MatrixLinearNs34 H.L g' → f g = f g' → g * g'⁻¹ ∈ G H ⊤ ⊤ := by
  obtain ⟨_, -, nb, -⟩ := combinatoricsGraphDef_234 n l H σ
  obtain ⟨c1, -, h1⟩ := σ.submoduleZmodDef_2
  obtain ⟨c2, h2⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_614 (H := H)
  have u : ∀ c : ℕ, IsUnit (c.factorial : ℂ) := fun c => (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨γ, δ⟩ := h1 c1 le_rfl ℂ (u _)
  have a : ∀ g : CoreArithmeticNs1920 n ℂ, ∃ f : Fin n → Fin n, MatrixLinearNs34 H.L g → ∃ (w : MatrixLinearNs2.coreArithmeticDef_664 l) (s s' : CoreArithmeticNs1920 n ℂ), (∀ b, H.wt (f b) = w (H.wt b)) ∧
      CoreArithmeticOneNs H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := fun g => by
    refine (em (MatrixLinearNs34 H.L g)).elim (fun h => ?_) fun h => ⟨id, fun a => (h a).elim⟩
    obtain ⟨g', e⟩ := h.1.exists_right_inv
    obtain ⟨w, abelianHeightsDef_260, s, s', s1, s2⟩ := γ.convexMeasureDef_570 δ (h2 c2 le_rfl ℂ (u _)) h.2 e
    choose f hf using abelianHeightsDef_260.1
    exact ⟨f, fun _ => ⟨w, s, s', hf, s1, s2⟩⟩
  choose f hf using a
  refine ⟨f, fun g g' h h' e => ?_⟩
  obtain ⟨w, s, s', p, q, r⟩ := hf g h
  obtain ⟨v, t, t', p', q', r'⟩ := hf g' h'
  obtain rfl : w = v := σ.matrix_linear_eq_lem_13740 fun b => (p b).symm.trans (e ▸ p' b)
  obtain ⟨rfl, rfl⟩ := CoreArithmeticOneNs.matrix_linear_eq_of_mvpoly_poly_lem_8 δ (fun b => ⟨_, p b⟩) q q'
  obtain ⟨k, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := γ.matrix_linear_exists_lem_162 r'
  have := (nb s ⟨IsUnit.of_mul_eq_one _ q.inv, q.hm⟩).2 _ (mul_mem r mvpoly_poly_eq_lem_1986)
  rwa [inv_eq_right_inv q.inv, ← mul_assoc, ← mul_assoc, q.inv, one_mul, mul_assoc,
    ← inv_eq_right_inv (show g' * (k * s') = 1 by rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, polynomial_rings_eq_lem_4406])] at this
theorem core_arithmetic_eq_lem_16112 (combinatoricsGraphDef_234 : CoreArithmeticNs3962) : IsCoreArithmeticExistsPred524 := fun n l H σ R b s => by
  obtain ⟨f, hf⟩ := IsSubmoduleIffPred combinatoricsGraphDef_234 σ
  obtain ⟨_, -, nb, -⟩ := combinatoricsGraphDef_234 n l H σ
  refine ⟨(n ^ n).factorial, ArtinGaloisNs2270.up (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 b (ArtinGaloisNs2270.tensorPower (j := 0) b s.1 s.1)), Nat.factorial_pos _, fun g h => ⟨?_, (nb g h).2⟩,
    fun g => (finFunctionFinEquiv (f g)).castLE (Nat.self_le_factorial _), fun g g' h h' e =>
      hf g g' h h' (finFunctionFinEquiv.injective (Fin.castLE_injective _ e))⟩
  have tensorPower : ∀ i, MatrixLinearNs34 H.L (g ^ i) := fun i => ⟨h.1.pow i, i.rec ((pow_zero g).symm ▸ core_arithmetic_eq_lem_19852) fun i a => (pow_succ g i).symm ▸ MatrixLinearNs2814.mul a h.2⟩
  have k : ∀ i j, i < j → j ≤ n ^ n → f (g ^ j) = f (g ^ i) → g ^ (n ^ n).factorial ∈ G H ⊤ ⊤ := fun i j lt le e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
    have := hf _ _ (tensorPower _) (tensorPower _) e
    rw [pow_add, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (tensorPower i).1)] at this
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (m := d) (n := n ^ n) (by omega) (by omega)
    rw [hc, pow_mul]
    exact pow_mem this c
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n ^ n + 1) => f (g ^ i.1)) (by simp)
  exact ne.lt_or_gt.elim (fun a => k i j a j.is_le e.symm) fun a => k j i a i.is_le e

end PureShimuraBounds.CoreArithmeticNs3352.MatrixLinearNs2610
