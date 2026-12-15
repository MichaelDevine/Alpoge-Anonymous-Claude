import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.AbelianHeights.AbelianHeightsNs516TensorLiouville2

set_option autoImplicit false
namespace ProjectiveVarieties.E
open MvPolynomial NumberField IsDedekindDomain SmoothHypersurfaces

theorem abelian_heights_eq_lem_2248 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsPrimeSpectrumIdealNormIdealExistsPred36 := by
  classical
  intro core_arithmetic_eq_lem_15082 polynomial_rings_exists_lem_684
  have coreArithmeticDef_352 := core_arithmetic_eq_lem_15082.toCoreArithmeticStruct302
  have absDef_184 := core_arithmetic_eq_lem_15082.val_fld_6310
  have sh := core_arithmetic_eq_lem_15082.val_fld_6696
  have ge := core_arithmetic_eq_lem_15082.val_fld_1050
  have matrixLinearDef_580 := core_arithmetic_eq_lem_15082.val_fld_288
  have polynomial_rings_eq_lem_2330 := core_arithmetic_eq_lem_15082.val_fld_2512
  have sz := core_arithmetic_eq_lem_15082.core_arithmetic_eq_lem_24628
  obtain ⟨c, cc, convexMeasureDef_662⟩ := polynomial_rings_exists_lem_684.val_fld_5580
  refine ⟨fun σ₀ => c σ₀ + c σ₀ + 1, Computable.succ.comp ((polynomial_rings_exists_lem_684.val_fld_2690 c c).2 cc cc).1,
    fun σ₀ s N n d a b K _ _ F₀ h_step_hyp_41162 a0 hF₀ S hM matrixLinearDef_1292 => ?_⟩
  have g1 := convexMeasureDef_662 σ₀ N (by omega) K
  have g2 := convexMeasureDef_662 σ₀ 1 (by omega) K
  obtain ⟨c₃, h3⟩ := core_arithmetic_eq_lem_15082.core_arithmetic_prop_of_prime_lem_8 s N n d a b (Module.finrank ℚ K)
  obtain ⟨c₄, h4⟩ := sz.2 s N d
  obtain ⟨-, D1, -⟩ := AbelianHeightsNs516.norm_integral_eq_of_measurable_lem S
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := absDef_184.2 K
  have comb : ∀ (F : PolynomialRingsNs1434 s N K) (u α : Kˣ) (g γ : GL (Fin N) K), C (α : K) * matrixSumMatrixDef_20 γ.val F =
      C ((α * u⁻¹ : Kˣ) : K) * matrixSumMatrixDef_20 (g⁻¹ * γ).val (C (u : K) * matrixSumMatrixDef_20 g.val F) := fun F u α g γ => by
    rw [(coreArithmeticDef_352.matrixSumMatrixDef_20 s N K _).2.2.1, (coreArithmeticDef_352.matrixSumMatrixDef_20 s N K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul,
      ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨u₀, D, CoreArithmeticNs646, hD⟩ : ∃ (u : Kˣ) (D : ℕ), 0 < D ∧ ∀ O : ValuationSubring K, O.valuation (D : K) = 1 →
      IsIdealExistsPred78 n d a b O (C (u : K) * F₀) := by
    obtain ⟨H, hH⟩ := (insert 0 (F₀.support.image F₀.coeff)).finite_toSet.image
      (fun x => Real.exp (Height.logHeight₁ x)) |>.bddAbove
    obtain ⟨t, t0, -, ht⟩ := (h4 K F₀ (max 1 H) hF₀.matrix_linear_eq_zero_lem_420 (le_max_left _ _)).2 hF₀.pos fun α => by
      have h1 : Real.exp (Height.logHeight₁ (F₀.coeff α)) ≤ max 1 H := le_max_of_le_right (hH ⟨_, Finset.mem_coe.2
        (Finset.mem_insert.2 (or_iff_not_imp_left.2 fun h => Finset.mem_image_of_mem _ (mem_support_iff.2 h))), rfl⟩)
      obtain ⟨⟨e, e0, e1, e2⟩, matrix_linear_eq_lem_9940⟩ := (sh K (F₀.coeff α)).1
      exact ⟨⟨e, e0, e1.trans h1, e2⟩, fun ι => (matrix_linear_eq_lem_9940 ι).trans h1⟩
    let u := Units.mk0 ((t : K) ^ ((s + 1) * d)) (pow_ne_zero _ (Nat.cast_ne_zero.2 t0.ne'))
    obtain ⟨D, CoreArithmeticNs646, -, hD⟩ := h3 K (C (u : K) * F₀) (max 1 _) le_rfl (le_max_left _ _) (((ge s N n d a b K F₀).1 hF₀).2.1 u).1
      fun α => ⟨(ht α).1, fun ι => le_max_of_le_right ((ht α).2 ι)⟩
    exact ⟨u, D, CoreArithmeticNs646, hD⟩
  obtain ⟨hF, e0⟩ := ((ge s N n d a b K F₀).1 hF₀).2.1 u₀
  rw [← e0] at hM matrixLinearDef_1292
  have e1 : ∀ (α : Kˣ) (γ : GL (Fin N) K), C ((α * u₀ : Kˣ) : K) * matrixSumMatrixDef_20 γ.val F₀ = C (α : K) * matrixSumMatrixDef_20 γ.val (C (u₀ : K) * F₀) :=
    fun α γ => by rw [(coreArithmeticDef_352.matrixSumMatrixDef_20 s N K _).2.2.1, Units.val_mul, C_mul, mul_assoc]
  generalize C (u₀ : K) * F₀ = F at hD hF hM matrixLinearDef_1292 e1
  have artin_galois_eq_lem_3740 : C ((1 : Kˣ) : K) * matrixSumMatrixDef_20 (1 : GL (Fin N) K).val F = F := by
    rw [Units.val_one, Units.val_one, C_1, one_mul, (coreArithmeticDef_352.matrixSumMatrixDef_20 s N K F).1]
  have artinGaloisDef_1108 := fun g => (((ge s N n d a b K F).1 hF).1 g).1
  have polynomial_rings_eq_lem_2166 := fun u g => (((ge s N n d a b K _).1 (artinGaloisDef_1108 g)).2.1 u).1
  obtain ⟨S₀, h₀⟩ := AbelianHeightsNs516.IsTensorLiouvilleLtPred ({(D : K)⁻¹} : Finset K)
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (u : Kˣ) (g : GL (Fin N) K), (v ∉ S₀ → u = 1 ∧ g = 1) ∧
      (v ∉ S → IsMatrixLinearEqPred534 n d a b (v.valuation K).valuationSubring (C (u : K) * matrixSumMatrixDef_20 g.val F)) := fun v => by
    by_cases m' : v ∈ S
    · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
    obtain ⟨g, h⟩ := matrixLinearDef_1292 v m'
    obtain ⟨u, hu⟩ := ((matrixLinearDef_580 s N n d a b K (v.valuation K).valuationSubring _ (artinGaloisDef_1108 g).matrix_linear_eq_zero_lem_420).1 (artinGaloisDef_1108 g).ne).1
    rw [← (matrixLinearDef_580 s N n d a b K ⊤ F hF.matrix_linear_eq_zero_lem_420).2.1 u g] at h
    by_cases m : v ∈ S₀
    · exact ⟨u, g, fun h => (h m).elim, fun _ => ⟨hu, h⟩⟩
    refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
    have := sz.1 K (v.valuation K).valuationSubring
    have w := hD _ (AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ (Nat.cast_ne_zero.2 CoreArithmeticNs646.ne') (natCast_mem _ D) (h₀ v m _ (Finset.mem_singleton_self _)))
    rw [← artin_galois_eq_lem_3740] at w
    rw [comb F u 1 g 1] at w ⊢
    exact (polynomial_rings_eq_lem_2330 s N n d a b K _ _ _ _ a0 hF.pos (polynomial_rings_eq_lem_2166 u g).matrix_linear_eq_zero_lem_420 ⟨hu, h⟩ w).1
  choose u g matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 using ch
  obtain ⟨σ, hσ⟩ := AbelianHeightsNs516.matrix_eq_lem_1402 K
  obtain ⟨γ, t, t0, IsMatrixLinearExistsPred212, ht⟩ := g1 S₀ g fun v m => (matrix_linear_le_lem_2040 v m).2
  obtain ⟨γ', t', h_eq_hyp_5686, tl', ht'⟩ := g2 S₀ (fun v => σ (u v)) fun v m => (congrArg σ (matrix_linear_le_lem_2040 v m).1).trans (map_one σ)
  obtain ⟨α, hα⟩ := hσ γ'
  refine ⟨α * u₀, γ, t * t', Nat.mul_pos t0 h_eq_hyp_5686, ?_, fun O o => ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul IsMatrixLinearExistsPred212 tl' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans IsMatrixLinearExistsPred212)).trans
      (polynomial_rings_exists_lem_684.val_fld_5762 _ _ _ 0 0 _ 0 Module.finrank_pos D1).2.2.2.1
  rw [e1]
  obtain rfl | ⟨v, rfl⟩ := core_arithmetic_le_lem_4728 O
  · exact ((matrixLinearDef_580 s N n d a b K ⊤ F hF.matrix_linear_eq_zero_lem_420).2.2 (((matrixLinearDef_580 s N n d a b K ⊤ F hF.matrix_linear_eq_zero_lem_420).1 hF.ne).2 hM)).2.1 _ γ
      (AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ α.ne_zero (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
      fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
  obtain ⟨p, core_arithmetic_ne_zero_lem_70⟩ := AbelianHeightsNs516.computable_abs_exists_lem _ o
  obtain ⟨p1, p2⟩ := AbelianHeightsNs516.computable_abs_exists_lem _ p
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  have w := ht' v 0 0
  simp only [(hα (u v)).1, (hα (u v)).2] at w
  rw [comb F (u v) α (g v) γ]
  refine ((matrixLinearDef_580 s N n d a b K _ _ (polynomial_rings_eq_lem_2166 (u v) (g v)).matrix_linear_eq_zero_lem_420).2.2 (polynomial_rings_le_lem_1078 v fun m => core_arithmetic_le_lem_2850 S v m core_arithmetic_ne_zero_lem_70)).2.1 _ _
    (AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ (Units.ne_zero _) (mm _ w.1) (AbelianHeightsNs516.matrix_linear_eq_lem_3186 _ p2 (mm _ w.2))) fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact AbelianHeightsNs516.matrix_linear_eq_lem_3186 _ p1 (mm _ (ht v i j).2)

end ProjectiveVarieties.E
