import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
import Proofs.AbelianHeights.SmoothHypersurfacesMvpolyPolyMatrix
set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveForm
open MvPolynomial NumberField IsDedekindDomain

theorem AbelianHeightsNs376.abelian_heights_le_lem_14 (matrixLinearDef_486 : IsLogExpLePred10) (c : ℕ) {c₁ r b b' P : ℕ} {D : ℝ} (r1 : 1 ≤ r) (D1 : 1 ≤ D) (matrix_linear_eq_lem_4104 : 0 < b) (h_lt_hyp_748 : 0 < b') (P0 : 0 < P)
    (h : (b : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c₁ r D) (h' : (b' : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c₁ r D) : ∃ H : ℝ, 1 ≤ H ∧ IsMvpolyPolyCardExistsPred10 c r ((b * b' * P : ℕ) * D) ≤ H ∧
      r * Real.log H ≤ (2 * r) ^ (c + c + (c₁ + c₁) + 4) * (1 + Real.log P + Real.log D) := by
  have PolynomialRingsNs244 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 P0
  have PolynomialRingsNs1846 : 1 ≤ P * D := one_le_mul_of_one_le_of_one_le PolynomialRingsNs244 D1
  have ge : ∀ k, P * D ≤ IsMvpolyPolyCardExistsPred10 k r (P * D) := fun k => (matrixLinearDef_486 k 0 r r 0 _ 0 r1 PolynomialRingsNs1846).1
  have mu : ∀ k k', IsMvpolyPolyCardExistsPred10 k r (P * D) * IsMvpolyPolyCardExistsPred10 k' r (P * D) ≤ IsMvpolyPolyCardExistsPred10 (k + k' + 1) r (P * D) := fun k k' => (matrixLinearDef_486 k k' r r 0 _ 0 r1 PolynomialRingsNs1846).2.2.2.1
  have m : IsMvpolyPolyCardExistsPred10 c₁ r D ≤ IsMvpolyPolyCardExistsPred10 c₁ r (P * D) := (matrixLinearDef_486 c₁ c₁ r r 0 D _ r1 D1).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) PolynomialRingsNs244)
  have a1 : (b : ℝ) * b' ≤ IsMvpolyPolyCardExistsPred10 (c₁ + c₁ + 1) r (P * D) :=
    (mul_le_mul (h.trans m) (h'.trans m) b'.cast_nonneg (b.cast_nonneg.trans (h.trans m))).trans (mu _ _)
  have a2 : ((b * b' * P : ℕ) : ℝ) * D ≤ IsMvpolyPolyCardExistsPred10 (c₁ + c₁ + 1 + 0 + 1) r (P * D) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact (mul_le_mul a1 (ge 0) (by linarith) (by linarith [ge (c₁ + c₁ + 1)])).trans (mu _ _)
  have WittSubspaceWeightNs10 : 1 ≤ ((b * b' * P : ℕ) : ℝ) * D := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos matrix_linear_eq_lem_4104 h_lt_hyp_748) P0)) D1
  refine ⟨IsMvpolyPolyCardExistsPred10 (c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1) r (P * D), PolynomialRingsNs1846.trans (ge _), ((matrixLinearDef_486 c c r r 0 _ _ r1 WittSubspaceWeightNs10).2.2.1 le_rfl le_rfl a2).trans
    ((matrixLinearDef_486 c _ r r 1 _ 0 r1 PolynomialRingsNs1846).2.2.2.2.2.2.1 (one_mul r).ge).1, (matrixLinearDef_486 _ 0 r r 0 _ 0 r1 PolynomialRingsNs1846).2.2.2.2.2.2.2.2.trans_eq ?_⟩
  rw [Real.log_mul (by linarith) (by linarith), ← add_assoc (1 : ℝ), show c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1 + 1 = c + c + (c₁ + c₁) + 4 by ring]

theorem abelian_heights_eq_lem_734 : IsComputableEqPred14 → IsLogExpLePred10 → IsPolynomialRingsEqPred1062 → IsMvpolyPolyEqPred100 → IsMvpolyPolyCoeffIffPred12 → PrimeSpectrumIdealValStruct2 → LogHeightFinrankLogStruct → IsPrimeSpectrumDiscrFinrankExistsPred → IsDiscrFinrankCoeffExistsPred2 → Szpiro := by
  classical
  intro coreArithmeticDef_926 h_step_hyp_41900 el artin_galois_le_lem_2234 gi absDef_184 sh ⟨cg, convex_measure_eq_lem_6468, convexMeasureDef_662⟩ ⟨cm, km, matrix_eq_lem_2602⟩
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((coreArithmeticDef_926 f g).2 h h').1
  refine ⟨fun σ => cm σ + cm σ + (cg σ + cg σ) + 4, ad (ad (ad km km) (ad convex_measure_eq_lem_6468 convex_measure_eq_lem_6468)) (.const 4), fun n d d3 K _ _ S F hF matrixLinearDef_1292 => ?_⟩
  obtain ⟨e⟩ := el n d
  have g1 := convexMeasureDef_662 (n + d) n (Nat.le_add_right n d)
  have g2 := convexMeasureDef_662 (n + d) 1 (by omega)
  have hc := matrix_eq_lem_2602 (n + d) n (Nat.le_add_right n d) d (Nat.le_add_left d n) d3
  obtain ⟨P0, D1, artinGaloisDef_1300⟩ := AbelianHeightsNs516.norm_integral_eq_of_measurable_lem S
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := absDef_184.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (absDef_184.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := core_arithmetic_le_lem_4728 O
      · exact ValuationSubring.mem_top _
      · exact (core_arithmetic_le_lem_2850 S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (AbelianHeightsNs516.abelian_heights_eq_zero_lem_6 q)
  have artin_galois_eq_lem_3740 : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (artin_galois_le_lem_2234 n K F).1]
  have matrix_linear_le_lem_2338 : ∀ (α : Kˣ) (γ : GL (Fin n) K), IsSmoothForm (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := matrixLinearDef_1292 v₀ n0
    rw [AbelianHeightsNs516.polynomial_rings_mem_lem_2 artin_galois_le_lem_2234 F a α g γ, ← q]
    exact AbelianHeightsNs516.mvpoly_poly_matrix_eq_lem_12 (Units.isUnit _) ((artin_galois_le_lem_2234 n K _).2.2.2.2.1 _ (((artin_galois_le_lem_2234 n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, matrixLinearDef_216⟩ := e.ne K F d0 hF (artin_galois_eq_lem_3740 ▸ matrix_linear_le_lem_2338 1 1)
  obtain ⟨S₀, h₀⟩ := AbelianHeightsNs516.IsTensorLiouvilleLtPred (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → ArtinGaloisNs3078 (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := matrixLinearDef_1292 v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [artin_galois_eq_lem_3740]
      exact (gi n d e K _ F hF (AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ matrixLinearDef_216 k.1 k.2.1⟩
  choose a g matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 using ch
  obtain ⟨s, hs⟩ := AbelianHeightsNs516.matrix_eq_lem_1402 K
  obtain ⟨γ, b, matrix_linear_eq_lem_4104, matrixLinearDef_486, hb⟩ := g1 K S₀ g fun v m => (matrix_linear_le_lem_2040 v m).2
  obtain ⟨γ', b', h_lt_hyp_748, bl', hb'⟩ := g2 K S₀ (fun v => s (a v)) fun v m => (congrArg s (matrix_linear_le_lem_2040 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((artin_galois_le_lem_2234 n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos matrix_linear_eq_lem_4104 h_lt_hyp_748) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := core_arithmetic_le_lem_4728 O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (matrix_linear_le_lem_2338 α γ)).imp fun _ => t _⟩
    obtain ⟨u, wittMvpolyPolyDef_84⟩ := AbelianHeightsNs516.computable_abs_exists_lem _ o
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := AbelianHeightsNs516.computable_abs_exists_lem _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [AbelianHeightsNs516.polynomial_rings_mem_lem_2 artin_galois_le_lem_2234 F (a v) α (g v) γ]
    refine AbelianHeightsNs516.move artin_galois_le_lem_2234 _ (AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ (Units.ne_zero _) (mm _ w.1) (AbelianHeightsNs516.matrix_linear_eq_lem_3186 _ core_arithmetic_eq_lem_20322 (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (polynomial_rings_le_lem_1078 v fun m => core_arithmetic_le_lem_2850 S v m wittMvpolyPolyDef_84)
    rw [mul_inv_rev, inv_inv]
    exact AbelianHeightsNs516.matrix_linear_eq_lem_3186 _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, MatrixLinearNs1458⟩ := AbelianHeightsNs376.abelian_heights_le_lem_14 h_step_hyp_41900 (cm (n + d)) Module.finrank_pos D1 matrix_linear_eq_lem_4104 h_lt_hyp_748 P0 matrixLinearDef_486 bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [AbelianHeightsNs516.mvpoly_poly_eq_lem_666, (artin_galois_le_lem_2234 n K F).2.1] at y
  rw [cond_2, ← artinGaloisDef_1300]
  exact y.trans MatrixLinearNs1458

end SmoothHypersurfaces.EffectiveForm
