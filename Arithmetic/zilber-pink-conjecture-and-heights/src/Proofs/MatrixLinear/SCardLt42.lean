import Proofs.MatrixLinear.SMatrixEq2202

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MatrixLinearNs1342.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 CoreArithmeticNs4008)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6)
open LT.A (LinearRecurrenceNs94 CoreArithmeticNs226)
open Top.U (polynomialRingsDef_1212 mvpolyPolyMvpolyDef_106)
variable {D : PolynomialRingsNs280} {J : IsPolynomialRingsEqPred490 D.n ℝ} {E : CoreArithmeticNs2402} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : LinearRecurrenceNs94 → ι → ℤ}
  {𝔪 : Submodule ℂ (CombinatoricsGraphNs978 ι)} {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ}
  {z : CoreArithmeticNs1920 m ℝ} {n : LinearRecurrenceNs94 → ℤ} {K : ArtinGaloisNs206 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : LinearRecurrenceNs94 → CombinatoricsGraphNs978 ι} {c : CoreArithmeticNs1920 m ℂ}

theorem card_lt_lem_42 (U : Finset ι) : idealSumDef Uᶜ = 1 - idealSumDef U := by
  rw [idealSumDef, idealSumDef, ← diagonal_one, diagonal_sub]; congr; funext p; by_cases d : p ∈ U <;> simp [d]
theorem card_eq_lem_582 (U : Finset ι) : (idealSumDef U).rank = U.card := by
  classical
  rw [idealSumDef, rank_diagonal]; simp
theorem sum_eq_lem_2602 (σ : LinearRecurrenceNs94) (Y : CombinatoricsGraphNs978 ι) : (mvpoly_poly_eq_lem_12 σ Y).rank = Y.rank := matrix_linear_eq_of_matrix_lem_188 σ.toRingHom Y
theorem absDef_2 (k : WittSubspaceNs754 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {G G' : CombinatoricsGraphNs978 ι} (i : G * G' = 1) {U : Finset ι} {t e} {g : CoreArithmeticNs1920 D.n ℝ}
    {A : CoreArithmeticNs1920 m ℝ} (b : ∀ x, ρ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) * (G * absMeasurableDef U * G') = G * absMeasurableDef U * G' * ρ x) (r : ArtinGaloisNs3170 β (G * idealSumDef U * G') e)
    (o : g * artin_galois_iff_lem_86 t = artin_galois_iff_lem_86 t * g ∧ IsUnit A ∧ A * artin_galois_iff_lem_86 a = artin_galois_iff_lem_86 a * A ∧ ∀ j, A * artin_galois_iff_lem_86 (ϱ j) = (∑ l, g l j • artin_galois_iff_lem_86 (ϱ l)) * A) :
    ∃ X X', Q β X (matrixMatrixDef_14 A) ∧ Q β X' (matrixMatrixDef_14 A⁻¹) ∧ ∀ σ, X' σ * X σ = 1 ∧ ∃ V, (V = U ∨ (V = Uᶜ ∧ V.card = U.card)) ∧
      X σ * mvpoly_poly_eq_lem_12 σ (G * idealSumDef U * G') = mvpoly_poly_eq_lem_12 σ (G * idealSumDef V * G') * X σ ∧ mvpoly_poly_eq_lem_12 σ (G * idealSumDef U * G') * X' σ = X' σ * mvpoly_poly_eq_lem_12 σ (G * idealSumDef V * G') := by
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := o
  have i' := mul_eq_one_comm.1 i
  have u := congrArg matrixMatrixDef_14 (nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 polynomial_rings_le_lem_1078))
  replace matrix_linear_le_lem_2040 := congrArg matrixMatrixDef_14 matrix_linear_le_lem_2040
  replace core_arithmetic_le_lem_1400 := congrArg matrixMatrixDef_14 core_arithmetic_le_lem_1400
  simp only [map_mul, map_one, matrix_eq_lem_2388] at u matrix_linear_le_lem_2040 core_arithmetic_le_lem_1400
  have u' := mul_eq_one_comm.1 u
  have v : ∀ x, matrixMatrixDef_14 A * matrix_linear_eq_lem_5424 ϱ x = matrix_linear_eq_lem_5424 ϱ (matrixMatrixDef_14 g *ᵥ x) * matrixMatrixDef_14 A := fun x => by
    have := fun j => congrArg matrixMatrixDef_14 (core_arithmetic_le_lem_2942 j)
    simp only [map_mul, matrix_eq_lem_2388, tensor_liouville_eq_of_sum_lem_2 fun l => g l _] at this
    simp only [matrix_linear_eq_lem_5424, Finset.mul_sum, mul_smul_comm, this, ← smul_mul_assoc, ← Finset.sum_mul, Finset.smul_sum, smul_smul, mulVec,
      dotProduct, Finset.sum_smul, mul_comm (x _)]
    rw [Finset.sum_comm]; rfl
  generalize matrixMatrixDef_14 A⁻¹ = B', matrixMatrixDef_14 A = B at u u' v core_arithmetic_le_lem_1400
  obtain ⟨X, q⟩ := k.matrix_linear_prop_of_prime_lem_26 core_arithmetic_le_lem_1400
  obtain ⟨X', q'⟩ := k.matrix_linear_prop_of_prime_lem_26 (c := B') (by linear_combination (norm := noncomm_ring) u * polynomial_rings_eq_of_matrix_lem_166 a * B' - B' * polynomial_rings_eq_of_matrix_lem_166 a * u' - B' * core_arithmetic_le_lem_1400 * B')
  have w : G * absMeasurableDef U * G' = 1 - (G * idealSumDef U * G' + G * idealSumDef U * G') := by 
    rw [matrix_linear_eq_lem_10446, mul_sub, sub_mul, mul_one, i, mul_add, add_mul]
  have pp : ∀ σ, mvpoly_poly_eq_lem_12 σ (G * idealSumDef U * G') * mvpoly_poly_eq_lem_12 σ (G * idealSumDef U * G') = mvpoly_poly_eq_lem_12 σ (G * idealSumDef U * G') := fun σ => by
    rw [← map_mul, mul_assoc, ← mul_assoc G', ← mul_assoc G', i', one_mul, ← mul_assoc, mul_assoc G, matrix_linear_lt_lem_364]
  have polynomial_rings_eq_lem_5644 : Q β (fun σ => mvpoly_poly_eq_lem_12 σ (G * idealSumDef U * G')) (polynomial_rings_eq_of_matrix_lem_166 e) := Q.linear_recurrence_le_lem r
  have core_arithmetic_eq_lem_856 := Q.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 (polynomial_rings_eq_lem_5644.add polynomial_rings_eq_lem_5644)
  have t2 := k.f.ext (core_arithmetic_eq_lem_856.mul core_arithmetic_eq_lem_856) .mvpoly_poly_eq_lem fun σ => by linear_combination (norm := noncomm_ring) pp σ + pp σ + pp σ + pp σ
  have core_arithmetic_eq_lem_9912 := fun x => k.f.ext ((k.submoduleMatrixMatrixDef_2 (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x)).mul core_arithmetic_eq_lem_856) (core_arithmetic_eq_lem_856.mul (k.submoduleMatrixMatrixDef_2 x)) fun σ => by
    have := congrArg (mvpoly_poly_eq_lem_12 σ) (b (σ.symm ∘ x))
    rwa [w, map_mul, map_mul, map_sub, map_add, map_one, ← matrix_eq_lem_1194] at this
  generalize 1 - (polynomial_rings_eq_of_matrix_lem_166 e + polynomial_rings_eq_of_matrix_lem_166 e) = T at core_arithmetic_eq_lem_856 t2 core_arithmetic_eq_lem_9912
  refine ⟨X, X', q, q', fun σ => ?_⟩
  have y := k.f.inj (q'.mul q) .mvpoly_poly_eq_lem u σ
  obtain ⟨l, hl⟩ := k.matrix_linear_eq_lem_7046 (((core_arithmetic_eq_lem_856.mul q').mul core_arithmetic_eq_lem_856).mul q) (fun x => by
    have := core_arithmetic_eq_lem_9912 (matrixMatrixDef_14 g *ᵥ x)
    rw [mulVec_mulVec, ← matrix_linear_le_lem_2040, ← mulVec_mulVec] at this
    have s : B' * matrix_linear_eq_lem_5424 ϱ (matrixMatrixDef_14 g *ᵥ polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) = matrix_linear_eq_lem_5424 ϱ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) * B' := by
      linear_combination (norm := noncomm_ring) u * matrix_linear_eq_lem_5424 ϱ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) * B' - B' * matrix_linear_eq_lem_5424 ϱ (matrixMatrixDef_14 g *ᵥ polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) * u' - B' * v _ * B'
    have s' : T * matrix_linear_eq_lem_5424 ϱ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) = matrix_linear_eq_lem_5424 ϱ x * T := by
      linear_combination (norm := noncomm_ring) T * core_arithmetic_eq_lem_9912 x * T + t2 * matrix_linear_eq_lem_5424 ϱ x * T - T * matrix_linear_eq_lem_5424 ϱ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) * t2
    linear_combination (norm := noncomm_ring) T * B' * T * v x - T * B' * this * B + T * s * T * B + s' * B' * T * B) σ
  obtain ⟨P, rfl | rfl, p1, p2⟩ := pm (pp σ) y hl
  · exact ⟨y, U, .inl rfl, p2⟩
  have s : mvpoly_poly_eq_lem_12 σ (G * idealSumDef Uᶜ * G') = 1 - mvpoly_poly_eq_lem_12 σ (G * idealSumDef U * G') := by rw [card_lt_lem_42, mul_sub, sub_mul, mul_one, i, map_sub, map_one]
  have d : ∀ V : Finset ι, (mvpoly_poly_eq_lem_12 σ (G * idealSumDef V * G')).trace = V.card := fun V => by
    rw [matrix_linear_eq_lem_13362, trace_mul_cycle, i', one_mul]; simp [idealSumDef]
  rw [← s] at p1 p2
  exact ⟨y, Uᶜ, .inr ⟨rfl, Nat.cast_injective (R := ℂ) (by rw [← d, ← d, p1])⟩, p2⟩
theorem gen : PolynomialRingsNs1888 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M U G G' t e o cr PolynomialRingsNs498 A1 abelianHeightsDef_526 r1 => by
  classical
  obtain ⟨K, γ, α, δ, k⟩ := mvpolyPolyDef_32 M
  have cm := M.separable_eq_lem_16.1.mem.2.1
  have := cm.1
  have := matrix_linear_eq_lem_13222 M.separable_eq_lem_16.1
  have i := o.inv.1
  have derivSumDef_2 : ∀ {Y Y' : CombinatoricsGraphNs978 ι}, Y * Y' = 1 → Y.det ≠ 0 ∧ Y'.det ≠ 0 := fun e =>
    mul_ne_zero_iff.1 (by rw [← det_mul, e, det_one]; exact one_ne_zero)
  replace abelianHeightsDef_526 : ArtinGaloisNs3170 β (1 * idealSumDef (U 0) * 1) (e 0) := by rwa [one_mul, mul_one]
  replace r1 : ArtinGaloisNs3170 β (G * idealSumDef (U 1) * G') (e 1) := by
    rw [ArtinGaloisNs3170, Matrix.mul_assoc, Matrix.mul_assoc, ← r1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
  have q0 : Q β (fun σ => mvpoly_poly_eq_lem_12 σ (1 * idealSumDef (U 0) * 1)) (polynomial_rings_eq_of_matrix_lem_166 (e 0)) := Q.linear_recurrence_le_lem abelianHeightsDef_526
  have witt_subspace_eq_lem_336 : Q β (fun σ => mvpoly_poly_eq_lem_12 σ (G * idealSumDef (U 1) * G')) (polynomial_rings_eq_of_matrix_lem_166 (e 1)) := Q.linear_recurrence_le_lem r1
  have c : ∀ σ V₀ V₁, (V₀ = U 0 ∨ (V₀ = (U 0)ᶜ ∧ V₀.card = (U 0).card)) → (V₁ = U 1 ∨ (V₁ = (U 1)ᶜ ∧ V₁.card = (U 1).card)) →
      (mvpoly_poly_eq_lem_12 σ (1 * idealSumDef (U 0) * 1)).rank ≤ (mvpoly_poly_eq_lem_12 σ (G * idealSumDef V₁ * G') * mvpoly_poly_eq_lem_12 σ (1 * idealSumDef V₀ * 1)).rank + 1 := fun σ V₀ V₁ u v => by
    rw [← map_mul, sum_eq_lem_2602, sum_eq_lem_2602, one_mul, one_mul, mul_one, mul_one, card_eq_lem_582, mul_assoc G, mul_assoc G,
      rank_mul_eq_right_of_det_ne_zero _ _ (derivSumDef_2 i).1]
    exact cr.2 ![V₀, V₁] (Fin.forall_fin_two.2 ⟨u, v⟩)
  have coreArithmeticDef_224 : ∀ c : CoreArithmeticNs1920 m ℚ, c.rank = (polynomial_rings_eq_of_matrix_lem_166 c).rank := fun c => (matrix_linear_eq_of_matrix_lem_188 (Rat.castHom ℂ) c).symm
  have rr : ∀ c : CoreArithmeticNs1920 m ℝ, c.rank = (matrixMatrixDef_14 c).rank := fun c => (matrix_linear_eq_of_matrix_lem_188 ofRealHom c).symm
  obtain ⟨p, (qp : Q β _ (matrixMatrixDef_14 p))⟩ := k.f.matrix_prop_lem_22 (X := fun σ => (if CoreArithmeticNs226 E σ (.refl ℂ) then 1 else 0 : ℂ) • 1) (fun σ τ d => by
    simp only [show CoreArithmeticNs226 E σ (.refl ℂ) ↔ CoreArithmeticNs226 E τ (.refl ℂ) from forall₃_congr fun x u _ => by rw [d x u]]) fun σ => by
    simp only [show CoreArithmeticNs226 E (IsPolynomialRingsExistsPred102 σ) (.refl ℂ) ↔ CoreArithmeticNs226 E σ (.refl ℂ) from forall₃_congr fun x u v => by
      rw [show IsPolynomialRingsExistsPred102 σ x = σ x from (cm.2.2 σ x u).2.symm.trans (congrArg σ v)], matrix_eq_lem_1158, apply_ite star, star_one, star_zero]
  obtain ⟨f, hf⟩ := k.f.witt_subspace_eq_of_mvpoly_poly_lem k.pr k.matrix_linear_prop_lem_860 qp fun t => ⟨_, rfl⟩
  refine ⟨⟨?_, ?_⟩, p, finrank_exists_of_card_abs_lem (p := f) (hf.trans (congrArg (f.aeval ·) (matrix_eq_lem_2388 a).symm)), fun d => ?_, matrix_lt_lem_48 ((map_mul matrixMatrixDef_14 _ _).trans
    (k.f.ext (qp.mul qp) qp fun σ => by split_ifs <;> simp)), fun g A b => ?_⟩
  · simp only [coreArithmeticDef_224, k.f.inj_exists_of_matrix_lem q0, k.f.inj_exists_of_matrix_lem witt_subspace_eq_lem_336, sum_eq_lem_2602, one_mul, mul_one, rank_mul_eq_left_of_det_ne_zero _ _ (derivSumDef_2 i).2,
      rank_mul_eq_right_of_det_ne_zero _ _ (derivSumDef_2 i).1, card_eq_lem_582, cr.1]
  · rw [coreArithmeticDef_224, coreArithmeticDef_224, matrix_eq_lem_2202, k.f.inj_exists_of_matrix_lem q0, k.f.inj_exists_of_matrix_lem (witt_subspace_eq_lem_336.mul q0)]
    refine (Finset.sum_le_sum fun t _ => c _ _ _ (.inl rfl) (.inl rfl)).trans ?_
    rw [Finset.sum_add_distrib]
    simpa using (k.f.nat_deg_val_ne_zero_lem k.al.1 k.pr k.matrix_linear_prop_lem_860).2
  · simpa [CoreArithmeticNs226] using k.f.inj qp .mvpoly_poly_eq_lem_20 (d ▸ map_zero matrixMatrixDef_14) (.refl ℂ)
  obtain ⟨MatrixLinearNs766, h_step_hyp_25906, a0, -, matrix_linear_eq_lem_4104⟩ := absDef_2 k (mul_one 1) (fun x => by rw [one_mul, mul_one]; exact PolynomialRingsNs498 x) abelianHeightsDef_526 (b 0).2
  obtain ⟨PolynomialRingsNs1846, h_step_hyp_44084, -, a1, mvpoly_poly_eq_lem_1986⟩ := absDef_2 k i (fun x => by
    have : G' * (ρ (polynomial_rings_eq_of_matrix_lem_166 (t 1) *ᵥ x) * G) * absMeasurableDef (U 1) = absMeasurableDef (U 1) * (G' * (ρ x * G)) := A1 x
    linear_combination (norm := noncomm_ring) G * this * G' - i * ρ (polynomial_rings_eq_of_matrix_lem_166 (t 1) *ᵥ x) * G * absMeasurableDef (U 1) * G' +
      G * absMeasurableDef (U 1) * G' * ρ x * i) r1 (b 1).2
  obtain ⟨t₀, u₀⟩ := K.polynomial_rings_iff_lem_290 (.refl ℂ)
  obtain ⟨t₁, u₁⟩ := K.polynomial_rings_iff_lem_290 starRingAut
  simp only [rr, map_mul, matrix_eq_lem_2388]
  rw [k.f.inj_exists_of_matrix_lem (q0.mul qp), k.f.inj_exists_of_matrix_lem ((((witt_subspace_eq_lem_336.mul a1).mul a0).mul q0).mul qp)]
  refine (Finset.sum_le_sum (g := fun t => _ + if CoreArithmeticNs226 E (K.s t) (.refl ℂ) then 1 else 0) fun t _ => ?_).trans
    (Finset.sum_add_distrib.le.trans (Nat.add_le_add_left ?_ _))
  · split_ifs
    · obtain ⟨sumDef_200, V₀, v0, polynomial_rings_lt_lem_158, -⟩ := matrix_linear_eq_lem_4104 (K.s t)
      obtain ⟨core_arithmetic_le_lem_1694, V₁, v1, -, abelianHeightsDef_260⟩ := mvpoly_poly_eq_lem_1986 (K.s t)
      rw [one_smul, mul_one (mvpoly_poly_eq_lem_12 _ _), mul_one (_ * mvpoly_poly_eq_lem_12 _ _), abelianHeightsDef_260, mul_assoc _ (MatrixLinearNs766 _), polynomial_rings_lt_lem_158, ← mul_assoc _ _ (MatrixLinearNs766 _),
        rank_mul_eq_left_of_det_ne_zero _ _ (derivSumDef_2 sumDef_200).2, mul_assoc (h_step_hyp_44084 _), rank_mul_eq_right_of_det_ne_zero _ _ (derivSumDef_2 core_arithmetic_le_lem_1694).1]
      exact c _ _ _ v0 v1
    · simp
  · rw [← Finset.card_filter]
    refine (Finset.card_le_card fun t d => ?_).trans (Finset.card_le_two (a := t₀) (b := t₁))
    exact Finset.mem_insert.2 (((Finset.mem_filter.1 d).2.symm.IsCoreArithmeticEqPred2 cm).imp (fun y => ArtinGaloisNs206.cont_eq_zero_lem fun x v => (y x v).trans (u₀ x v))
      fun y => Finset.mem_singleton.2 (ArtinGaloisNs206.cont_eq_zero_lem fun x v => (y x v).trans (u₁ x v)))
end PureShimura.MatrixLinearNs1342.S
