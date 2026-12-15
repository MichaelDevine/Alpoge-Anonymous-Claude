import Proofs.MatrixLinear.MatrixLinearNs2740CombinatoricsGraph12
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs1556
open Matrix Complex Filter Topology PureShimura.L MatrixLinearNs636 MatrixLinearNs2740 Polynomial
variable {D : PolynomialRingsNs280} {e : CoreArithmeticNs1920 D.n ℝ} {π g : CoreArithmeticNs1920 D.n ℚ}

theorem zmodZmodDef {R : Type} [CommRing R] {p c : CoreArithmeticNs1920 D.n R} (h : LinearRecurrenceNs142 p) (hc : c ∈ MatrixLinearNs6 D R) :
    ∃ b ∈ Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)), p * b = p * c :=
  h.propIndicator ((Subalgebra.toSubmodule (Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)))).map (LinearMap.mulLeft R p))
    ⟨1, Subalgebra.one_mem _, mul_one p⟩
    (fun x => ⟨_, Algebra.subset_adjoin (R := R) ⟨x, rfl⟩, by
      show p * ad D.L R _ = _
      rw [← h.l, ← mul_assoc, h.id]⟩)
    (fun _ _ _ _ ⟨u, u1, core_arithmetic_eq_lem_20322⟩ ⟨v, v1, v2⟩ => ⟨u * v, Subalgebra.mul_mem _ u1 v1, by
      rw [← core_arithmetic_eq_lem_20322, ← v2]; exact h.mul (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) u1) v⟩) hc
theorem sym {R : Type} [CommRing R] {p : CoreArithmeticNs1920 D.n R} (h : LinearRecurrenceNs142 p) : pᵀ * matrix_linear_mem_lem_2370 D.L R = matrix_linear_mem_lem_2370 D.L R * p := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, ← h.r, ← h.l, mul_assoc]
theorem matrix_eq_lem_2124 (l : ℝ →ₗ[ℚ] ℚ) (a : CoreArithmeticNs1920 D.n ℚ) : (e * submoduleMatrixMatrixDef_2 a).map l = e.map l * a := Matrix.ext fun i j => by
  simp [mul_apply, submoduleMatrixMatrixDef_2, mul_comm (e _ _), ← Rat.smul_def, mul_comm (l _)]
theorem matrix_eq_lem_2870 (l : ℝ →ₗ[ℚ] ℚ) (a : CoreArithmeticNs1920 D.n ℚ) : (submoduleMatrixMatrixDef_2 a * e).map l = a * e.map l := Matrix.ext fun i j => by
  simp [mul_apply, submoduleMatrixMatrixDef_2, ← Rat.smul_def]
theorem matrix_linear_eq_lem_1830 (l : ℝ →ₗ[ℚ] ℚ) (a : CoreArithmeticNs1920 D.n ℚ) : (e.map l * a).trace = l (e * submoduleMatrixMatrixDef_2 a).trace := by
  rw [← matrix_eq_lem_2124]; exact (AddMonoidHom.map_trace l _).symm
structure MatrixLinearNs342 (e : CoreArithmeticNs1920 D.n ℝ) (π : CoreArithmeticNs1920 D.n ℚ) : Prop where
  matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e
  ce : LinearRecurrenceNs142 π
  tensor_liouville_eq_lem : e * submoduleMatrixMatrixDef_2 π = e
  z : ∀ v, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 v = 0) → π *ᵥ v = 0
  inj : ∀ B B', e.map (algebraMap ℝ ℂ) * mvpolyPolyMvpolyDef_106 ℂ B = e.map (algebraMap ℝ ℂ) * mvpolyPolyMvpolyDef_106 ℂ B' → π * B = π * B'
theorem idealSumDef (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (h : IsSubmoduleEqZeroPred6 D e) {U : MatrixLinearNs1520 D.n} (t : D.CoreArithmeticNs236 U D.y₀) (s : D.submoduleAbsDef U D.y₀ = D.X) :
    ∃ π, MatrixLinearNs342 e π ∧ ∀ v, π *ᵥ v ∈ U := by
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := MatrixLinearNs2868.matrix_linear_iff_of_submodule_lem_24 core_arithmetic_le_lem_6338 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 h t s
  exact ⟨π, ⟨h, ⟨(matrix_linear_le_lem_512 π 1 (by rw [p2, map_one, mul_one])).trans (mul_one π), fun v => (core_arithmetic_iff_lem_736 v).2.symm, fun v => ((core_arithmetic_iff_lem_736 v).2.trans (core_arithmetic_iff_lem_736 v).1).symm⟩,
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (by rwa [← MatrixLinearNs2868.artin_galois_eq_lem_8864] at p2)),
    fun v k => core_arithmetic_ne_zero_lem_70 v (MatrixLinearNs2868.supp_coeff_eq_zero_of_mvpoly_poly_lem matrix_linear_eq_lem_10350 h k), matrix_linear_le_lem_512⟩, p1⟩
theorem MatrixLinearNs342.polynomial_rings_exists_lem (h : MatrixLinearNs342 e π) (a : PolynomialRingsNs2040 D g) : g * (1 - π) = 1 - π := mulVec_injective (funext fun v => by
  rw [← mulVec_mulVec]
  refine a.2 _ fun y hy => ?_
  have := (h.matrix_linear_eq_lem_2184.2 (matrix_linear_prop_of_prime_lem_26 ((1 - π) *ᵥ v))).2 y hy
  rwa [← matrix_eq_lem_1592, mulVec_mulVec _ e, show submoduleMatrixMatrixDef_2 (1 - π) = submoduleMatrixMatrixDef_2 1 - submoduleMatrixMatrixDef_2 π from map_sub (mvpolyPolyMvpolyDef_106 ℝ) _ _, matrix_eq_lem_870, mul_sub, mul_one, h.tensor_liouville_eq_lem, sub_self,
    zero_mulVec, sub_zero, ← matrix_eq_lem_870, ← show submoduleMatrixMatrixDef_2 (1 - π) = submoduleMatrixMatrixDef_2 1 - submoduleMatrixMatrixDef_2 π from map_sub (mvpolyPolyMvpolyDef_106 ℝ) _ _, matrix_eq_lem_1592] at this)
theorem MatrixLinearNs342.polynomialRingsDef_124 (el : IsAbsExistsPred82) (h : MatrixLinearNs342 e π) (a : PolynomialRingsNs2040 D g) : g * π = π * g := by
  have b := det_eq_lem_84 el a
  have k : (1 - π)ᵀ * matrix_linear_mem_lem_2370 D.L ℚ = matrix_linear_mem_lem_2370 D.L ℚ * (1 - π) := by rw [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one, sym h.ce]
  have : (1 - π) * g = 1 - π := ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← k]
    conv_lhs => rw [← h.polynomial_rings_exists_lem a, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc gᵀ, MatrixLinearNs2814.matrix_linear_mem_lem_2370 b.2 (mul_nonsing_inv _ b.1)])
  have := this.trans (h.polynomial_rings_exists_lem a).symm
  rwa [sub_mul, mul_sub, one_mul, mul_one, sub_right_inj, eq_comm] at this
theorem MatrixLinearNs342.matrix_linear_eq_lem_5658 (h : MatrixLinearNs342 e π) : e.map (algebraMap ℝ ℂ) * mvpolyPolyMvpolyDef_106 ℂ π = e.map (algebraMap ℝ ℂ) := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix h.tensor_liouville_eq_lem
  rwa [map_mul, show submoduleMatrixMatrixDef_2 π = mvpolyPolyMvpolyDef_106 ℝ π from rfl, submodule_matrix_mem_lem_20] at this

theorem MatrixLinearNs342.polynomial_rings_dvd_of_mvpoly_poly_lem (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (val_fld_3346 : F.PolynomialRingsNs1912) (h : MatrixLinearNs342 e π) : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
    (∀ ε ∈ Set.range fun l : ℝ →ₗ[ℚ] ℚ => e.map l, ∀ b' ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
      (ε * π * b' * b).trace = 0) → π * b = 0 := fun b hb k => by
  obtain ⟨V, t, s⟩ := IsAbsExistsPred14 val_fld_3346 D
  obtain ⟨e', i, -, -, n⟩ := tensor_liouville_eq_lem D
  rw [← MatrixLinearNs2868.matrix_linear_eq_lem_13270 matrix_linear_eq_lem_10350 h.matrix_linear_eq_lem_2184 i, ← matrix_linear_eventually_lem_2 h.matrix_linear_eq_lem_2184] at n
  have matrixDef_284 := MatrixLinearNs2740.combinatoricsGraphDef_12 matrix_linear_eq_lem_10350 h.matrix_linear_eq_lem_2184
  have m : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)), submoduleMatrixMatrixDef_2 b ∈ MatrixLinearNs6 D ℝ := fun b hb =>
    matrix_linear_mem_lem_2752 (MatrixLinearNs6 D ℝ) (by rintro _ ⟨x, rfl⟩; rw [matrix_linear_mem_lem_1034]; exact matrix_linear_mem_lem_1954 _) hb
  obtain ⟨a, a1, a2⟩ := zmodZmodDef matrixDef_284 (m b hb)
  let W := Submodule.span ℝ ((fun b => e * submoduleMatrixMatrixDef_2 b) '' (Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)) : Set (CoreArithmeticNs1920 D.n ℚ)))
  have w : W * W ≤ W := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨u, u1, rfl⟩, _, ⟨v, v1, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u * v, mul_mem u1 v1, by simp only [matrix_eq_lem_2850]; exact matrixDef_284.mul (m u u1) _⟩
  have := (n V t s).2 a a1 fun c hc => by
    have hc : c ∈ MatrixLinearNs6 D ℝ := Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hc
    rw [a2, trace_mul_comm, ← mul_assoc, ← matrixDef_284.polynomialRingsDef_124 hc]
    refine Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (submoduleMatrixMatrixDef_2 b))) |>.2 ?_
      (matrixDef_284.propIndicator W (Submodule.subset_span ⟨1, one_mem _, by simp only [matrix_eq_lem_870, mul_one]⟩)
        (MatrixLinearNs636.top (W.comap (LinearMap.mulLeft ℝ e ∘ₗ matrixDef_478 D.L ℝ)) (algebraMap ℚ ℝ) fun x => Submodule.subset_span
          ⟨_, Algebra.subset_adjoin ⟨x, rfl⟩, by
            show e * submoduleMatrixMatrixDef_2 (ad D.L ℚ _) = e * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 x)
            rw [← h.ce.l, matrix_eq_lem_2850, ← mul_assoc, h.tensor_liouville_eq_lem, matrix_eq_lem_2154]⟩) (fun _ _ _ _ u v => w (Submodule.mul_mem_mul u v)) hc)
    rintro _ ⟨u, u1, rfl⟩
    refine (Module.forall_dual_apply_eq_zero_iff ℚ (e * submoduleMatrixMatrixDef_2 u * submoduleMatrixMatrixDef_2 b).trace).1 fun l => ?_
    rw [← k _ ⟨l, rfl⟩ u u1, mul_assoc (e.map l * π), mul_assoc (e.map l), matrix_linear_eq_lem_1830, matrix_eq_lem_2850, ← mul_assoc, h.tensor_liouville_eq_lem, matrix_eq_lem_2850, mul_assoc]
  refine (h.inj b 0 ?_).trans (mul_zero π)
  have := congrArg (algebraMap ℝ ℂ).mapMatrix (a2.symm.trans this)
  rwa [map_mul, show submoduleMatrixMatrixDef_2 b = mvpolyPolyMvpolyDef_106 ℝ b from rfl, submodule_matrix_mem_lem_20, map_zero, ← mul_zero (e.map (algebraMap ℝ ℂ)), ← map_zero (mvpolyPolyMvpolyDef_106 ℂ)] at this

theorem MatrixLinearNs342.core_arithmetic_eq_lem_154 (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (el : IsAbsExistsPred82) (h : MatrixLinearNs342 e π) {δ δ' : CoreArithmeticNs1920 D.n ℚ} {y x} {η : CoreArithmeticNs1920 D.n ℂ} (a : MatrixLinearNs2678 D δ y x) (a' : PolynomialRingsNs2040 D δ')
    (b : N.MatrixLinearNs34 D η) (c : η * e.map ofReal = e.map ofReal * η) (d : (e * submoduleMatrixMatrixDef_2 δ').map ofReal * η = η * (e * submoduleMatrixMatrixDef_2 δ).map ofReal) :
    ∃ x', ConvexMeasureGenNs π δ x (π * δ') x' := by
  have mvpoly_poly_coeff_le_lem_92 : LinearRecurrenceNs142 (e.map (algebraMap ℝ ℂ)) := (MatrixLinearNs2740.combinatoricsGraphDef_12 matrix_linear_eq_lem_10350 h.matrix_linear_eq_lem_2184).map (algebraMap ℝ ℂ)
  have g1 := mvpolyPolySumDef tensor_liouville_eq_lem matrix_linear_eq_lem_10350 el h.matrix_linear_eq_lem_2184 ℂ a.1
  have g2 := mvpolyPolySumDef tensor_liouville_eq_lem matrix_linear_eq_lem_10350 el h.matrix_linear_eq_lem_2184 ℂ a'
  have f : ∀ g, (e * submoduleMatrixMatrixDef_2 g).map ofReal = e.map (algebraMap ℝ ℂ) * mvpolyPolyMvpolyDef_106 ℂ g := fun g => by
    rw [← submodule_matrix_mem_lem_20 (F := ℝ)]; exact map_mul (algebraMap ℝ ℂ).mapMatrix _ _
  rw [f, f] at d
  have k := ConvexMeasureGenNs.conj (x := x) mvpoly_poly_coeff_le_lem_92 b c (by rw [mul_assoc, g1]) (by rw [mul_assoc, g2]) d (ConvexMeasureGenNs.self mvpoly_poly_coeff_le_lem_92 g1.symm)
  have e1 := h.matrix_linear_eq_lem_5658
  have e2 : mvpolyPolyMvpolyDef_106 ℂ π * e.map (algebraMap ℝ ℂ) = e.map (algebraMap ℝ ℂ) := ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← sym (p := mvpolyPolyMvpolyDef_106 ℂ π) (h.ce.map (algebraMap ℚ ℂ)), mul_assoc, ← sym mvpoly_poly_coeff_le_lem_92, ← mul_assoc, ← transpose_mul, e1])
  have hi := h.inj
  generalize e.map (algebraMap ℝ ℂ) = p at *
  generalize η *ᵥ _ = z at k
  have q : ∀ P, p * aeval (p * mvpolyPolyMvpolyDef_106 ℂ δ') P = p * mvpolyPolyMvpolyDef_106 ℂ (aeval (π * δ') P) := fun P => by
    have := matrix_linear_eq_lem_8906 (η := 1) (r := p * mvpolyPolyMvpolyDef_106 ℂ δ') (r' := mvpolyPolyMvpolyDef_106 ℂ (π * δ')) (by simp) mvpoly_poly_coeff_le_lem_92.id (by rw [mul_assoc, g2]) (by
      rw [map_mul, mul_assoc, g2, ← mul_assoc, ← mul_assoc, e1, e2]) (by
      rw [one_mul, mul_one, map_mul, ← mul_assoc, ← mul_assoc, mvpoly_poly_coeff_le_lem_92.id, e1]) P
    rwa [one_mul, mul_one, aeval_algHom_apply] at this
  obtain ⟨P₀, h0⟩ := matrix_linear_eq_lem_10436 a
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ : ∃ m, π * m = m ∧ p * mvpolyPolyMvpolyDef_106 ℂ m = p * ad D.L ℂ z :=
    ⟨π * aeval (π * δ') P₀, by rw [← mul_assoc, h.ce.id], by rw [map_mul, ← mul_assoc, e1, ← q, (k P₀).2 h0]⟩
  obtain ⟨x', rfl⟩ := matrix_linear_exists_of_matrix_lem_38 D.mem (δ := m) fun v => by
    have := hi (ad D.L ℚ (m *ᵥ v)) (m * ad D.L ℚ v - ad D.L ℚ v * m) (by
      rw [map_sub, map_mul, map_mul, matrix_linear_mem_lem_1034, matrix_linear_mem_lem_1034, ← sum_eq_lem_322, mvpoly_poly_coeff_le_lem_92.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc,
        mvpoly_poly_coeff_le_lem_92.polynomialRingsDef_124 (matrix_linear_mem_lem_1954 _), mul_assoc _ p, show (algebraMap ℚ ℂ).mapMatrix m = mvpolyPolyMvpolyDef_106 ℂ m from rfl, log_sum_prod_exists_lem, mvpoly_poly_coeff_le_lem_92.l, matrix_linear_eq_lem_4996])
    rwa [h.ce.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc, h.ce.polynomialRingsDef_124 (matrix_linear_mem_lem_1954 _), mul_assoc _ π, m1] at this
  refine ⟨x', fun P => ⟨fun u => hi _ _ ?_, fun u => hi _ _ (by rw [log_sum_prod_exists_lem, (k P).2 u, q])⟩⟩
  have := matrix_linear_eq_lem_8906 (η := 1) (r := ad D.L ℂ z) (r' := mvpolyPolyMvpolyDef_106 ℂ (ad D.L ℚ x')) (by simp) mvpoly_poly_coeff_le_lem_92.id (mvpoly_poly_coeff_le_lem_92.polynomialRingsDef_124 (matrix_linear_mem_lem_1954 _)) (by
    rw [matrix_linear_mem_lem_1034]; exact mvpoly_poly_coeff_le_lem_92.polynomialRingsDef_124 (matrix_linear_mem_lem_1954 _)) (by rw [one_mul, mul_one, log_sum_prod_exists_lem]) P
  rwa [one_mul, mul_one, aeval_algHom_apply, ← (k P).1 u] at this
theorem matrix_linear_prop_lem_240 (K : Type) [CommRing K] [Algebra ℚ K] {α r x x'} (h : ConvexMeasureGenNs π α x r x') :
    ConvexMeasureGenNs (mvpolyPolyMvpolyDef_106 K π) α x (mvpolyPolyMvpolyDef_106 K r) (algebraMap ℚ K ∘ x') := fun P =>
  ⟨fun u => by rw [← matrix_linear_mem_lem_1034, aeval_algHom_apply, ← map_mul, ← (h P).1 u], fun u => by
    rw [← matrix_linear_mem_lem_1034, aeval_algHom_apply, ← map_mul, ← map_mul, (h P).2 u]⟩

end PureShimura.MatrixLinearNs826.MatrixLinearNs1556
