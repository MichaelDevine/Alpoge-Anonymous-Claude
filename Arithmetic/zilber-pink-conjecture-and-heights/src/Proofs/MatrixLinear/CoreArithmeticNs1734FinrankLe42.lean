import Proofs.MatrixLinear.CoreArithmeticNs1734MatrixLt160

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280 PureShimura.L
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F]
theorem finrank_le_lem_42 (x : IsPolynomialRingsEqPred490 n F) : x ∈ convexMeasureDef_686 F (⊤ : MatrixLinearNs1520 n) := matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial
theorem finrank_le_lem_90 (U : MatrixLinearNs1520 n) : Module.finrank F (convexMeasureDef_686 F U) ≤ Module.finrank ℚ U := by
  let b := Module.finBasis ℚ U
  refine (Submodule.finrank_mono (t := Submodule.span F (Set.range fun i => artinGaloisDef_34 F (b i).1)) (Submodule.span_le.2 ?_)).trans
    ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  rintro _ ⟨x, m, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨fun i => b.repr ⟨x, m⟩ i, funext fun j => ?_⟩
  have := congrArg (fun z : U => ((z.1 j : ℚ) : F)) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem matrix_linear_mem_lem_582 {U : MatrixLinearNs1520 n} {α : CoreArithmeticNs1920 n ℚ} (h : ∀ x, ∃ a ∈ U, ∃ z, x = a + α *ᵥ z) (x : IsPolynomialRingsEqPred490 n F) :
    x ∈ convexMeasureDef_686 F U ⊔ LinearMap.range (α.map Rat.cast : CoreArithmeticNs1920 n F).mulVecLin :=
  one_mulVec x ▸ submodule_mem_lem_36 1 (fun x _ => by
    obtain ⟨a, m, z, rfl⟩ := h x
    exact Submodule.mem_sup.2 ⟨_, submodule_mem_lem_30 m, _, ⟨artinGaloisDef_34 F z, matrix_linear_eq_lem_9230 α z⟩, funext fun i => by simp [artinGaloisDef_34]⟩) x (finrank_le_lem_42 x)
theorem matrix_linear_eq_zero_lem_276 {Lt : MatrixMatrixSumStruct n} {U : MatrixLinearNs1520 n} (h : ∀ a ∈ U, ∀ b ∈ U, ad Lt ℚ a *ᵥ b = 0) : ∀ a ∈ convexMeasureDef_686 F U, ∀ b ∈ convexMeasureDef_686 F U, ad Lt F a *ᵥ b = 0 :=
  fun a m => submodule_mem_lem_36 (W := ⊥) _ fun b m' => show _ = 0 by
    rw [matrix_eq_lem_1910, show ad Lt F (artinGaloisDef_34 F b) *ᵥ a = 0 from submodule_mem_lem_36 (W := ⊥) _ (fun x k => show _ = 0 by
      rw [matrix_eq_lem_1722, matrix_linear_eq_lem_9230, h b m' x k, matrix_linear_eq_zero_lem_1692]) a m, neg_zero]
theorem MatrixLinearNs956.val_lt_lem_128 {Lt : MatrixMatrixSumStruct n} {g a a' : CoreArithmeticNs1920 n F} (h : MatrixLinearNs956 Lt g) (m : MatrixLinearNs2814 Lt a) (e : a * a' = 1) : MatrixLinearNs956 Lt (a * g * a') := by
  rw [MatrixLinearNs956, Matrix.map_mul, Matrix.map_mul]
  exact (CombinatoricsGraphNs408.abs_exists_lem_162 h).2.2 _ _ (artin_galois_eq_lem_9362 m _) (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)])
theorem matrix_linear_exists_lem_726 {l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} (σ : MatrixLinearNs1452.Std H) {t : CoreArithmeticNs1920 n F} (h : t ∈ MatrixLinearNs1452.T H ⊤) {i} (hi : H.wt i ≠ 0) (e : t i i = 1) :
    ∃ j, t j j = 1 ∧ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ≠ 0 := by
  obtain ⟨j, o⟩ := MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_3368 σ i
  obtain ⟨m, ν, c⟩ := σ.artin_galois_exists_lem_268 hi o
  obtain ⟨a, k⟩ := MatrixLinearNs1452.MatrixLinearNs2.mid c
  obtain ⟨u, -, rfl⟩ := MatrixLinearNs1452.MatrixLinearNs2.coeff_iff_lem_50.1 h
  refine ⟨j, ?_, fun z => k (by simpa [MatrixLinearNs1452.deriv_coeff_nat_deg_eq_lem_10] using congrFun z a)⟩
  have := congrArg Units.val (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_9764 u (H.wt i) (H.wt j))
  simp only [MatrixLinearNs1452.MatrixLinearNs2.artin_galois_eq_lem_1714, diagonal_apply_eq] at e ⊢
  rw [o, MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_5506, Units.val_mul, e, one_mul] at this
  exact this.symm
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
theorem ArtinGaloisNs1958.sum_eq_lem_6 {P : ArtinGaloisNs1088 e} {c x h} (a : ArtinGaloisNs1958 P c x h) (u : Lie.MatrixLinearNs34 e.H.L h) (z z') :
    P.E *ᵥ ad D.L ℂ z *ᵥ z' = ad e.H.L ℂ (P.E *ᵥ z) *ᵥ P.E *ᵥ z' := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, -, -, matrix_linear_eq_lem_9940⟩, -, E₀, on, matrix_linear_eq_lem_662⟩ := a
  have f := (c.fr _ _ _ on).2.1.2.1
  rw [← e.hH.2.1] at f
  simp only [← matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, ← mulVec_mulVec]
  rw [← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 u.2, show CoreArithmeticNs3762.coeff_deg_sum_mem_lem α *ᵥ ad D.L ℂ z *ᵥ z' = _ from MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (artin_galois_eq_lem_9362 k.2.1.1 (Rat.castHom ℂ)) z z', mulVec_mulVec _ E₀, f,
    ← mulVec_mulVec]
  rfl

omit [Fact p.Prime] in
theorem polynomial_rings_eq_lem_4332 (sum_eq_lem_2258 : IsCoprimeMemPred4) (matrix_linear_eq_of_det_lem : IsFinrankNatDegExistsPred4) (matrix_linear_eq_zero_of_matrix_det_lem_8 : IsMatrixLinearIffPred126) (artin_galois_eq_zero_of_matrix_lem_8 : IsMatrixLinearNeZeroPred14) : IsPolynomialRingsExistsPred454 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c2, -, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g IsCoreArithmeticExistsPred526
  refine ⟨c2 + 3, by omega, fun p _ e eg hc Z c x h η j q a1 a2 h_norm_le_hyp_56 mvpolyPolyDef_950 ⟨d, cd, α, hk, e1, e2, matrix_linear_eq_lem_9940⟩ polynomial_rings_eq_lem_3886 => ?_⟩
  obtain ⟨h_mem_hyp_2600, core_arithmetic_eq_lem_20892⟩ := sum_eq_lem_2258 p e eg (by omega)
  have core_arithmetic_ne_zero_lem_70 : 3 < p := by omega
  have zmodZmodDef_140 := a1.2.1.2
  have matrix_linear_mem_lem_1776 := K.core_arithmetic_mem_lem_406 core_arithmetic_ne_zero_lem_70 zmodZmodDef_140
  have matrix_linear_ne_zero_lem_38 := K.core_arithmetic_mem_lem_1310 core_arithmetic_ne_zero_lem_70 zmodZmodDef_140
  have artinGaloisDef_324 : ∀ g ∈ e.IsAbsExistsPred234, ∀ q, MatrixLinearNs956 D.L (polynomial_rings_prop_lem_284 q (val_lt_lem_128 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 g)) := fun g m q => by
    rw [show val_lt_lem_128 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 g = _ * _ * _ from rfl, map_mul, map_mul]
    exact (h_mem_hyp_2600 g m q).val_lt_lem_128 (core_arithmetic_eq_lem_16864 (core_arithmetic_eq_lem_20892 _ zmodZmodDef_140).1 q).2 (by rw [← map_mul, matrix_linear_mem_lem_1776, map_one])
  have f1 : matrix_linear_prop_lem_860 p α⁻¹ * Z.a = Z.a * η := (congrArg (matrix_linear_prop_lem_860 p α⁻¹ * ·) e2).trans (by
    rw [← Matrix.mul_assoc, K.core_arithmetic_eq_lem_19636 hk, Matrix.one_mul]; rfl)
  have f2 : e.C j * Z.E = Z.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α⁻¹ := by
    rw [← Matrix.mul_one (e.C j * Z.E), ← matrix_mem_lem_142, ← K.core_arithmetic_eq_lem_13728 hk, matrix_eq_lem_2252, ← Matrix.mul_assoc]
    exact congrArg (fun E : ArtinGaloisNs1316 e => E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α⁻¹) matrix_linear_eq_lem_9940
  have linear_recurrence_eq_lem_228 : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α⁻¹ Z.y = Z.y := (congrArg (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α⁻¹) e1).trans (by rw [← core_arithmetic_eq_lem_9512, K.core_arithmetic_eq_lem_21856 hk, matrix_linear_ne_zero_lem_240]; rfl)
  have hδ := K.core_arithmetic_eq_lem_25606 hk
  generalize α⁻¹ = δ at f1 f2 linear_recurrence_eq_lem_228 hδ
  have linear_recurrence_eq_lem_836 : matrix_linear_prop_lem_860 p δ = val_lt_lem_128 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 η := matrix_eq_lem_1112 matrix_linear_mem_lem_1776 f1
  obtain ⟨_, hy, -⟩ := a1.2.1.1
  obtain ⟨𝔱, mt, scheme_eq_lem_284⟩ := matrix_linear_eq_zero_of_matrix_det_lem_8 D _ hy d δ ℚ_[q.1.1] hδ linear_recurrence_eq_lem_228 (linear_recurrence_eq_lem_836 ▸ artinGaloisDef_324 η h_norm_le_hyp_56 q : MatrixLinearNs956 D.L (polynomial_rings_prop_lem_284 q (matrix_linear_prop_lem_860 p δ))) fun m m0 a b k k' => by
    have t : ∀ a, δ ^ m *ᵥ a = a → polynomial_rings_prop_lem_284 q (η ^ m) *ᵥ polynomial_rings_prop_lem_284 q Z.a⁻¹ *ᵥ artinGaloisDef_34 _ a = polynomial_rings_prop_lem_284 q Z.a⁻¹ *ᵥ artinGaloisDef_34 _ a := fun a k => by
      rw [mulVec_mulVec, ← map_mul, show η ^ m * Z.a⁻¹ = Z.a⁻¹ * matrix_linear_prop_lem_860 p (δ ^ m) by
        rw [matrix_eq_lem_2774, linear_recurrence_eq_lem_836, ← map_pow, show val_lt_lem_128 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 _ = _ * _ * _ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_linear_ne_zero_lem_38, Matrix.one_mul],
        map_mul, ← mulVec_mulVec, show polynomial_rings_prop_lem_284 q (matrix_linear_prop_lem_860 p (δ ^ m)) *ᵥ artinGaloisDef_34 _ a = _ from matrix_linear_eq_lem_9230 _ a, k]
    have u := core_arithmetic_eq_lem_16864 (core_arithmetic_eq_lem_20892 _ (K.core_arithmetic_mem_lem_938 core_arithmetic_ne_zero_lem_70 zmodZmodDef_140).2).1 q
    have := polynomial_rings_eq_lem_3886 m m0 _ _ (t a k) (t b k')
    rw [← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 u.2, ← mulVec_zero (polynomial_rings_prop_lem_284 q Z.a⁻¹), (mulVec_injective_iff_isUnit.2 u.1).eq_iff, matrix_eq_lem_1722, matrix_linear_eq_lem_9230, ← matrix_linear_eq_zero_lem_1692] at this
    exact matrix_linear_eq_zero_lem_578 this
  have linear_recurrence_eq_lem_360 := scheme_eq_lem_284 1 one_pos
  rw [pow_one] at linear_recurrence_eq_lem_360
  have i0 : LinearRecurrenceNs20 D 𝔱 δ := ⟨hδ.2.1, (artin_galois_eq_lem_7850 hδ).2.1, fun a m => (linear_recurrence_eq_lem_360.1 a).2 m⟩
  refine ⟨𝔱, δ, d, mt, i0, cd, hδ, f1, f2, fun a => (linear_recurrence_eq_lem_360.1 a).1, ?_, fun g m k a m' => ?_, fun ϱ t1 t2 => ?_⟩
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank (convexMeasureDef_686 ℚ_[q.1.1] 𝔱)
      (LinearMap.range ((δ - 1).map Rat.cast : CoreArithmeticNs1920 D.n ℚ_[q.1.1]).mulVecLin)
    rw [show _ ⊔ _ = ⊤ from eq_top_iff.2 fun x _ => matrix_linear_mem_lem_582 linear_recurrence_eq_lem_360.2 x, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : (polynomial_rings_prop_lem_284 q (matrix_linear_prop_lem_860 p (δ - 1))).rank ≤ (polynomial_rings_prop_lem_284 q (η - 1)).rank := by
      rw [matrix_eq_lem_1244, convex_measure_eq_lem_3208, linear_recurrence_eq_lem_836, matrix_linear_eq_lem_10184, show val_lt_lem_128 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 _ = _ * _ * _ from rfl, map_mul, map_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    exact h1.trans ((Nat.add_le_add (finrank_le_lem_90 𝔱) h2).trans_eq (add_comm _ _))
  · rw [mulVec_mulVec]
    exact combinatorics_graph_iff_lem_428.2 fun q' => (matrix_linear_eq_of_det_lem D 𝔱 _ mt).1 δ i0 (fun m m0 a => ((scheme_eq_lem_284 m m0).1 a).1) _ _ (artinGaloisDef_324 g m q')
      (Commute.map (linear_recurrence_eq_lem_836 ▸ Commute.map k (val_lt_lem_128 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38) : Commute _ (matrix_linear_prop_lem_860 p δ)) (polynomial_rings_prop_lem_284 q')) a m'
  · have σ := e.hH.1
    obtain ⟨h_lt_hyp_412, h_step_hyp_5858, h_step_hyp_27944⟩ := polynomial_rings_mem_lem_516 σ t1.1
    have mvpoly_poly_eq_lem_1152 : ∀ i, e.H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → (ϱ⁻¹ * e.C j * ϱ) i i ^ m ≠ 1 := fun i hi m m0 k => by
      obtain ⟨s, hs⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 t2.2
      have h1 : ∀ m : ℕ, diagonal (s ^ m) * (ϱ⁻¹ * Z.E) = ϱ⁻¹ * Z.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem (δ ^ m) := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, matrix_mem_lem_142, Matrix.mul_one]; exact Matrix.one_mul _
        | succ m ih => rw [← diagonal_pow, pow_succ, diagonal_pow, Matrix.mul_assoc, ← hs, Matrix.mul_assoc _ ϱ, ← Matrix.mul_assoc ϱ,
            h_step_hyp_5858, Matrix.one_mul, Matrix.mul_assoc ϱ⁻¹, f2, ← Matrix.mul_assoc ϱ⁻¹, ← Matrix.mul_assoc, ih, pow_succ, matrix_eq_lem_2252,
            Matrix.mul_assoc]
      have h2 : ∀ i, (s ^ m) i = 1 → ∃ a ∈ convexMeasureDef_686 ℂ 𝔱, ϱ⁻¹ *ᵥ Z.E *ᵥ a = Pi.single i 1 := fun i k => by
        obtain ⟨y, hy⟩ := a1.surj_eq_lem a2.1 (ϱ *ᵥ Pi.single i 1)
        obtain ⟨a, m1, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (matrix_linear_mem_lem_582 (scheme_eq_lem_284 m m0).2 y)
        have h3 : CoreArithmeticNs3762.coeff_deg_sum_mem_lem (δ ^ m) *ᵥ a - a = 0 := by
          have := submodule_mem_lem_36 (W := ⊥) (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (δ ^ m) - 1) (fun x k => show _ = 0 by
            rw [sub_mulVec, one_mulVec, matrix_linear_eq_lem_9230, ((scheme_eq_lem_284 m m0).1 x).2 k, sub_self]) a m1
          rwa [sub_mulVec, one_mulVec] at this
        have h4 : ∀ x l, (ϱ⁻¹ *ᵥ Z.E *ᵥ (CoreArithmeticNs3762.coeff_deg_sum_mem_lem (δ ^ m) *ᵥ x - x)) l = ((s ^ m) l - 1) * (ϱ⁻¹ *ᵥ Z.E *ᵥ x) l := fun x l => by
          rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← h1, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec_mulVec _ ϱ⁻¹,
            sub_one_mul]
        refine ⟨a, m1, funext fun l => ?_⟩
        have h5 := congrFun (congrArg (ϱ⁻¹ *ᵥ ·) hy) l
        have core_arithmetic_eq_lem_23628 := h4 a l
        simp only [mulVec_add, mulVecLin_apply, Pi.add_apply] at h5
        rw [show ((δ ^ m - 1).map Rat.cast : CoreArithmeticNs1920 D.n ℂ) = CoreArithmeticNs3762.coeff_deg_sum_mem_lem (δ ^ m) - CoreArithmeticNs3762.coeff_deg_sum_mem_lem 1 from map_sub (Rat.castHom ℂ).mapMatrix _ _, matrix_mem_lem_142,
          sub_mulVec, one_mulVec, h4, mulVec_mulVec _ ϱ⁻¹ ϱ, h_step_hyp_27944, one_mulVec] at h5
        rw [h3, mulVec_zero, mulVec_zero, Pi.zero_apply, zero_eq_mul] at core_arithmetic_eq_lem_23628
        by_cases o : (s ^ m) l - 1 = 0
        · rwa [o, zero_mul, add_zero] at h5
        · rw [core_arithmetic_eq_lem_23628.resolve_left o, Pi.single_eq_of_ne fun f => o (by rw [f, k, sub_self])]
      rw [hs, diagonal_apply_eq] at k
      obtain ⟨i', k', matrix_linear_le_of_matrix_lem_2⟩ := matrix_linear_exists_lem_726 σ (pow_mem t2.2 m) hi (by rwa [hs, diagonal_pow, diagonal_apply_eq])
      rw [hs, diagonal_pow, diagonal_apply_eq] at k'
      obtain ⟨a, m1, h3⟩ := h2 i k
      obtain ⟨b, log_sum_prod_exists_lem, h4⟩ := h2 i' k'
      refine matrix_linear_le_of_matrix_lem_2 ?_
      rw [← h3, ← h4, ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 ((core_arithmetic_exists_lem_1322 σ ℂ).matrix_linear_prop_lem_1686 h_lt_hyp_412).2, ← a1.sum_eq_lem_6 a2, matrix_linear_eq_zero_lem_276 (fun a m b m' => (mt.2 b).1 m' a m) a m1 b log_sum_prod_exists_lem,
        mulVec_zero, mulVec_zero]
    exact ⟨fun i hi f => mvpoly_poly_eq_lem_1152 i hi 1 one_pos ((pow_one _).trans f), fun j' m s k => ⟨s, artin_galois_eq_zero_of_matrix_lem_8 _ _ _ σ ℂ _ t2.2 mvpoly_poly_eq_lem_1152 _ (mul_mem (mul_mem h_lt_hyp_412
      (core_arithmetic_mem_lem_442 two_ne_zero.isUnit e.K.subtype (fun _ _ => Subring.mem_top _) m)) t1.1)
      (Commute.map k ((val_lt_lem_128 h_step_hyp_27944 h_step_hyp_5858).comp e.K.subtype.mapMatrix))⟩⟩

end PureShimura.CoreArithmeticNs1734
