import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearIff
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExistsPart4
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
section
variable {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : CoreArithmeticNs1920 n R}
end
section
variable {p : ℕ} {e : Loc p} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l} {b h h' : CoreArithmeticNs1920 e.s.N e.K}
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
omit [Fact p.Prime] in
theorem core_arithmetic_eq_lem_6086 (good : IsCoreArithmeticExistsPred476) (grp : IsPrimeCoprimeAbsExistsPred2) (red : IsCoreArithmeticExistsPred260) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred36) (core_arithmetic_eq_lem_4600 : IsCoreArithmeticExistsPred286) (matrix_linear_eq_lem_10600 : IsCoreArithmeticExistsPred352) (core_arithmetic_eq_lem_9948 : IsCoreArithmeticExistsPred380) (abs_eq_lem_1284 : IsCoreArithmeticExistsPred322) : IsArtinGaloisExistsPred440 :=
    fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨cG, hG, good⟩ := good g.toPolynomialRingsNs1658
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, core_arithmetic_eq_lem_1400⟩ := core_arithmetic_eq_lem_1400 D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, core_arithmetic_eq_lem_4600⟩ := core_arithmetic_eq_lem_4600 D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, -, matrix_linear_eq_lem_10600⟩ := matrix_linear_eq_lem_10600 D C g IsCoreArithmeticExistsPred526
  obtain ⟨polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_9948⟩ := core_arithmetic_eq_lem_9948 D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_prop_lem_1382, -, abs_eq_lem_1284⟩ := abs_eq_lem_1284 D C g IsCoreArithmeticExistsPred526
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ : ∃ linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_476 = c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + cG + 3 := ⟨_, rfl⟩
  have := PureShimuraBounds.Y.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 core_arithmetic_exists_lem_758.le
  have hk : 0 < cG * linear_recurrence_eq_lem_476 := Nat.mul_pos hG (by omega)
  have le : linear_recurrence_eq_lem_476 ≤ cG * (cG * linear_recurrence_eq_lem_476) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * linear_recurrence_eq_lem_476), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y core_arithmetic_prop_lem_288 Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, h_zmod_eq_hyp_30, val_lt_lem_128, _⟩ coreArithmeticDef_2134 t1 t2 hB => ?_⟩
  have mvpoly_poly_det_exists_lem_2 := artin_galois_le_lem_1790 (p := p) (c := cG) hk
  generalize cG * (cG * linear_recurrence_eq_lem_476) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, matrix_linear_le_lem_238⟩ := red p e eg (by omega)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := core_arithmetic_eq_lem_1400 p e eg (by omega)
  replace core_arithmetic_eq_lem_4600 := core_arithmetic_eq_lem_4600 p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, linear_recurrence_eq_lem_96, f1, f2, linear_recurrence_eq_lem_228⟩, tendstoDef_4, convexMeasureDef_860⟩ := good p e.toLoc (congrArg CoreArithmeticNs3436.toPolynomialRingsNs1658 eg) (by omega) Λ b ϱ B coreArithmeticDef_2134 t1 t2 hB
  have hb : b ∈ MatrixLinearNs1452.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := coreArithmeticDef_2134
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (tensor_liouville_le_lem_202 le_rfl le_top a) (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 _ trivial trivial))) (tensor_liouville_le_lem_202 le_rfl le_top a')
  obtain ⟨Q, y⟩ := core_arithmetic_prop_lem_288.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨tensor_liouville_le_lem_202 le_top le_rfl a, k, tensor_liouville_le_lem_202 le_top le_rfl c, k', tensor_liouville_le_lem_202 le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (MatrixLinearNs1452.matrix_linear_mem_lem_2114 (e.IsCoreArithmeticEqPred2 (by omega)) (polynomial_rings_mem_lem_516 σ hW).1 i k))
  obtain ⟨h'', mvpolyPolyMvpolyDef_106, s1⟩ := core_arithmetic_prop_lem_288.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, core_arithmetic_exists_lem_766, mvpolyPolyDef_862⟩ := core_arithmetic_exists_lem_396 (abs_eq_lem_626 hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := matrix_linear_eq_lem_10600 p e eg (by omega) Λ Q h'' b h mvpolyPolyMvpolyDef_106 (s1.symm.trans s2) hΛ ⟨k, core_arithmetic_exists_lem_766, mvpolyPolyDef_862⟩
  obtain ⟨w, hw, convexMeasureDef_860⟩ := convexMeasureDef_860 (c * (B + 1))
  obtain ⟨z, mvpolyPolyDef_976, combinatoricsGraphDef_40, abelianHeightsDef_16⟩ := convexMeasureDef_860 _ hΛ s2 ⟨k, tensor_liouville_le_lem_202 le_top le_rfl core_arithmetic_exists_lem_766, mvpolyPolyDef_862⟩
  have matrixLinearDef_936 : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', h_norm_le_hyp_170, euclid_norm_eq_lem_8, on, fg⟩ := core_arithmetic_eq_lem_9948 p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) mvpolyPolyDef_976 (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ matrixLinearDef_936.ne', Real.rpow_neg_one]; exact combinatoricsGraphDef_40 i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ matrixLinearDef_936]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ matrixLinearDef_936]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have h_eq_hyp_2470 := core_arithmetic_mem_lem_664 σ t1.1
  have complexAnalyticDef_138 := core_arithmetic_mem_lem_664 σ on.2.2.2.2.1
  have h_matrix_eq_hyp_8 := ((core_arithmetic_mem_lem_664 σ hΛ).map e.K.subtype.mapMatrix).mul (log_exp_card_eq_lem_10 mvpolyPolyDef_976)
  have artinGaloisDef_144 : CoreArithmeticNs3316 e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((CoreArithmeticNs3316.convexMeasureDef_16 (h_eq_hyp_2470.mul (core_arithmetic_mem_lem_664 σ hw.1)) h_matrix_eq_hyp_8 (by rw [← Matrix.mul_assoc]; exact abelianHeightsDef_16)).trans (CoreArithmeticNs3316.convexMeasureDef_16 complexAnalyticDef_138 h_matrix_eq_hyp_8 fg).symm).trans
      ⟨complexAnalyticDef_138, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have PolynomialRingsNs1186 : ∀ η ∈ e.IsAbsExistsPred234, ∀ c x h, ArtinGaloisNs1958 (Z.core_arithmetic_eq_lem_134 η) c x h → CoreArithmeticNs3316 e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (matrix_linear_le_lem_238 _ _ _ _ az).2.2.2.2 η m c x h a
    CoreArithmeticNs3316.trans ⟨isUnit_of_mul_isUnit_left (d ▸ artinGaloisDef_144.u), k, core_arithmetic_mem_lem_664 σ a, b, d⟩ artinGaloisDef_144.symm
  have h_step_hyp_34544 : ∀ n : ℕ, γ ^ n ∈ e.IsAbsExistsPred234 ∧ γ ^ n ∈ matrix_linear_exists_lem_1216 D p 3 := fun n => by
    have : γ ^ n ∈ matrix_linear_exists_lem_1216 D p 3 := Nat.rec (pow_zero γ ▸ K.core_arithmetic_mem_lem_1244) (fun n ih => pow_succ γ n ▸ K.matrix_mem_lem_130 ih h_zmod_eq_hyp_30) n
    exact ⟨matrix_mem_lem_252 this, this⟩
  have it : ∀ n : ℕ, ∃ Q', CoreArithmeticNs3204 (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.core_arithmetic_eq_lem_134 (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := mvpolyPolyMvpolyDef_106
      exact ⟨Q, matrix_eq_zero_lem_246 a, by rw [pow_zero, core_arithmetic_eq_lem_14808]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have linear_recurrence_eq_lem_486 := core_arithmetic_eq_lem_4600 1
      rw [pow_one] at linear_recurrence_eq_lem_486
      obtain ⟨Q'', a3⟩ := (linear_recurrence_eq_lem_486 Q').1 _ _ _ a2
      refine ⟨Q'', ((core_arithmetic_eq_lem_4600 n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← core_arithmetic_eq_lem_19172]
      exact core_arithmetic_prop_lem_288.val_lt_lem_128 _ _ _ _ _ _ a' (((linear_recurrence_eq_lem_486 P).2 _ val_lt_lem_128).2.1 _ (h_step_hyp_34544 n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨h_norm_le_hyp_170, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, artinGaloisDef_144.u, L.MatrixLinearNs2814.mul ((core_arithmetic_exists_lem_1322 σ ℂ).matrix_linear_prop_lem_1686 on.2.2.2.2.1).2 (artin_galois_eq_lem_9362 Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp norm_abs_exists_lem_4 => ?_, Nat.mul_pos linear_recurrence_eq_lem_96 hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans mvpoly_poly_det_exists_lem_2, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le matrixLinearDef_936 (Nat.cast_le.2 (by omega)))
  · have h1 := core_arithmetic_prop_lem_288.uniq _ _ _ _ _ _ _ (core_arithmetic_prop_lem_288.hk _ _ _ _ η pp.1.1 y) (core_arithmetic_prop_lem_288.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j norm_abs_exists_lem_4 (core_arithmetic_lt_lem_234 h_eq_hyp_2470 norm_abs_exists_lem_4 pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ euclid_norm_eq_lem_8).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ euclid_norm_eq_lem_8).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (matrix_linear_le_lem_238 _ _ _ _ az).1 η pp.1.1
    have h3 := (core_arithmetic_eq_lem_15084 (μ := e.μ) σ hw norm_abs_exists_lem_4.2 (RingHom.id ℂ)).left h_eq_hyp_2470
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (matrix_det_eq_zero_lem_8 h_eq_hyp_2470).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((PolynomialRingsNs1186 η pp.1.1 _ _ _ a').trans h3).trans (artinGaloisDef_144.left ((core_arithmetic_mem_lem_664 σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.matrix_linear_exists_lem j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have witt_subspace_eq_lem_2272 := linear_recurrence_eq_lem_228.abs_le_lem_10 (cG * i)
    have matrix_linear_le_lem_2088 := core_arithmetic_mem_lem_780 h_eq_hyp_2470 tendstoDef_4 (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at matrix_linear_le_lem_2088
    rw [← mul_assoc] at witt_subspace_eq_lem_2272
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := core_arithmetic_prop_lem_288.uniq _ _ _ _ _ _ _ (core_arithmetic_prop_lem_288.hk _ _ _ _ _ (h_step_hyp_34544 n).1 y) a' ((n1 _ _ (polynomial_rings_not_lem_24 _ _ _ m0).1).2.2.1 _ (h_step_hyp_34544 n).1) witt_subspace_eq_lem_2272
    obtain ⟨Z', matrix_linear_mem_lem_1776⟩ := (core_arithmetic_eq_lem_4600 n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ euclid_norm_eq_lem_8).2.2.1 _ (h_step_hyp_34544 n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((core_arithmetic_eq_lem_4600 n Q).2 _ a).1 _ _ matrix_linear_mem_lem_1776).2.2 euclid_norm_eq_lem_8))
    obtain ⟨c', x', h', a1⟩ := (matrix_linear_le_lem_238 _ _ _ _ az).1 _ (h_step_hyp_34544 n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, IsSubmoduleAbsExistsPred58, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := matrix_linear_mem_lem_1776
    have h3 := (core_arithmetic_eq_lem_15084 (μ := e.μ) σ hw matrix_linear_le_lem_2088 (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left h_eq_hyp_2470
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (matrix_det_eq_zero_lem_8 h_eq_hyp_2470).1, Matrix.one_mul] at h3
    have h5 := ((PolynomialRingsNs1186 1 gi.1 _ _ _ (by rw [core_arithmetic_eq_lem_14808]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((PolynomialRingsNs1186 _ (h_step_hyp_34544 n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have core_arithmetic_ne_zero_lem_70 : 3 < p := by omega
    obtain ⟨u'', IsMatrixCardIffPred, h_step_hyp_52940⟩ := abs_eq_lem_1284 p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := matrix_eq_of_prime_lem_26 hp.out core_arithmetic_ne_zero_lem_70 fun M l => norm_le_lem_270.2 fun q =>
      (norm_le_lem_270.1 (IsSubmoduleAbsExistsPred58 M l.1 l.2.2) q).symm.trans (norm_le_lem_270.1 (h_step_hyp_52940 M l.1 l.2.2) q)
    have matrix_linear_eq_lem_8308 : matrix_linear_prop_lem_860 p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [matrix_eq_lem_1392, Matrix.mul_assoc, ← show Z'.a = matrix_linear_prop_lem_860 p α₂ * (u' * Z.a) from e2, matrix_linear_eq_lem_662, ← Matrix.mul_assoc, K.core_arithmetic_eq_lem_19636 k₁, Matrix.one_mul]
      rfl
    have val_eq_lem_462 := K.matrix_mem_lem_130 IsMatrixCardIffPred h_norm_le_hyp_170
    obtain ⟨γ₀, convexMeasureDef_642, core_arithmetic_eq_lem_18972⟩ := K.artin_galois_le_lem_2804 (K.complex_analytic_prop_lem_10 (K.core_arithmetic_eq_lem_25606 k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.matrix_linear_eq_lem_12938 core_arithmetic_ne_zero_lem_70) (by
      rw [← Matrix.mul_one (matrix_linear_prop_lem_860 p _), ← K.core_arithmetic_mem_lem_406 core_arithmetic_ne_zero_lem_70 val_eq_lem_462.1, ← Matrix.mul_assoc, matrix_linear_eq_lem_8308]
      exact K.matrix_mem_lem_130 (K.matrix_mem_lem_130 h_norm_le_hyp_170 (h_step_hyp_34544 n).2) (K.coprime_exists_lem_14 core_arithmetic_ne_zero_lem_70 val_eq_lem_462))
    have h_eq_hyp_5750 : Z.y = arithmeticAction γ₀ y' := by
      rw [← K.core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_18972, core_arithmetic_eq_lem_9512, ← show Z'.y = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α₂ y' from e1, matrix_linear_eq_lem_9940, ← core_arithmetic_eq_lem_9512, K.core_arithmetic_eq_lem_21856 k₁, matrix_linear_ne_zero_lem_240]
      rfl
    refine ⟨fun N => γ₀.1 * u N, matrix_linear_prop_lem_860 p (submoduleDef_162 γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, convexMeasureDef_642, h_eq_hyp_5750, fun _ _ i j => by simp⟩), fun M a a' => norm_le_lem_270.2 fun q => ?_,
      by rw [← core_arithmetic_eq_lem_18972, Matrix.mul_assoc, matrix_linear_eq_lem_8308]⟩
    rw [show CoreArithmeticNs3762.matrixMatrixDef_106 (γ₀.1 * u M) = submoduleDef_162 γ₀ * CoreArithmeticNs3762.matrixMatrixDef_106 (u M) from matrix_eq_lem_1324 _ _, matrix_eq_lem_1392]
    exact (core_arithmetic_le_lem_1774 (norm_nonneg _)).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 (IsSubmoduleAbsExistsPred58 M a a') q) (norm_nonneg _) (K.core_arithmetic_mem_lem_976 _) IsSubmoduleAbsExistsPred58.int
end PureShimura.CoreArithmeticNs1734
