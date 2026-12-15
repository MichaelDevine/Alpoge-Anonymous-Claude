import Proofs.ArtinGalois.XMatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticInjNsArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.X
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs NumberField
open CoreArithmeticNs3762 (ArtinGaloisNs3002 Eqv matrixMatrixDef_106 coeff_deg_sum_mem_lem)
open ConvexMeasureNs108 (CoreArithmeticNs112 artin_galois_eq_lem_5362)
variable {r m : ℕ} (K : CoreArithmeticNs2402) [FiniteDimensional ℚ K]

theorem tensor_liouville_le_lem_2 (p : r.Prime) (z : 0 < m) : ∃ (F : Type) (_ : Finite F) (c : ℂ → F), ∀ x ∈ K, ∀ y ∈ K, x ∈ CoreArithmeticNs112 ℂ r → y ∈ CoreArithmeticNs112 ℂ r → c x = c y →
    (x - y) / m ∈ CoreArithmeticNs112 ℂ r := by
  haveI : NumberField K := {}
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  choose! t h using fun x (a : x ∈ K ∧ x ∈ CoreArithmeticNs112 ℂ r) => show ∃ t : 𝓞 K, (x - (t : K)) / m ∈ CoreArithmeticNs112 ℂ r by
    obtain ⟨a, k, b⟩ := a
    obtain ⟨e, s, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.ne' r p.one_lt.ne'
    obtain ⟨u, v, w⟩ := (Nat.isCoprime_iff_coprime.2 (p.coprime_iff_not_dvd.2 q)).pow_left (m := k)
    refine ⟨⟨⟨_, mul_mem (intCast_mem K u) (mul_mem (pow_mem (natCast_mem K r) k) a)⟩, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom)
      Subtype.val_injective).1 ((isIntegral_intCast u).mul b)⟩, k + e, ?_⟩
    convert (isIntegral_intCast v).mul b using 1
    have w := congrArg (Int.cast : ℤ → ℂ) w
    rw [← mul_div_assoc, div_eq_iff m0]
    change _ * (x - u * (r ^ k * x)) = _
    simp at w ⊢
    linear_combination -r ^ (k + e) * x * w
  refine ⟨_, Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(m : 𝓞 K)}) (by simp [z.ne']), fun x => Ideal.Quotient.mk _ (t x),
    fun x a y b a' b' e => ?_⟩
  obtain ⟨s, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  have e := congrArg (fun t : 𝓞 K => ((t : K) : ℂ)) e
  convert add_mem (sub_mem (h x ⟨a, a'⟩) (h y ⟨b, b'⟩)) (show ((s : K) : ℂ) ∈ CoreArithmeticNs112 ℂ r from ⟨0, by
    simpa using map_isIntegral_int K.val s.isIntegral_coe⟩) using 1
  simp at e
  field_simp; linear_combination e
theorem linear_recurrence_le_lem : ∃ τ : (K →ₐ[ℚ] ℂ) → ℂ →+* ℂ, ∀ x ∈ K, (∀ ι, τ ι x = x) → ∃ q, Rat.castHom ℂ q = x := by
  haveI : NumberField K := {}
  choose τ h using fun ι : K →ₐ[ℚ] ℂ => MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_3544 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 K.toSubfield (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_1080 _ fun _ => MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 K) ι.toRingHom
  refine ⟨fun ι => τ ι, fun x a e => ⟨Algebra.trace ℚ K ⟨x, a⟩ / Fintype.card (K →ₐ[ℚ] ℂ), ?_⟩⟩
  rw [map_div₀, show Rat.castHom ℂ _ = _ from trace_eq_sum_embeddings ℂ, Finset.sum_congr rfl fun ι _ => show ι ⟨x, a⟩ = x from (h ι ⟨x, a⟩).symm.trans (e ι)]
  simp [Module.finrank_pos.ne']

theorem ext (convexMeasureDef_652 : IsPolySeparableInjExistsPred) (polynomial_rings_eq_lem_2330 : IsValExistsPred12) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) : IsMatrixExistsPred210 := by
  intro D c 𝔱 U D₁ h_step_hyp_8978 φ z r M f p q M0
  obtain ⟨K, d, _, d0, h⟩ := artin_galois_exists_of_prime_lem_16 f convexMeasureDef_652 polynomial_rings_eq_lem_2330 p q
  choose! g g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 using h
  obtain ⟨F, _, cl, hc⟩ := tensor_liouville_le_lem_2 K p (mul_pos M0 (mul_pos d0 d0))
  obtain ⟨τ, hτ⟩ := linear_recurrence_le_lem K
  obtain ⟨-, -, e, -, he⟩ := matrix_linear_iff_lem_120 D c 𝔱 f.one.2.1
  have i := fun α a => (det_abs_mem_lem (g1 α a)).2.1
  have st := matrix_linear_eq_lem_646 (W := core_arithmetic_le_lem U) fun v a x b => Submodule.subset_span ⟨_, f.one.2.2.1.1.2.1 x b v a, rfl⟩
  have mvpoly_poly_eq_lem_1152 := matrix_linear_eq_lem_646 (W := core_arithmetic_le_lem U) fun v a x b => Submodule.subset_span ⟨_, (matrix_eq_lem_1910 x v).symm ▸ neg_mem (f.one.2.2.2.1 v a x b), rfl⟩
  have artinGaloisDef_1108 := fun ι α a => mvpoly_poly_eq_lem_1102 (g1 α a) (τ ι) fun x m => by
    obtain ⟨x, rfl⟩ := IsMatrixLinearLePred72 f ▸ m
    exact IsMatrixLinearLePred72 f ▸ ⟨τ ι ∘ x, .trans (by simp [Function.comp_def]) (matrix_linear_eq_lem_120 (τ ι) (φ.map Int.cast) x)⟩
  let cs := fun α => (fun ι => (g α)⁻¹ * (g α).map (τ ι), fun i j => cl (d * g α i j))
  have fin : (cs '' {α | IsArtinGaloisExistsPred490 D₁ r 3 α}).Finite := ((Set.Finite.pi' fun _ => linear_recurrence_le_lem_82 (L := D.L) (W := PureShimura.core_arithmetic_le_lem U) e).prod Set.finite_univ).subset (by
    rintro _ ⟨α, a, rfl⟩
    refine ⟨fun ι => ?_, trivial⟩
    have m := mul_mem (det_abs_mem_lem (g1 α a)).2.2.1 (artinGaloisDef_1108 ι α a)
    have u : (g α)⁻¹ * (g α).map (τ ι) * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) := by
      have := congrArg (·.map (τ ι)) (g2 α a)
      simp only [Matrix.map_mul, map_map, Function.comp_def, map_intCast, map_ratCast] at this
      rw [Matrix.mul_assoc, this, ← g2 α a, nonsing_inv_mul_cancel_left _ _ (i α a)]
    dsimp only [cs]
    generalize (g α)⁻¹ * (g α).map (τ ι) = w at m u
    have u' : ∀ x ∈ PureShimura.core_arithmetic_le_lem U, w *ᵥ x = x := fun x m => by
      obtain ⟨x, rfl⟩ := IsMatrixLinearLePred72 f ▸ m
      exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) u)
    refine ⟨m, u', fun j => (he j).2 w (det_abs_mem_lem m).1 fun y k => ?_⟩
    obtain ⟨v, b⟩ := IsMatrixLinearLePred72 f ▸ linear_recurrence_iff_lem_2 m st y (mvpoly_poly_eq_lem_1152 y k)
    rw [← sub_eq_zero, ← b, matrix_linear_eq_zero_lem_210 D₁.mem (x := v) (mulVec_injective (funext fun x => eq_zero_of_mulVec_eq_zero
      (M := (Int.castRingHom ℂ).mapMatrix (φᴴ * φ)) (fun o => ?_) ?_ |>.trans (zero_mulVec x).symm)), map_zero]
    · obtain ⟨v, v0, o⟩ := exists_mulVec_eq_zero_iff.2 (Int.cast_eq_zero.1 ((RingHom.map_det _ _).trans o))
      exact v0 (f.mvpoly_poly_le_of_submodule_lem.2.1 (((conjTranspose_mul_self_mulVec_eq_zero φ v).1 o).trans (mulVec_zero _).symm))
    have k' : φ.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ PureShimura.core_arithmetic_le_lem U := IsMatrixLinearLePred72 f ▸ ⟨x, rfl⟩
    have := (det_abs_mem_lem m).1.matrix_linear_le_of_matrix_lem_2 y (φ.map Int.cast *ᵥ x)
    rw [u' _ k', u' _ ((matrix_eq_lem_1910 y _).symm ▸ neg_mem (mvpoly_poly_eq_lem_1152 y k _ k')), eq_comm, ← sub_eq_zero, ← sub_mulVec, ← matrix_linear_eq_lem_7996, ← b, mulVec_mulVec,
      mulVecLin_apply, ← sum_eq_lem_6 f, ← mulVec_mulVec] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← mulVec_mulVec, Int.coe_castRingHom, this, mulVec_zero])
  have key : ∀ s t, IsArtinGaloisExistsPred490 D₁ r 3 s → IsArtinGaloisExistsPred490 D₁ r 3 t → cs s = cs t → ∃ α : CoreArithmeticNs1920 D.n ℚ, α.map (Rat.castHom ℂ) = g s * (g t)⁻¹ ∧
      g s * (g t)⁻¹ ∈ ConvexMeasureNs108.MatrixLinearNs1282 D.L ℂ (D.cen U) r M ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s ∧
      (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ β, α * β = 1 → D.Hom D α := fun s t a b u => by
    obtain ⟨u, u'⟩ := Prod.ext_iff.1 u
    have m := mul_mem (g1 s a) (det_abs_mem_lem (g1 t b)).2.2.1
    choose α hα using fun x y => hτ _ (show (g s * (g t)⁻¹) x y ∈ K by simpa using mul_mem (coreArithmeticDef_2204 s a).1 (coreArithmeticDef_2204 t b).2 x y) fun ι => matrix_linear_eq_lem_166
      (show (g s * (g t)⁻¹).map (τ ι) = _ from ((isUnit_iff_isUnit_det _).2 (det_abs_mem_lem (artinGaloisDef_1108 ι t b)).2.1).mul_right_cancel (by
        rw [← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (i t b), mul_assoc, ← show _ * _ = (g t)⁻¹ * _ from congrFun u ι,
          mul_nonsing_inv_cancel_left _ _ (i s a)])) x y
    replace hα : (of α).map (Rat.castHom ℂ) = _ := Matrix.ext hα
    generalize of α = α at hα
    have w : α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s := map_injective (Rat.castHom ℂ).injective (by
      simp only [Matrix.map_mul, hα, map_map, Function.comp_def, map_intCast]
      erw [Matrix.mul_assoc, ← g2 t b, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (i t b), g2 s a]; rfl)
    have k := fun α a x y => mul_mem (natCast_mem K d) (show g α x y ∈ K by simpa using (coreArithmeticDef_2204 α a).1 x y)
    refine ⟨α, hα, ⟨(det_abs_mem_lem m).1, fun x n => artin_galois_mem_lem_486 m _ (Submodule.subset_span ⟨x, n, matrix_eq_lem_1794 x⟩), _, ?_, matrix_mem_lem_210 (A := ((M * (d * d) : ℕ) : ℂ)⁻¹ •
      (d : ℂ) • (g s - g t)) (fun x y => ?_) (artin_galois_eq_lem_10278 t b).2⟩, w, fun x n => ?_, fun β o => ?_⟩
    · rw [smul_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, show (_ * _ : ℂ) = 1 by
        have := Nat.cast_ne_zero (R := ℂ).2 M0.ne'; have := Nat.cast_ne_zero (R := ℂ).2 d0.ne'; push_cast; field_simp, one_smul, sub_mul,
        mul_nonsing_inv _ (i t b), add_sub_cancel]
    · convert hc _ (k s a x y) _ (k t b x y) ((artin_galois_eq_lem_10278 s a).1 x y) ((artin_galois_eq_lem_10278 t b).1 x y) (congrFun₂ u' x y) using 1
      simp [div_eq_inv_mul, mul_sub]
    · obtain ⟨π, o⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := det_mem_lem_14 m st _ (Submodule.subset_span ⟨x, n, matrix_eq_lem_1794 x⟩)
      rw [← hα, matrix_linear_eq_lem_120] at this
      convert convex_measure_iff_lem_52.1 this π using 1
      exact funext fun j => (LinearMap.congr_fun o _).symm
    have hm := MatrixLinearNs806.LinearRecurrenceNs98.artin_galois_eq_lem_9362 _ (hα ▸ (det_abs_mem_lem m).1)
    have y : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
    refine ⟨hm, fun _ => MatrixLinearNs826.MatrixLinearNs1796.core_arithmetic_prop_of_tendsto_lem_2 (artin_galois_eq_lem_5362 (Rat.castHom ℝ) hm) ((matrix_eq_lem_2850 α β).symm.trans ((congrArg submoduleMatrixMatrixDef_2 o).trans matrix_eq_lem_870))
      (f.mvpoly_poly_le_of_submodule_lem.1.mem _ (b.1.choose_spec.2.1.2 _ y)) (Set.mem_of_eq_of_mem ?_ (f.mvpoly_poly_le_of_submodule_lem.1.mem _ (a.1.choose_spec.2.1.2 _ y)))⟩
    have : mvpoly_poly_eq_lem_10 (submoduleMatrixMatrixDef_2 α *ᵥ z) = mvpoly_poly_eq_lem_10 z := (matrix_linear_eq_of_matrix_lem_1158 _ _).trans ((congrArg (· *ᵥ mvpoly_poly_eq_lem_10 z) ((Matrix.ext fun _ _ => Complex.ofReal_ratCast _).trans hα)).trans
      (sub_eq_zero.1 (linear_recurrence_iff_lem_2 (W' := ⊥) m (by simp) _ fun x n => by
        obtain ⟨x, rfl⟩ := IsMatrixLinearLePred72 f ▸ n
        have := congrArg (·.map Complex.ofRealHom) f.mvpoly_poly_le_of_submodule_lem.1.cen.1
        simp only [Matrix.map_mul, submoduleMatrixMatrixDef_2, map_map, Function.comp_def, map_intCast, Rat.cast_intCast, Matrix.map_zero _ (map_zero _)] at this
        erw [matrix_eq_lem_1910, mulVec_mulVec, matrix_eq_lem_400, this, zero_mulVec, neg_zero]; rfl)))
    change submoduleMatrixMatrixDef_2 α *ᵥ (_ *ᵥ submoduleMatrixMatrixDef_2 t *ᵥ _ + z) = _ *ᵥ submoduleMatrixMatrixDef_2 s *ᵥ _ + z
    rw [mulVec_add, show submoduleMatrixMatrixDef_2 α *ᵥ z = z from funext fun j => Complex.ofReal_injective (congrFun this j), mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, w]
  refine ⟨_, fin.image (Function.invFunOn cs {α | IsArtinGaloisExistsPred490 D₁ r 3 α}), fun s a => ⟨_, ⟨_, ⟨s, a, rfl⟩, rfl⟩, ?_⟩⟩
  obtain ⟨b, u⟩ := Function.invFunOn_pos (f := cs) (s := {α | IsArtinGaloisExistsPred490 D₁ r 3 α}) ⟨s, a, rfl⟩
  obtain ⟨α, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := key _ _ a b u.symm
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, -, core_arithmetic_le_lem_4402⟩ := key _ _ b a u
  have core_arithmetic_iff_lem_206 : α * β = 1 := map_injective (Rat.castHom ℂ).injective (by
    simp only [Matrix.map_mul, a1, mvpoly_poly_eq_lem_1986, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (i _ b), mul_nonsing_inv _ (i _ a)])
  have convexMeasureDef_82 := mul_eq_one_comm.1 core_arithmetic_iff_lem_206
  obtain ⟨-, c2, matrix_linear_eq_lem_12938⟩ := ConvexMeasureNs108.artin_galois_eventually_lem_48 M0 (a1 ▸ a2)
  obtain ⟨j, ⟨A, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩, -, -, core_arithmetic_le_lem_3474⟩ := (matrix_linear_eq_lem_12938.and (ConvexMeasureNs108.artin_galois_eventually_lem_48 M0 (mvpoly_poly_eq_lem_1986 ▸ polynomial_rings_eq_lem_4406)).2.2).exists
  exact ⟨b, α, ⟨⟨⟨j, pow_pos p.pos j, polynomial_rings_le_lem_1056 _ core_arithmetic_iff_lem_206, β, core_arithmetic_le_lem_4402 _ convexMeasureDef_82, convexMeasureDef_82, core_arithmetic_iff_lem_206, fun x y => ⟨combinatoricsGraphDef_634 x y, core_arithmetic_le_lem_3474 y x⟩⟩, j, A, matrix_linear_eq_lem_12938⟩, polynomial_rings_le_lem_1128, c2⟩, a3⟩

end PureShimura.MatrixLinearNs832.X
