import Proofs.AbelianHeights.CoreArithmeticNs2522PolynomialRingsMvpoly
import Proofs.ArtinGalois.CoreArithmeticNs2522GaloisFinrankExists
import Proofs.SchemesCurves.CoreArithmeticNs2522SumEqZero

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K SchemesCurvesGaloisNs4 Module

variable {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {g k N m d : ℕ}

open Matrix MvPolynomial CategoryTheory

private theorem sum_eq_lem_276 {L ι : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {y : ι → L} {c : Fin m → ℂ}
    (h : ∀ j, ∑ l, c l * i (z j l) = i (y j)) : ∃ x : Fin m → L, ∀ j, ∑ l, x l * z j l = y j := by
  have := mt (CoreArithmeticNs1650.K.MatrixLinearNs1934.sum_eq_zero_lem_2 i (fun _ : ι => True) (fun (o : Option (Fin m)) j => o.elim (y j) (z j))
    fun o => o.elim 1 0).2 fun k => by
      simpa using k (fun o => o.elim (-1) c) fun j _ => by simp [h]
  simp only [not_forall] at this
  obtain ⟨x, hx, x₀⟩ := this
  have x₀ : x none ≠ 0 := by simpa using x₀
  refine ⟨fun l => -(x none)⁻¹ * x (some l), fun j => ?_⟩
  have := hx j trivial
  simp only [Fintype.sum_option, Option.elim] at this
  simp only [mul_assoc, ← Finset.mul_sum, ← neg_eq_iff_add_eq_zero.2 this]
  field_simp

private theorem matrix_exists_lem_84 {L ι β : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {C : Matrix β (Fin m) ℂ} {o : ι}
    (ne : C *ᵥ (i ∘ z o) ≠ 0) (h : ∀ τ : RingAut ℂ, (∀ x, τ (i x) = i x) →
      ∃ t : ℂ, ∀ j, C.map τ *ᵥ (i ∘ z j) = t • C *ᵥ (i ∘ z j)) :
    ∃ (M : Matrix β (Fin m) L) (f : ℂ), ∀ j, C *ᵥ (i ∘ z j) = f • M.map i *ᵥ (i ∘ z j) := by
  obtain ⟨b₀, hb⟩ := Function.ne_iff.1 ne
  choose _ y hy using fun j b => CoreArithmeticNs1168.K.artin_galois_mem_lem_1382 1 i.fieldRange
    (x := (C *ᵥ (i ∘ z j)) b / (C *ᵥ (i ∘ z o)) b₀) fun τ hτ => by
      obtain ⟨t, ht⟩ := h τ fun x => hτ _ ⟨x, rfl⟩
      have e (j b) : τ ((C *ᵥ (i ∘ z j)) b) = t * (C *ᵥ (i ∘ z j)) b := by
        refine Eq.trans ?_ (congrFun (ht j) b)
        simp [mulVec, dotProduct, fun x => hτ _ ⟨x, rfl⟩]
      rw [map_div₀, e, e]
      exact mul_div_mul_left _ _ fun t₀ => hb (τ.injective (by simp [e, t₀]))
  choose M hM using fun b => sum_eq_lem_276 i (y := (y · b)) (z := z)
    (c := fun l => C b l / (C *ᵥ (i ∘ z o)) b₀) fun j => by
      simp [hy, mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
  refine ⟨of M, (C *ᵥ (i ∘ z o)) b₀, fun j => funext fun b => ?_⟩
  have : (of M).map i *ᵥ (i ∘ z j) = fun b => i (y j b) := funext fun b => by
    simp [← hM, mulVec, dotProduct]
  rw [this, Pi.smul_apply, hy, one_pow, pow_one, smul_eq_mul, mul_div_cancel₀ _ hb]

private theorem mvpoly_poly_eq_lem_1322 (w : Fin m → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous 1 ∧ ∀ x, eval x Q = w ⬝ᵥ x :=
  ⟨∑ l, C (w l) * X l, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun x => by simp [dotProduct]⟩

namespace ArtinGaloisNs422

variable (X : ArtinGaloisNs422 A σ g k N m)

private def artinGaloisDef_50 : PolynomialRingsNs410.SchemesCurvesNs6 A.X (Fin m) :=
  let c := X.artin_galois_iff_of_mvpoly_poly_lem_72
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

omit [NumberField K] in
private theorem artin_galois_ne_zero_lem {R : Type} [Field R] (ψ : R →+* ℂ) {P} {y : Fin m → R} (h : X.artin_galois_iff_of_mvpoly_poly_lem_72.SchemesCurvesNs414 P y) {x}
    (e : (X.exp (X.linear *ᵥ convex_measure_exists_lem_240 X.Ω x)).artinGaloisDef_16 = specMap ψ ≫ P) : ∃ u : ℂ, u ≠ 0 ∧ (X.form · x) = u • ψ ∘ y := by
  obtain ⟨u, hu⟩ := (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul X.artinGaloisDef_50 (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map X.artinGaloisDef_50 ψ h)).1 (e ▸ X.mvpolyPolyDef_1202 x)
  exact ⟨u, u.ne_zero, hu⟩

omit [NumberField K] in
private theorem artin_galois_eq_zero_lem_462 (l) : X.exp (X.linear *ᵥ convex_measure_exists_lem_240 X.Ω ((k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l)) = 0 := by
  rw [matrix_linear_eq_lem_5394, mulVec_smul, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_eq_of_matrix_lem_46 X.Ω (Sum.elim l.1 l.2)).symm⟩

omit [NumberField K] in
private theorem artin_galois_lt_lem_900 (l) : AbelianHeightsNs520 (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.coreArithmeticDef_1122 l, fun v => X.periodic l _ (by
    rw [← X.artin_galois_eq_zero_lem_462 (2 • v)]
    congr 3
    ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem] <;> ring)⟩

omit [NumberField K] in
private theorem artin_galois_eq_lem_4640 (w : Fin m → ℂ) : AbelianHeightsNs520 (2 * k) X.Ω (N ^ 2) fun x => w ⬝ᵥ (X.form · x) := by
  obtain ⟨Q, hQ, e⟩ := mvpoly_poly_eq_lem_1322 w
  simpa only [e, one_mul] using AbelianHeightsNs520.polynomial_rings_prop_of_mvpoly_poly_lem_26 X.artin_galois_lt_lem_900 hQ

omit [NumberField K] in
private theorem artin_galois_exists_lem_300 (Q : ArtinGaloisNs1088 A σ) : ∃ x, X.exp (X.linear *ᵥ convex_measure_exists_lem_240 X.Ω x) = Q := by
  obtain ⟨v, rfl⟩ := X.val_fld_6328.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]⟩

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_94 {P : ArtinGaloisNs1088 A (RingHom.id K)} (dense : IsAbelianHeightsExistsPred38 P) {a : V (Fin g)}
    (mor : ∀ n : ℕ, (X.exp (X.linear *ᵥ convex_measure_exists_lem_240 X.Ω (n • a))).artinGaloisDef_16 = specMap σ ≫ (n • P).artinGaloisDef_16) {Q : MvPolynomial (Fin m) ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (zero : ∀ j : ℕ, eval (X.form · (j • a)) Q = 0) (x) : eval (X.form · x) Q = 0 := by
  choose f hf e using X.coreArithmeticDef_1122
  obtain ⟨R, hR⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  let W := (X.linear.toLinearEquiv' (X.linear.invertibleOfIsUnitDet X.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have value (x) : ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • fun l => f l (W.symm (W (convex_measure_exists_lem_240 X.Ω x))) :=
    ⟨_, matrix_linear_ne_zero_lem_362 _, funext fun l => by rw [W.symm_apply_apply]; exact e l x⟩
  have co (v) : X.artin_galois_iff_of_mvpoly_poly_lem_72.SchemesCurvesNs414 (X.exp v).artinGaloisDef_16 fun l => f l (W.symm v) := by
    obtain ⟨v, rfl⟩ := W.surjective v
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective v
    obtain ⟨κ, inf_place_fld_8, q⟩ := value x
    exact (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul X.artinGaloisDef_50 (X.mvpolyPolyDef_1202 x)).2 ⟨(Units.mk0 κ inf_place_fld_8)⁻¹, by rw [q]; exact (inv_smul_smul _ _).symm⟩
  obtain ⟨κ, -, q⟩ := value x
  rw [q, mvpoly_poly_eq_lem_864 hQ]
  refine mul_eq_zero_of_right _ (schemes_curves_prop_of_diff_lem (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (P := fun n : ℕ => (n • P :))
    (u := X.exp) (t := X.parameter) ⟨X.val_fld_6328.1, X.val_fld_6328.2, X.val_fld_6328.3, X.val_fld_6328.4⟩ σ (f := fun v l => f l (W.symm v))
    (differentiable_pi.2 fun l => (hf l).comp W.symm.differentiable) (fun v h => ?_) (fun τ v _ p b c => ?_) dense
    (z := fun n => W (convex_measure_exists_lem_240 X.Ω (n • a))) mor hQ (fun n => ?_) _)
  · obtain ⟨l, -, u, -⟩ := co v
    exact u.ne_zero (congrFun h l)
  · obtain ⟨u, hu⟩ := (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul X.artinGaloisDef_50 (co v)).1 (p ▸ PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map X.artinGaloisDef_50 (τ : ℂ →+* ℂ) (co v))
    rw [map_div₀]
    exact (congrArg₂ _ (congrFun hu c) (congrFun hu b)).trans (mul_div_mul_left _ _ u.ne_zero)
  · obtain ⟨κ, inf_place_fld_8, q⟩ := value (n • a)
    have := zero n
    rw [q, mvpoly_poly_eq_lem_864 hQ] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ inf_place_fld_8)

end ArtinGaloisNs422

theorem ArtinGaloisNs422.GaloisFinrankFinrankStruct (X : ArtinGaloisNs422 A σ g k N m) (N₀ : N ≠ 0) (h_dvd_hyp_98 : 8 ∣ N) (hK : finrank ℚ K ≤ d)
    {P : ArtinGaloisNs1088 A (RingHom.id K)} (dense : IsAbelianHeightsExistsPred38 P) {z : ℕ → Fin m → K}
    (hz : ∀ j, X.artin_galois_iff_of_mvpoly_poly_lem_72.SchemesCurvesNs414 (j • P).artinGaloisDef_16 (z j)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L) (Y : AbelianHeightsNs496 K L g k N m),
      finrank ℚ L ≤ polynomialRingsDef_1084 g k N d ∧ Y.Ω = X.Ω ∧ Y.form = X.form ∧ Y.z = z := by
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  have hN : Even N := even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)
  obtain ⟨R, hR⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  let j : V (Fin g) →+ CoreArithmeticNs1650.CoreArithmeticNs2796.CoreArithmeticNs2664 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) e :=
    (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = X.exp (X.linear *ᵥ convex_measure_exists_lem_240 X.Ω a) := by rw [← hR]; rfl
  have exponent (l) : j (k • polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0 := by rw [hj, ← Nat.cast_smul_eq_nsmul ℝ]; exact X.artin_galois_eq_zero_lem_462 l
  obtain ⟨L, _, _, le, deg, fix⟩ := artin_galois_eq_of_galois_finrank_lem (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (j := j) ⟨X.dim_eq, X.absDef_314, ⟨fun a z => by
    obtain ⟨l, q⟩ := X.kernel _ ((hj a).symm.trans z)
    exact SchemesCurvesNs286.T.abs_iff_lem_32.2 ⟨_, R.injective (by rw [hR, CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_eq_of_matrix_lem_46]; exact q.symm)⟩, k, X.ne_zero,
      fun l q => (SchemesCurvesNs286.T.abs_iff_lem_32.1 q).elim fun v q => q ▸ exponent v⟩, _, _, _, _,
    ⟨X.val_fld_6328.1, X.val_fld_6328.2, X.val_fld_6328.3, X.val_fld_6328.4⟩, X.det_ne_zero, hj⟩ X.ne_zero exponent N₀ h_dvd_hyp_98
  let _ : Algebra K L := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let i := e.comp (algebraMap L AlgebraicNumbers)
  obtain ⟨a, ha⟩ := X.artin_galois_exists_lem_300 (ArtinGaloisNs1088.map A _ (RingHom.comp_id _) P)
  have mor (n : ℕ) : (X.exp (X.linear *ᵥ convex_measure_exists_lem_240 X.Ω (n • a))).artinGaloisDef_16 = specMap (e.comp (algebraMap K AlgebraicNumbers)) ≫ (n • P).artinGaloisDef_16 := by
    rw [← hj, map_nsmul, hj]
    exact congrArg SchemesCurvesGaloisNs4.ArtinGaloisNs1088.artinGaloisDef_16 ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  choose κ inf_place_fld_8 hκ using fun n => X.artin_galois_ne_zero_lem _ (hz n) (mor n)
  replace hκ (n) : (X.form · (n • a)) = κ n • i ∘ algebraMap K L ∘ z n := hκ n
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.matrix_linear_eq_zero_of_matrix_sum_lem b)
  replace hC (x) : of C *ᵥ (X.form · x) = core_arithmetic_nonempty_lem N X.Ω ((N : ℝ) • x) := funext fun b => by
    simpa [mulVec, dotProduct] using congrFun (hC b) x
  obtain ⟨M, f, hM⟩ := matrix_exists_lem_84 i (z := fun n => algebraMap K L ∘ z n) (C := of C) (o := 0)
    (fun h => abs_ne_zero_lem_314 X.absDef_314 hN N₀ _ (by rw [← hC (0 • a), hκ, mulVec_smul, h, smul_zero])) fun τ hτ => by
      have hL (z) (m : z ∈ L) : τ.symm (e z) = e z := τ.symm_apply_eq.2 (hτ ⟨z, m⟩).symm
      have hσ (z) (m : z ∈ K) : τ.symm (e z) = e z := hL z (le m)
      obtain ⟨t, ht⟩ := AbelianHeightsNs520.complex_analytic_eq_of_mvpoly_poly_lem (ψ := fun b x => C b ⬝ᵥ (X.form · x))
        (ψ' := fun b x => (τ ∘ C b) ⬝ᵥ (X.form · x)) X.absDef_314 (mul_ne_zero two_ne_zero X.ne_zero)
        (fun b => X.artin_galois_eq_lem_4640 _) (fun b => X.artin_galois_eq_lem_4640 _)
        (fun x => Function.ne_iff.1 ((hC x).trans_ne (abs_ne_zero_lem_314 X.absDef_314 hN N₀ _))) fun x hx b c => by
          obtain ⟨y, hy⟩ := X.artin_galois_exists_lem_300 (CoreArithmeticNs1650.CoreArithmeticNs2796.val_lt_lem_128 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) hσ (j x))
          obtain ⟨t, ht⟩ := fix τ.symm hσ hL x y hx (hy.symm.trans (hj y).symm)
          obtain ⟨u, u₀, hu⟩ := X.artin_galois_ne_zero_lem (τ.symm : ℂ →+* ℂ) (X.mvpolyPolyDef_1202 x) (x := y)
            ((congrArg SchemesCurvesGaloisNs4.ArtinGaloisNs1088.artinGaloisDef_16 hy).trans (by rw [hj]; rfl))
          rw [← hC, ← hC, hu] at ht
          have e (b) : C b ⬝ᵥ (X.form · x) = τ t * τ u * (τ ∘ C b) ⬝ᵥ (X.form · x) := by
            simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm] using congrArg τ (congrFun ht b)
          rw [e, e]
          ring
      refine ⟨t, fun n => smul_right_injective _ (inf_place_fld_8 n) ?_⟩
      simp only [smul_comm (κ n) t, ← mulVec_smul, ← hκ]
      rw [mulVec_smul]
      exact _root_.funext fun b => congrFun₂ ht b (n • a)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨X.Ω, a, i, X.form, z, M, f, X.absDef_314,
    X.ne_zero, X.artin_galois_lt_lem_900, fun n => ⟨_, inf_place_fld_8 n, hκ n⟩, fun x b => ?_, fun Q n => X.artin_galois_eq_zero_of_mvpoly_poly_lem_94 dense mor⟩,
    deg.trans (Nat.factorial_le (by gcongr)), rfl, rfl, rfl⟩
  obtain ⟨Q, hQ, e⟩ := mvpoly_poly_eq_lem_1322 (C b - f • i ∘ M b)
  have := X.artin_galois_eq_zero_of_mvpoly_poly_lem_94 dense mor hQ (fun n => by
    rw [e, hκ, dotProduct_smul, sub_dotProduct, smul_dotProduct]
    exact smul_eq_zero_of_right _ (sub_eq_zero.2 (congrFun (hM n) b))) x
  rw [e, sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
  exact (congrFun (hC x) b).symm.trans this

end CoreArithmeticNs2522
