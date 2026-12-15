import Proofs.MatrixLinear.MatrixLinearNs2616MatrixLinearMem
import Proofs.CoreArithmetic.ConvexMeasureNs1604CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs2616
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832 PureShimura.MatrixLinearNs832.Q PureShimura.CoreArithmeticNs3762.ArtinGaloisNs3056
open PureShimura.MatrixLinearNs806 hiding k
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open LT.A (inj_ne_zero_lem_10 inj_eq_lem_266 artin_galois_eq_lem_5694)
variable {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {δ : CoreArithmeticNs1920 D.n ℚ}

theorem val_iff_lem_26 {a : ℂ} (h : IsAlgebraic ℚ a) : PolynomialRingsNs402 fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  obtain ⟨P, P0, e⟩ := id h
  refine matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_9710 (matrix_linear_mem_lem_848 h) (matrix_linear_eq_lem_5476 fun b : P.rootSet ℂ => matrix_linear_mem_lem_848 (IsAlgebraic.sub
    ⟨P, P0, Polynomial.aeval_eq_zero_of_mem_rootSet b.2⟩ h).inv)) fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := val_lt_of_mvpoly_poly_lem_10 hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (mvpoly_poly_val_iff_lem_6 _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (mvpoly_poly_val_iff_lem_6 ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := combinatorics_graph_iff_lem_6.2 ((combinatorics_graph_iff_lem_6.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((combinatorics_graph_iff_lem_6.1 this).resolve_right fun z => z (k ⟨σ a, (Polynomial.mem_rootSet_of_ne P0).2
    ((Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [e, map_zero]))⟩))
theorem IsConvexMeasureIffPred14 (K : CoreArithmeticNs2402) [FiniteDimensional ℚ K] : ComplexAnalyticNs6 fun _ v => ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    ∀ a ∈ K, σ a = a := core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (matrix_linear_eq_lem_5428 K) (prime_eq_lem_160 (matrix_linear_eq_lem_5476 fun i => val_iff_lem_26
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (Module.finBasis ℚ K i)).algHom K.val)))) fun _ _ _ ⟨s, h⟩ σ k a r =>
  LinearMap.congr_fun ((Module.finBasis ℚ K).ext (f₁ := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap) (f₂ := K.val.toLinearMap)
    fun i => (h i).2 σ k (s _ (Module.finBasis ℚ K i).2 (h i).1)) ⟨a, r⟩
theorem prod_eq_lem_8 (b : ContainsSpecialLinear D c 𝔱) {A A' : CoreArithmeticNs1920 D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A)
    (h' : ∀ a ∈ 𝔱, A' *ᵥ a = 0 ∧ A' * ad D.L ℚ a = ad D.L ℚ a * A') : A * A' = A' * A := by
  obtain ⟨I, _, β, χ, e, s⟩ := LinearRecurrenceNs146.IsFinrankHasSumSumExistsPred b.1 b.2.1
  have k : ∀ A : CoreArithmeticNs1920 D.n ℚ, (∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A) → ∀ j, ∃ r : ℂ, r • β j = coeff_deg_sum_mem_lem A *ᵥ β j := fun A h j =>
    (s j).elim (fun z => ⟨0, (zero_smul _ _).trans (.symm ((submodule_le_lem_38 (V := LinearMap.ker (coeff_deg_sum_mem_lem A).mulVecLin)).2 (fun u d => funext fun i =>
      (RingHom.map_mulVec (Rat.castHom ℂ) A u i).symm.trans (by simp [(h u d).1])) z))⟩) fun z => Submodule.mem_span_singleton.1
    (LT.coeff_mem_of_mvpoly_poly_lem β fun l d => by_contra fun q => (z l fun o => q (o ▸ Submodule.mem_span_singleton_self _)).elim fun t g =>
      g (LinearRecurrenceNs146.complex_analytic_eq_lem_226 β (e t) (by
        rw [← mulVec_smul, ← e, artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, mulVec_mulVec, mulVec_mulVec]
        exact congrArg (· *ᵥ β j) ((submodule_le_lem_38 (V := LinearMap.eqLocus (LinearMap.mulRight ℂ (coeff_deg_sum_mem_lem A) ∘ₗ matrixDef_478 D.L ℂ)
          (LinearMap.mulLeft ℂ (coeff_deg_sum_mem_lem A) ∘ₗ matrixDef_478 D.L ℂ))).2 (fun u d => show ad D.L ℂ _ * coeff_deg_sum_mem_lem A = coeff_deg_sum_mem_lem A * ad D.L ℂ _ by
            rw [show ad D.L ℂ (LT.A.coeff_deg_sum_mem_lem u) = coeff_deg_sum_mem_lem (ad D.L ℚ u) from (matrix_eq_lem_2750 D.L (Rat.castHom ℂ) u).symm, ← matrix_eq_lem_2252, ← matrix_eq_lem_2252, (h u d).2]) t.2)) d).symm)
  refine Matrix.map_injective (Rat.cast_injective (α := ℂ)) (toLin'.injective (β.ext fun j => ?_))
  obtain ⟨r, q⟩ := k A h j
  obtain ⟨r', q'⟩ := k A' h' j
  simp only [toLin'_apply, matrix_eq_lem_2252, ← mulVec_mulVec, ← q, ← q', mulVec_smul, smul_comm r r']
theorem matrix_linear_eq_lem_9576 (mkPlacedTensor : IsMatrixLinearEqPred1402) (b : ContainsSpecialLinear D c 𝔱) {C : D.LinearRecurrenceNs6} {σ u} (n : C.SchemesCurvesNs244 σ c c u) (h : D.Hom D δ) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    artinGaloisDef_8 u * injDef_100 δ = injDef_100 δ * artinGaloisDef_8 u := by
  obtain ⟨u', w, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u n).1
  have f : ∀ a ∈ 𝔱, artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 a = matrix_linear_prop_lem_860 a := fun a r => (matrix_linear_iff_lem_1148 w.c).1 (by
    obtain ⟨d, A, -, p, e, -⟩ := core_arithmetic_exists_lem_586 a a
    refine ⟨d, A, A, p, e, e, fun N l i => mkPlacedTensor D C σ c u n A (inj_ne_zero_lem_10 ((inj_eq_lem_266 _ _).trans ((LinearRecurrenceNs146.artin_galois_eq_zero_lem_244 b.2.1 (PureShimura.LT.A.artin_galois_iff_lem_40.2 b.1.2.2)
      (matrix_linear_iff_lem_1016.2 (e ▸ 𝔱.smul_mem _ r))).trans (funext fun _ => rfl)))) N i l⟩)
  have convexMeasureDef_642 : ∀ (φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ) (x : MatrixLinearNs2008) (q : ℚ), φ (x * algebraMap ℚ MatrixLinearNs2008 q) = φ x * q := fun φ x q => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have l : ∀ (φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ) (g : CoreArithmeticNs1920 D.n MatrixLinearNs2008) (A : CoreArithmeticNs1920 D.n ℚ), (g * injDef_100 A).map φ = g.map φ * A ∧ (injDef_100 A * g).map φ = A * g.map φ :=
    fun φ g A => ⟨Matrix.ext fun i j => by simp [mul_apply, injDef_100, convexMeasureDef_642],
      Matrix.ext fun i j => by simp [mul_apply, injDef_100, ← Algebra.smul_def]⟩
  suffices (artinGaloisDef_8 u - 1) * injDef_100 (δ - 1) = injDef_100 (δ - 1) * (artinGaloisDef_8 u - 1) by
    rw [map_sub, matrix_eq_lem_186] at this
    exact sub_eq_zero.1 (.trans (by noncomm_ring) (sub_eq_zero.2 this))
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2
    (congrFun₂ ((l φ _ _).1.trans ((prod_eq_lem_8 b (fun a r => ⟨funext fun i => ?_, ?_⟩) fun a r => ⟨?_, ?_⟩).trans (l φ _ _).2.symm)) i j)))
  · have := congrArg φ (congrFun (show (artinGaloisDef_8 u - 1) *ᵥ matrix_linear_prop_lem_860 a = 0 by rw [sub_mulVec, f a r, one_mulVec, sub_self]) i)
    simpa [mulVec, dotProduct, matrix_linear_prop_lem_860, convexMeasureDef_642, -Matrix.sub_apply] using this
  · rw [← (l φ _ _).1, ← (l φ _ _).2, sub_mul, mul_sub, ← matrix_linear_eq_lem_6104, w.h, f a r, one_mul, mul_one]
  · rw [sub_mulVec, k a r, one_mulVec, sub_self]
  · rw [sub_mul, mul_sub, h.1, k a r, one_mul, mul_one]
theorem artin_galois_eq_lem_4852 : IsMatrixLinearEqPred704 := by
  intro _ _ fn mkPlacedTensor cn _ linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrix_linear_iff_lem_120 _ D C c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨K, _, fx⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 D C c 3 (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 three_pos dvd_rfl
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (cn D c 𝔱 3 matrix_linear_mem_of_mvpoly_poly_lem_134 three_pos dvd_rfl) (IsConvexMeasureIffPred14 K)) ?_
  rintro p v hp ⟨cn, matrix_linear_le_lem_842⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (matrix_linear_mem_lem_268 (matrix_linear_mem_lem_268 h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (matrix_linear_le_lem_842 σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u n).1
  have m₁ := core_arithmetic_eq_lem_21866 n a
  have m₂ := core_arithmetic_eq_lem_21866 n'' (inv_mem a')
  rw [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512, ← mul_assoc, (matrix_linear_mem_lem_2120 γ').1, one_mul, core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (matrixLinearDef_1564 C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := PureShimura.ConvexMeasureNs1604.matrix_linear_eq_lem_120 fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (matrix_linear_eq_lem_9576 mkPlacedTensor matrix_linear_mem_of_mvpoly_poly_lem_134 n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using matrix_dvd_lem_12 (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := core_arithmetic_exists_lem_518 m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := core_arithmetic_exists_lem_518 n₃ m₂
  replace e₁ := matrix_inj_eq_lem_12 e₁
  replace e₂ := matrix_inj_eq_lem_12 e₂
  rw [matrix_iff_lem_62 (core_arithmetic_ne_zero_lem_468 n₂) (core_arithmetic_ne_zero_lem_468 n₃)] at l
  rw [matrix_iff_lem_62 (core_arithmetic_ne_zero_lem_468 n) (core_arithmetic_ne_zero_lem_468 n'')] at li
  simp only [matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, inj_tot_deg_eq_lem ?_⟩
  rw [← mul_one (injDef_100 β), ← w'.i, ← mul_assoc, ← li, matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, ← mul_assoc (artinGaloisDef_8 u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (artinGaloisDef_8 r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (injDef_100 (matrixMatrixDef_106 γ⁻¹.1)), ← matrix_linear_eq_of_matrix_lem_1010, (matrix_linear_mem_lem_2120 γ).1, matrix_eq_lem_186,
    one_mul, w'.i, mul_one]

end PureShimura.MatrixLinearNs2616
