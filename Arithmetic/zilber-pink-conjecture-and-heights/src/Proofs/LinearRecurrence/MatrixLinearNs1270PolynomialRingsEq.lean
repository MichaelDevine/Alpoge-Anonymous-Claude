import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix BinaryPolynomial Polynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
variable {D : PolynomialRingsNs280} {g : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}
  {c c₁ c₂ c₃ : CoreArithmeticNs3204 y U ρ i}

theorem polynomial_rings_eq_lem_90 (combinatoricsGraphDef_160 : IsMatrixLinearExistsPred54) (h : CoreArithmeticNs1252 y U ρ τ i) (z : ArtinGaloisNs912 U ρ τ i) (c : CoreArithmeticNs3204 y U ρ i) : ∃ α : CoreArithmeticNs742 U ρ i ≃ₐ[ℚ] CoreArithmeticNs742 U ρ i,
    ∀ x (m : x ∈ U), c.γ.1 * (α ⟨ρ x, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩).1 * c.γ⁻¹.1 = c.ρ' x := by
  obtain ⟨α, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := (combinatoricsGraphDef_160 D g).choose_spec y U ρ τ i h c.ρ' c.τ _ c.re (by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc i, h.im.1, neg_mul, one_mul, mul_neg, Units.mul_inv]) (c.polynomialRingsDef_124 (CoreArithmeticNs1252.abs_mem_lem_250 h))
  obtain ⟨_, _, d⟩ := z.dA
  let a := (matrixMatrixDef_202 _ _ c.γ.mul_inv c.γ.inv_mul).comp (AlgHom.ofLinearMap (α ∘ₗ (CoreArithmeticNs742 U ρ i).val.toLinearMap) a1
    fun a b => polynomial_rings_le_lem_1128 _ a.2 _ b.2)
  have e : ∀ x, a x = c.γ⁻¹.1 * α x * c.γ.1 := fun _ => rfl
  have e1 : a ⟨i, Algebra.subset_adjoin (.inl rfl)⟩ = i := by
    simp only [e, a2, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have m : ∀ x, a x ∈ CoreArithmeticNs742 U ρ i := fun x => ((Algebra.adjoin_adjoin_coe_preimage (R := ℚ)).ge.trans (Algebra.adjoin_le
    (S := (CoreArithmeticNs742 U ρ i).comap a) (by
      rintro ⟨j, p⟩ (q | ⟨x, m, rfl⟩)
      · cases show j = i from q
        exact (congrArg (· ∈ CoreArithmeticNs742 U ρ i) e1).mpr p
      change c.γ⁻¹.1 * α (ρ x) * c.γ.1 ∈ CoreArithmeticNs742 U ρ i
      refine d.supp_coeff_eq_lem_16 fun b q => (matrix_linear_iff_lem_1280 c.γ c.γ b _ _).1 ?_ |>.symm
      simpa only [a3 x m, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using
        c.polynomialRingsDef_124 (fun _ p => q _ (Algebra.subset_adjoin p)) x m))) trivial
  have s : Function.Surjective (a.codRestrict _ m) := fun x => by
    let W := Units.map (matrix_linear_prop_lem_860 (ι := artinGaloisDef_1040 g) ℚ_[2]).toMonoidHom c.γ⁻¹ * c.V 2
    have := Algebra.adjoin_le (S := (mvpoly_poly_card_le_lem_30 ℚ_[2] a.range).comap (matrixMatrixDef_202 _ _ W.inv_mul W.mul_inv)) (Set.image_subset_iff.2 fun _ =>
      matrix_linear_mem_of_matrix_lem_52 (by
        refine Set.forall_mem_insert.2 ⟨?_, Set.forall_mem_image.2 fun x m => ?_⟩
        · exact Algebra.subset_adjoin ⟨_, ⟨_, e1⟩, (Units.eq_mul_inv_iff_mul_eq W).2 (z.convex_measure_mem_lem_12.1 (c.matrix_linear_mem_lem_2754 z).1 _ (CoreArithmeticNs1252.abs_mem_lem_250 h)).symm⟩
        have p := c.valDef_38 2 _ (Submodule.subset_span ⟨x, m, rfl⟩)
        have := matrix_linear_mem_lem_1170 (ρ := c.ρ') (K := ℚ_[2]) (S := (mvpoly_poly_card_le_lem_30 ℚ_[2] a.range).toSubmodule.comap (LinearMap.mulLeftRight ℚ_[2]
          (matrix_linear_prop_lem_860 ℚ_[2] c.γ⁻¹.1, matrix_linear_prop_lem_860 ℚ_[2] c.γ.1))) (fun x m => Algebra.subset_adjoin ⟨_, ⟨⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩,
            rfl⟩, show matrix_linear_prop_lem_860 ℚ_[2] (c.γ⁻¹.1 * α (ρ x) * c.γ.1) = matrix_linear_prop_lem_860 _ c.γ⁻¹.1 * matrix_linear_prop_lem_860 ℚ_[2] (c.ρ' x) * matrix_linear_prop_lem_860 _ c.γ.1 by
              rw [a3 x m, map_mul, map_mul]⟩) _ p.1.1
        rw [(Units.eq_mul_inv_iff_mul_eq _).2 p.2.symm, matrix_eq_lem_1150] at this
        exact (congrArg (· ∈ mvpoly_poly_card_le_lem_30 ℚ_[2] a.range) (show _ * (_ * _ * _) * _ = _ * _ * _ * (_ * _) by
          simp only [mul_assoc]; rfl)).mp this))
      (mul_mem (mul_mem (c.matrix_linear_mem_lem_2754 z).2 (Algebra.subset_adjoin ⟨_, x.2, rfl⟩)) (c.matrix_linear_mem_lem_2754 z).1)
    replace this : W.1 * (W⁻¹.1 * matrix_linear_prop_lem_860 _ x.1 * W.1) * W⁻¹.1 ∈ mvpoly_poly_card_le_lem_30 ℚ_[2] a.range := this
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] at this
    obtain ⟨f, k⟩ := (Algebra.linearMap ℚ ℚ_[2]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    exact (linear_recurrence_mem_of_submodule_lem_2.1 ((submodule_matrix_eq_lem_24 _).le this) f).imp fun _ p => Subtype.ext (p.trans (Matrix.ext fun _ _ => LinearMap.congr_fun k _))
  exact ⟨.ofBijective _ ⟨(LinearMap.injective_iff_surjective (f := (a.codRestrict _ m).toLinearMap)).2 s, s⟩, fun x p =>
    show _ * (_ * α (ρ x) * _) * _ = _ by
      simp only [a3 x p, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]⟩

theorem linear_recurrence_prop_lem_30 (combinatoricsGraphDef_160 : IsMatrixLinearExistsPred54) : SchemesCurvesStruct138 fun {_ g} y U ρ τ i c => CoreArithmeticNs1252 y U ρ τ i → ArtinGaloisNs912 U ρ τ i → ∃ f : CoreArithmeticNs3204 y U ρ i → Fin c,
    ∀ c₁ c₂, f c₁ = f c₂ → ∃ φ : (AbelianHeightsNs14 g ℚ)ˣ, MatrixLinearNs442 c₁ c₂ φ.1 := fun D g => ⟨_, fun y U ρ τ i h z => by
  choose α hα using polynomial_rings_eq_lem_90 combinatoricsGraphDef_160 h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((CoreArithmeticNs742 U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (CoreArithmeticNs742 U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : CoreArithmeticNs742 U ρ i}, x ∈ Subalgebra.center ℚ (CoreArithmeticNs742 U ρ i) ↔ ∀ a ∈ CoreArithmeticNs742 U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := matrix_linear_eq_lem_9858 (matrix_linear_eq_of_card_lem_12 fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => matrix_linear_prop_lem_1556 (T := fun x : CoreArithmeticNs742 U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (InjMvpolyPolyStruct (S := (fun x => matrix_linear_prop_lem_860 ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (artinGaloisDef_1040 g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (matrix_linear_prop_lem_860 ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff core_arithmetic_eq_lem_23236] at n
        exact congrArg _ (sub_eq_zero.1 (d.polynomial_rings_dvd_of_mvpoly_poly_lem (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((matrix_linear_prop_lem_860 ℂ).toRatAlgHom.comp (CoreArithmeticNs742 U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => matrix_linear_prop_lem_860 ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (core_arithmetic_eq_lem_23236 e))
  have mem := fun c (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (CoreArithmeticNs742 U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (CoreArithmeticNs742 U ρ i).toSubmodule)
    ((CoreArithmeticNs742 U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : CoreArithmeticNs742 U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, polynomial_rings_not_lem_24⟩ := d.linear_recurrence_exists_of_matrix_lem_4 F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (matrix_linear_iff_lem_1280 _ _ _ _ _).2 (matrix_linear_mem_lem_1514 n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (matrix_linear_iff_lem_1280 _ _ _ _ _).2 ((polynomial_rings_not_lem_24 _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩

theorem artin_galois_le_lem_3078 (l1 : MatrixLinearNs2372.coefficientNorm) (abelianHeightsDef_526 : IsMatrixLinearMemPred40) (r1 : IsMatrixLinearEqPred1190) (combinatoricsGraphDef_160 : IsMatrixLinearExistsPred54) : CardStruct2 := fun D g => by
  classical
  obtain ⟨a, h1⟩ := linear_recurrence_prop_lem_30 combinatoricsGraphDef_160 D g
  refine ⟨a * ((2 + 1) ^ Fintype.card (artinGaloisDef_1040 g) ^ 2 + 1), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (artinGaloisDef_1040 g) ^ 2 + 1)) (R := fun c₁ c₂ : CoreArithmeticNs3204 y U ρ i => ∀ φ, MatrixLinearNs442 c₁ c₂ φ →
      matrix_linear_prop_lem_860 ℝ φ * artinGaloisDef_132 c₁.τ = artinGaloisDef_132 c₂.τ * matrix_linear_prop_lem_860 ℝ φ) matrix_linear_eq_lem_3112 fun o => by
    let T := fun j : AbelianHeightsNs14 g ℝ => j * j = -1 ∧ MatrixLinearNs442 o o (j - artinGaloisDef_132 o.τ) ∧
      ∀ b ∈ MatrixLinearNs1248 U ρ i, matrix_linear_prop_lem_860 ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * matrix_linear_prop_lem_860 ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using MatrixLinearNs442.combinatoricsGraphDef_12 z (CoreArithmeticNs1252.abs_mem_lem_250 h) ((IsSumEqZeroPred24 o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := matrix_linear_eq_lem_9858 (matrix_linear_prop_lem_1556 (T := T) (InjMvpolyPolyStruct (S := matrixInjDef '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) matrixInjDef) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff matrix_inj_eq_lem_32] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) matrixInjDef (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => matrix_inj_eq_lem_32 e)
    choose! u hu using fun c (p : ∃ φ : (AbelianHeightsNs14 g ℚ)ˣ, MatrixLinearNs442 o c φ.1) => show ∃ u : (AbelianHeightsNs14 g ℝ)ˣ, MatrixLinearNs442 o c u.1 from
      p.elim fun φ p => ⟨Units.map (matrix_linear_prop_lem_860 (ι := artinGaloisDef_1040 g) ℝ).toMonoidHom φ, p.matrix_linear_prop_lem_860 ℝ⟩
    have t : ∀ c, (∃ φ : (AbelianHeightsNs14 g ℚ)ˣ, MatrixLinearNs442 o c φ.1) → T ((u c)⁻¹.1 * artinGaloisDef_132 c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).core_arithmetic_eq_lem_90.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨submodule_le_lem_84.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (artinGaloisDef_132 _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := submodule_le_lem_84.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (abelianHeightsDef_526 _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.matrix_linear_mem_of_submodule_lem_232 c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (abelianHeightsDef_526 _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (coreArithmeticDef_1672 _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * artinGaloisDef_132 c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := MatrixLinearNs442.combinatoricsGraphDef_12 z (CoreArithmeticNs1252.abs_mem_lem_250 h) (((hu _ q).core_arithmetic_eq_lem_90.mul (s.matrix_linear_prop_lem_860 ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (matrix_linear_iff_lem_1280 (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩

end PureShimura.MatrixLinearNs1270
