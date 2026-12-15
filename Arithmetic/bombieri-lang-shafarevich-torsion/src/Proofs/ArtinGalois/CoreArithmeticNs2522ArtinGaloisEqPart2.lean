import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisEq
import Proofs.AbelianHeights.CoreArithmeticNs2522SubmoduleMem432

namespace CoreArithmeticNs2522

open ArtinGaloisNs2628 ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : CombinatoricsGraphNs30 g k C Γ)

theorem CombinatoricsGraphNs30.artin_galois_eq_lem_7086 {n : ℕ} (n₀ : n ≠ 0) : ∃ Y : CombinatoricsGraphNs30 g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : V (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : V (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.absDef_314,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by rw [PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • polynomial_rings_ne_zero_of_matrix_abs_lem l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, artin_galois_prop_lem_1672, period, law⟩ := X.conjugate σ
    refine ⟨F, artin_galois_prop_lem_1672, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q => (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ _))

theorem CombinatoricsGraphNs30.artin_galois_eq_zero_lem_510 {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (convex_measure_exists_lem_240 X.Ω a)) :
    (∀ z, u z = 0 → z ∈ matrixMatrixDef_12 X.Ω) ∧ ∀ z ∈ matrixMatrixDef_12 X.Ω, k • u z = 0 := by
  have schemes_curves_exists_of_inj_lem (m : ConvexMeasureNs60 g → ℤ) :
      convex_measure_exists_lem_240 X.Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, CoreArithmeticNs1168.K.convex_measure_exists_lem_240]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (schemes_curves_exists_of_inj_lem (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (schemes_curves_exists_of_inj_lem m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem CombinatoricsGraphNs30.abs_exists_lem_414 (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.matrix_linear_prop_lem_16 b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : ex (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← matrix_exists_lem_124, PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) 1 (by push_cast; field_simp; ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * matrixMatrixDef_44 M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.artin_galois_exists_lem_120 M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨ex (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast, ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {F : SchemesCurvesNs684 A e g}
  {X : CombinatoricsGraphNs30 g k (SchemesCurvesGaloisNs4.ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))}

omit [NumberField K] in
private theorem SchemesCurvesNs684.AbelianHeightsNs8.artin_galois_eq_zero_lem_564 (c : F.AbelianHeightsNs8 X) {N : ℕ} (N₀ : N ≠ 0) : ∃ S : Finset AlgebraicNumbers,
    ∀ σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 → X.action σ y = y := by
  obtain ⟨S, hS⟩ := PolynomialRingsNs606.core_arithmetic_mem_lem_1274 (s := {P | N • P = 0}) (PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 (IsNormLePred22 A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.convex_measure_le_lem_3732 N₀ hy
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_7928 e σ.1
  let s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.abelian_heights_eq_lem_2238 (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem SchemesCurvesNs684.AbelianHeightsNs8.artin_galois_exists_lem_452 (c : F.AbelianHeightsNs8 X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.CombinatoricsGraphNs2 M B ω ∧ ∀ b, X.MatrixLinearNs2268 M B (κ • X.matrix_linear_prop_lem_16 b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (κ * X.matrix_linear_prop_lem_16 b x) = κ * X.matrix_linear_prop_lem_16 b x := by
  obtain ⟨S, hS⟩ := c.artin_galois_eq_zero_lem_564 (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.artin_galois_eq_zero_lem_510 (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (u := F.exp) F.dim_eq
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩ X.absDef_314 hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have finrankDef_12 := eq ▸ Y.finrankDef_12
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (abelian_heights_ne_zero_of_matrix_lem_6 X.absDef_314 even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.artin_galois_prop_lem_704 M₀ d finrankDef_12 n₀ b (x := x) m₀
  have fin := X.abs_exists_lem_414 M₀ d (matrixMatrixDef_44 M X.Ω b₀)⁻¹
  generalize hW : {z | ∃ b x, X.map (M • x) = 0 ∧ z = (matrixMatrixDef_44 M X.Ω b₀)⁻¹ * X.matrix_linear_prop_lem_16 b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (matrixMatrixDef_44 M X.Ω b₀)⁻¹ * X.matrix_linear_prop_lem_16 b x ∈ W := hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ := artin_galois_eq_of_discr_finrank_lem (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ := ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (matrixMatrixDef_44 M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by omega)),
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b => ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl, ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩

end CoreArithmeticNs2522
