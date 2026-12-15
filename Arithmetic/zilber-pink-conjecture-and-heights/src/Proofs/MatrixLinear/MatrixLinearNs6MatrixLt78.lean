import Proofs.CoreArithmetic.MatrixLinearNs6MatrixExistsPred248
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticEq
import Proofs.CoreArithmetic.CLogHeightFinrank
import Proofs.MatrixLinear.MatrixLinearNs2142MatrixLinearExists
import Proofs.PolynomialRings.PolynomialRingsNs58ConvexMeasureEq
import Proofs.PolynomialRings.PolynomialRingsNs58PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs6
open Matrix Complex PureShimura Set
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 IsMultiplicativeSpectrumPoint)
open OptimalSubvarieties (absDef_574)

theorem matrix_lt_lem_78 (g r : ℕ) : I • (1 : ArtinGaloisNs1088 (g + r)) ∈ absDef_574 g r := by
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : ArtinGaloisNs1088 (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r) = I • (1 : ArtinGaloisNs1088 g) from
    Matrix.ext fun i j => by simp [one_apply, (Fin.castAdd_injective g r).eq_iff]]
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : ArtinGaloisNs1088 g)).map im = 1 from Matrix.ext fun i j => by by_cases h : i = j <;> simp [one_apply, h]]
  exact PosDef.one

theorem artin_galois_exists_lem_962 (a : CoreArithmeticStruct268) {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : SchemesCurvesNs262 n} {ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} (p : PolynomialRingsNs1260 𝔲 D ρ)
    {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : ∃ μ, ArtinGaloisNs1958 ρ T μ := by
  obtain ⟨𝔭, q, s⟩ := (a.l.val_fld_3830 g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (artinGaloisDef_56 ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (p.IsMatrixLinearLePred72 A).1 ((q A).1 m)
    exact ⟨_, MatrixLinearNs2142.matrix_linear_eq_lem_4660 ρ x⟩) (s T h).1.2.2
  exact ⟨(2 * I)⁻¹ • x, h, by rw [map_smul, smul_inv_smul₀ (by simp), e]⟩

theorem matrix_linear_eq_lem_6144 {n : ℕ} (D : SchemesCurvesNs262 n) (Γ : Subgroup (matrixLinearDef_768 n)) (μ : IsPolynomialRingsEqPred490 n ℂ) : Eqv D Γ μ μ :=
  ⟨1, one_mem _, 0, zero_mem _, by
    rw [L.sum_eq_zero_lem_176, add_zero, mul_one, show (1 : matrixLinearDef_768 n).1.map (Int.cast : ℤ → ℂ) = 1 from L.matrix_eq_lem_1670, one_mulVec]⟩

theorem artin_galois_iff_lem_538 (a : CoreArithmeticStruct268) (matrix_linear_eq_lem_14106 : IsPolynomialRingsExistsPred314) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (pt : IsPolynomialRingsExistsPred100) (artin_galois_eq_lem_3910 : IsPolynomialRingsExistsPred442) (fr : MvpolyPolyCoeffStruct60) (c1 : SchemesCurvesNs34) (c2 : ArtinGaloisNs674) (mvpoly_poly_exists_lem_76 : IsMvpolyPolyCardExistsPred32) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) :
    IsMatrixExistsPred248 := fun g => by
  obtain ⟨M₀, M0, go⟩ := a.b.val_fld_284 g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 => ?_⟩
  obtain ⟨c, 𝒯, go⟩ := go M m0 m1
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c 𝒯 go
  obtain ⟨n, D, ρ, p⟩ := matrix_linear_eq_lem_14106 g r 𝔲 𝒟.symm
  choose! ε hε using fun T => artin_galois_exists_lem_962 a p (T := T)
  have u1 : ∀ {T μ}, ArtinGaloisNs1958 ρ T μ → ε T = μ := fun h => (complexAnalyticDef_134 n g r 𝔲 D ρ p ℂ).1
    (smul_right_injective _ (show 2 * I ≠ 0 by simp) ((hε _ h.1).2.symm.trans h.2))
  have core_arithmetic_eq_lem_20322 : ∀ {T T' μ}, ArtinGaloisNs1958 ρ T μ → ArtinGaloisNs1958 ρ T' μ → T = T' := fun h h' =>
    OptimalSubvarieties.ConvexMeasureNs386.matrix_linear_eq_lem_5806 (a.l.val_fld_5166 g r _ h.1).1 (a.l.val_fld_5166 g r _ h'.1).1 (h.2.trans h'.2.symm)
  have h₀ := hε _ (matrix_lt_lem_78 g r)
  generalize ε (I • 1) = μ₀ at h₀
  obtain ⟨p0, p1⟩ := pt n g r 𝔲 D ρ _ _ p h₀
  obtain ⟨Γ, ar, im⟩ := artin_galois_eq_lem_3910 n g r 𝔲 D ρ _ _ p h₀ (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (fun β h => ((coreArithmeticDef_2492.mem β).1 h).1)
    (coreArithmeticDef_2492.fin.imp fun G h β b => (h β b).2)
  replace c1 := c1 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace c2 := c2 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im 𝒟
  obtain ⟨e1, e2⟩ := mvpoly_poly_exists_lem_76 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace mvpolyPolyIdealDef_138 := (mvpolyPolyIdealDef_138 n D μ₀ p0 Γ ar).1
  have finrankDef_12 : ∀ T ∈ absDef_574 g r, ε T ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := fun T h => (p1 _).2 ⟨T, hε T h⟩
  have mvpolyPolyAbsDef_78 : InjOn ε (absDef_574 g r) := fun T h T' h' e => core_arithmetic_eq_lem_20322 (hε T h) (e ▸ hε T' h')
  have polynomial_rings_eq_lem_4404 : ∀ S ⊆ absDef_574 g r, ε '' S = {μ | ∃ T ∈ S, ArtinGaloisNs1958 ρ T μ} := fun S s => Set.ext fun μ =>
    ⟨fun ⟨T, t, e⟩ => ⟨T, t, e ▸ hε T (s t)⟩, fun ⟨T, t, e⟩ => ⟨T, t, u1 e⟩⟩
  have om : ∀ 𝔥 T, MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔥 T) ⊆ absDef_574 g r := by
    rintro 𝔥 T _ ⟨γ, b, T', t, rfl⟩
    exact OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l ((coreArithmeticDef_2492.mem γ).1 b).1 t.1
  refine ⟨n, D, μ₀, Γ, ε, p0, ar, ⟨finrankDef_12, mvpolyPolyAbsDef_78, fun μ m => ((p1 μ).1 m).imp fun T t => ⟨t.1, u1 t⟩⟩, (fr n g r 𝔲 D ρ _ _ p h₀).1,
    fun T h T' h' => (e1 T _ _ (hε T h)).trans ⟨fun ⟨T'', t, e⟩ => core_arithmetic_eq_lem_20322 e (hε T' h') ▸ t, fun t => ⟨T', t, hε T' h'⟩⟩,
    fun W w => ⟨?_, fun h => ?_⟩, ?_, fun S' s => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    refine (mvpolyPolyIdealDef_138 _).2 ⟨⟨{F ∈ IsNormAbsExistsPred8 D μ₀ | ∃ f ∈ 𝒮, ∀ T μ, ArtinGaloisNs1958 ρ T μ → F μ = f T}, fun F h => h.1, Set.ext fun μ => ⟨?_, fun h => ?_⟩⟩,
      Subset.antisymm ?_ fun μ h => ⟨μ, h, matrix_linear_eq_lem_6144 D Γ μ⟩⟩
    · rintro ⟨T, t, rfl⟩
      exact ⟨finrankDef_12 T t.1, fun F ⟨_, f, b, e⟩ => (e T _ (hε T t.1)).trans (t.2 f b)⟩
    · obtain ⟨T, t⟩ := (p1 μ).1 h.1
      refine ⟨T, ⟨t.1, fun f b => ?_⟩, u1 t⟩
      obtain ⟨F, k, e⟩ := c2 f (s b)
      exact (e T μ t).symm.trans (h.2 F ⟨k, f, b, e⟩)
    · rintro μ ⟨_, ⟨T, t, rfl⟩, e⟩
      obtain ⟨T', o, t'⟩ := (e1 T _ μ (hε T t.1)).1 e
      exact ⟨T', ⟨t'.1, fun f b => (OptimalSubvarieties.PolynomialRingsNs58.convex_measure_eq_zero_lem_1000 (s b) ((𝒟.sep T t.1 T' t'.1).2 o)).2 (t.2 f b)⟩, u1 t'⟩
  · have q := (((a.b.val_fld_6416 g r M c 𝒯 go 𝔲 𝒟).2.1 ⊤).2.1 W).2
    rw [Subfield.coe_top] at q
    refine q ⟨⟨{f ∈ MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (OptimalSubvarieties.co M) | ∀ T ∈ W, f T = 0}, fun f b => b.1, Set.ext fun T =>
      ⟨fun t => ⟨w t, fun f b => b.2 T t⟩, fun t => ?_⟩⟩, fun T t T' t' => ?_⟩
    · obtain ⟨𝒮, s, e⟩ := h
      refine (mvpolyPolyAbsDef_78.mem_image_iff w t.1).1 (e.ge ⟨finrankDef_12 T t.1, fun F b => ?_⟩)
      obtain ⟨𝒰, k, z⟩ := c1 F (s b)
      obtain ⟨μ, i, j⟩ := z.ge ⟨t.1, fun f o => t.2 f ⟨k o, fun Z y =>
        (z.le ⟨_, hε Z (w y), (e.le ⟨Z, y, rfl⟩).2 F b⟩).2 f o⟩⟩
      exact u1 i ▸ j
    · exact (mvpolyPolyAbsDef_78.mem_image_iff w t'.1).1 (((mvpolyPolyIdealDef_138 _).1 h).2.le ⟨_, ⟨T, t, rfl⟩, (e1 T _ _ (hε T (w t))).2
        ⟨T', ⟨1, one_mem _, T', t', (OptimalSubvarieties.core_arithmetic_eq_lem_248 _).symm⟩, hε T' t'.1⟩⟩)
  · rintro _ ⟨𝔥, T, b, k, rfl⟩
    exact ⟨om 𝔥 T, (e2 _).2 ⟨𝔥, T, b, k, polynomial_rings_eq_lem_4404 _ (om 𝔥 T)⟩⟩
  · obtain ⟨𝔥, T, b, k, rfl⟩ := (e2 S').1 s
    exact ⟨_, ⟨𝔥, T, b, k, rfl⟩, polynomial_rings_eq_lem_4404 _ (om 𝔥 T)⟩

theorem matrix_linear_eq_lem_5352 (d : IsMatrixExistsPred248) (H : ZilberPink) : OptimalSubvarieties.IsArtinGaloisEqPred1498 OptimalSubvarieties.CoreArithmeticNs186 := fun g => by
  obtain ⟨M₀, M0, d⟩ := d g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 V v _ => ?_⟩
  obtain ⟨n, D, μ₀, Γ, ε, p, ar, b, -, -, c, s1, s2⟩ := d M m0 m1 r 𝔲 𝒟
  have k : ∀ W ⊆ absDef_574 g r, W = absDef_574 g r ∩ ε ⁻¹' (ε '' W) := fun W w =>
    ((inter_comm _ _).trans (b.injOn.preimage_image_inter w)).symm
  refine (C.core_arithmetic_eq_lem_6820 (𝓕 := 𝒟.polynomial_rings_iff_lem_218) (S := 𝒟.PolynomialRingsNs272) (R := fun p q => q ∈ absDef_574 g r ∧ Eqv D Γ (ε p) (ε q)) b.image_eq
    (fun W w => (c _ inter_subset_left).2 ?_) (fun W w => ?_) (fun W => ⟨fun w => ⟨_, (s1 W w).2, k W (s1 W w).1⟩, ?_⟩)
    (fun _ _ _ => Iff.rfl) (H n D μ₀ Γ p ar)).2.1 V v
  · rwa [image_inter_preimage, b.image_eq, inter_eq_right.2 (w.elim fun T t => t.2.le.trans (sep_subset _ _))]
  · have u : W ⊆ absDef_574 g r := w.elim fun T t => t.2.le.trans (sep_subset _ _)
    exact ⟨_, (c W u).1 w, k W u⟩
  · rintro ⟨W', w, rfl⟩
    obtain ⟨S, u, rfl⟩ := s2 W' w
    exact k S (s1 S u).1 ▸ u

theorem matrix_linear_eq_lem_9608 (matrix_linear_prop_lem_1742 : OptimalSubvarieties.IsMatrixLinearEqPred968) (polynomial_rings_prop_lem_254 : OptimalSubvarieties.PolynomialRingsNs58.IsPolynomialRingsEqPred406) (d : IsMatrixExistsPred248) : IsCoreArithmeticIffPred18 := fun H => ⟨matrix_linear_prop_lem_1742 (matrix_linear_eq_lem_5352 d H), polynomial_rings_prop_lem_254 (matrix_linear_eq_lem_5352 d H)⟩
end MixedShimura.MatrixLinearNs6
