import Proofs.CoreArithmetic.MatrixLinearNs1124LinIndepEq
import Proofs.ArtinGalois.MatrixLinearNs1124MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1124MatrixLinearMem
import Proofs.ArtinGalois.ArtinGaloisNs1064NormEq392
import Proofs.ArtinGalois.ALinearRecurrenceNs94
import Proofs.ArtinGalois.CoreArithmeticNs3844MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsEqPart7
import Proofs.ArtinGalois.FArtinGalois2266

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1124
open Matrix Polynomial PureShimura.L PureShimura.LT.A IntermediateField

theorem IsConvexMeasureIffPred14 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {c : ℂ} (h : ∀ σ : LinearRecurrenceNs94, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K :=
  MatrixLinearNs2372.CoreArithmeticNs3844.finrank_abs_zmod_ne_zero_lem (MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770) (K := K.toSubfield) (Module.finBasis ℚ K).equivFun.injective.countable h
theorem submodule_matrix_mem_lem_18 {n : ℕ} {U : MatrixLinearNs1520 n} {x} (σ : LinearRecurrenceNs94) (h : x ∈ core_arithmetic_le_lem U) : S σ x ∈ core_arithmetic_le_lem U :=
  convex_measure_iff_lem_52.2 fun φ => convex_measure_iff_lem_52.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap)
theorem core_arithmetic_eq_lem_8922 {D : PolynomialRingsNs280} {E} (p : Top.CoreArithmeticNs228 D E) (q : MatrixLinearNs1928 D.L.c) : ∃ θ : ℂ, IsIntegral ℚ θ ∧
    (∀ b ∈ E, star b = b → ∃ s : ℚ[X], aeval θ s = b) ∧ ∃ ω : CoreArithmeticNs1920 D.n ℚ, (∀ x, ω * ad D.L ℚ x = ad D.L ℚ x * ω) ∧
      aeval ω (minpoly ℚ θ) = 0 ∧ ∀ (μ : ℂ) v, v ≠ 0 → ω.map (algebraMap ℚ ℂ) *ᵥ v = μ • v → ∃ σ : LinearRecurrenceNs94, σ θ = μ := by
  obtain ⟨θ, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := norm_lt_of_prime_lem p.cm
  have it : IsIntegral ℚ θ := t2.tower_top
  refine ⟨θ, it, fun b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 => ?_, ?_⟩
  · have := adjoin.finiteDimensional it
    exact (Algebra.adjoin_singleton_eq_range_aeval ℚ θ).le ((adjoin_simple_toSubalgebra_of_isAlgebraic it.isAlgebraic).le
      (IsConvexMeasureIffPred14 ℚ⟮θ⟯ fun σ a => matrix_linear_lt_lem_352 σ (.refl ℂ) (a θ (mem_adjoin_simple_self ℚ θ)) b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406))
  let T : ℂ → Set (IsPolynomialRingsEqPred490 D.n ℂ) := fun μ => {v | ∃ j σ, ∃ x ∈ CoreArithmeticNs2152 D.L (p.P j).e (p.P j).f, σ θ = μ ∧ v = S σ x}
  have z : ∀ i j, i ≠ j → ∀ x ∈ core_arithmetic_le_lem (p.U i), ∀ y ∈ core_arithmetic_le_lem (p.U j), matrixSumDef_6 D.L.c ℂ x *ᵥ y = 0 := fun i j n x a y b =>
    linear_recurrence_eq_zero_of_matrix_lem_4 (fun y r => q.matrix_linear_eq_lem_2540 (linear_recurrence_eq_zero_of_matrix_lem_4 (fun x s => by rw [← matrix_sum_eq_lem_132, deriv_norm_integral_le_lem_2]; exact matrix_linear_iff_lem_1120.1 (p.sum.2 i j n s) y r)
      (linear_recurrence_mem_lem_66.2 (convex_measure_iff_lem_52.1 a)))) (linear_recurrence_mem_lem_66.2 (convex_measure_iff_lem_52.1 b))
  have m : ∀ j σ, ∀ x ∈ CoreArithmeticNs2152 D.L (p.P j).e (p.P j).f, S σ x ∈ Submodule.span ℂ (⋃ μ, T μ) := fun j σ x a =>
    Submodule.subset_span (Set.mem_iUnion.2 ⟨_, j, σ, x, a, rfl, rfl⟩)
  have sub : Lie.Sub D.L (Submodule.span ℂ (⋃ μ, T μ)) := fun x a y b =>
    (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap ((B D.L).flip y))).2 (fun x a' =>
      (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap (B D.L x))).2 (fun y b' => by
        obtain ⟨_, i, σ, x, a, -, rfl⟩ := Set.mem_iUnion.1 a'
        obtain ⟨_, j, ρ, y, b, -, rfl⟩ := Set.mem_iUnion.1 b'
        change B D.L (S σ x) (S ρ y) ∈ Submodule.span ℂ (⋃ μ, T μ)
        rcases eq_or_ne i j with rfl | n
        · rw [← artin_galois_eq_lem_2548 ρ (S σ x), ← matrix_eq_lem_1498]
          exact m i ρ _ (polyIdealPrimeDef _ (submodule_matrix_mem_lem_18 _ (submodule_matrix_mem_lem_18 _ (submodule_le_lem_98 _ a))) b)
        · exact (congrArg (· ∈ _) (z i j n _ (submodule_matrix_mem_lem_18 _ (submodule_le_lem_98 _ a)) _ (submodule_matrix_mem_lem_18 _ (submodule_le_lem_98 _ b)))).mpr (zero_mem _)) b) a
  obtain ⟨ω, P, P', d, e, f, g, c⟩ := q.cen T (top_unique fun v _ => combinatorics_graph_le_lem_722 (K := ℚ) (U := ⊤) (W := .span ℂ (⋃ μ, T μ)) (fun x _ =>
    (iSup_le fun j x a => gen (p.P j) sub (fun σ i => m j σ _ (submodule_mem_lem_332 i)) (convex_measure_iff_lem_52.2 (linear_recurrence_mem_lem_66.1 (norm_abs_le_of_exp_lem a))) : ⨆ j, p.U j ≤
      ((Submodule.span ℂ (⋃ μ, T μ)).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)) (p.sum.1.ge trivial))
      (linear_recurrence_mem_lem_66.2 fun _ => trivial)) (by
    rintro _ _ n _ ⟨i, σ, x, a, rfl, rfl⟩ _ ⟨j, ρ, y, b, rfl, rfl⟩
    rcases eq_or_ne i j with rfl | n'
    · exact (det_eq_lem_342 (p.P i)).polynomialRingsDef_124 (p.core_arithmetic_eq_lem_18274 i).1 (fun r => n (r θ t1 matrix_linear_le_lem_2088)) a b
    · exact z i j n' _ (submodule_matrix_mem_lem_18 _ (submodule_le_lem_98 _ a)) _ (submodule_matrix_mem_lem_18 _ (submodule_le_lem_98 _ b)))
  have r : ∀ τ : LinearRecurrenceNs94, ω.map τ = ω := fun τ => matrix_abs_iff_lem_16 (P := P.map τ) (P' := P'.map τ) (by rw [← Matrix.map_mul, e]; simp) fun i => by
    obtain ⟨j, σ, x, a, b, s⟩ := f i
    exact (artin_galois_eq_of_matrix_lem_80 τ _ ω).symm.trans ((congrArg _ (g _ _ (f i))).trans ((artin_galois_eq_lem_8172 τ _ _).trans
      (g _ _ ⟨j, σ.trans τ, x, a, congrArg τ b, congrArg (S τ) s⟩).symm))
  choose w hw using fun i j => mem_bot.1 (IsConvexMeasureIffPred14 ⊥ fun τ _ => congrFun₂ (r τ) i j)
  obtain rfl : (of w).map (algebraMap ℚ ℂ) = ω := Matrix.ext hw
  have h := (surj_integral_eq_lem _ _ _).2 fun i => g _ _ (f i)
  have u := @Matrix.map_injective (Fin D.n) (Fin D.n) _ _ _ (algebraMap ℚ ℂ).injective
  refine ⟨of w, fun x => u (Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)), u ((poly_eq_lem_54 _ _ _).trans
    (((separable_iff_lem_6 e h).2 fun i => ?_).trans (Matrix.map_zero _ (map_zero _)).symm)), fun μ v a b => ?_⟩
  · exact matrix_sum_eq_lem_132 (c := D.L.c) (algebraMap ℚ ℂ) x ▸ c _
  · obtain ⟨j, σ, x, a, b, s⟩ := f i
    rw [eval_map_algebraMap, ← b]
    exact (aeval_algHom_apply σ.toRingHom.toRatAlgHom θ _).trans (by rw [minpoly.aeval, map_zero])
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (show P' *ᵥ v ≠ 0 from fun s => a (by rw [← one_mulVec v, ← e, ← mulVec_mulVec, s, mulVec_zero]))
    obtain ⟨j, σ, x, -, s, -⟩ := f i
    exact ⟨σ, s.trans (co e h b hi)⟩
theorem core_arithmetic_prop_lem_2490 (r : ℕ) [Fact r.Prime] : ∃ j : PadicAlgCl r →+* ℂ, ∀ σ : LinearRecurrenceNs94, ∃ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν ∧ ν r < 1 ∧
    ∀ a, ν (σ.symm.toRingHom.comp j a) = ‖a‖ := by
  obtain ⟨j⟩ := ArtinGaloisNs1064.ArtinGaloisNs2094.prime_spectrum_ideal_norm_ideal_le_lem_2 r
  refine ⟨j.symm.toRingHom.comp (ArtinGaloisNs1064.ArtinGaloisNs2094.co r), fun σ => ⟨(NormedField.toAbsoluteValue ℂ_[r]).comp (f := (σ.trans j).toRingHom)
    (σ.trans j).injective, fun a b => (congrArg norm (map_add (σ.trans j) a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ((congrArg norm ((map_natCast (σ.trans j) r).trans (map_natCast (ArtinGaloisNs1064.ArtinGaloisNs2094.co r) r).symm)).trans (ArtinGaloisNs1064.ArtinGaloisNs2094.norm_eq_lem_392 r _)).trans_lt ?_,
    fun a => (congrArg norm ((σ.trans j).apply_symm_apply (ArtinGaloisNs1064.ArtinGaloisNs2094.co r a))).trans (ArtinGaloisNs1064.ArtinGaloisNs2094.norm_eq_lem_392 r a)⟩⟩
  rw [← map_natCast (algebraMap ℚ_[r] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {D : PolynomialRingsNs280} {U E} (q : MatrixLinearNs1928 D.L.c) (f : Top.PolynomialRingsNs232 D U) (p : Top.CoreArithmeticNs228 D E) (r : ℕ) [Fact r.Prime]
    (prod_mem_of_submodule_lem_12 : Top.ConvexMeasureNs1308 r (Module.finrank ℚ U) E) : CoreArithmeticNs1450.ContainsSpecialLinear D r U := by
  obtain ⟨θ, it, t1, ω, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := core_arithmetic_eq_lem_8922 p q
  obtain ⟨j, hj⟩ := core_arithmetic_prop_lem_2490 r
  refine q.matrix_linear_mem_of_mvpoly_poly_lem_134 (k := PadicAlgCl r) f.2 f.1 abelianHeightsDef_260 (minpoly.irreducible it).separable complexAnalyticDef_38 fun μ v v0 e g g1 g2 α z => ?_
  obtain ⟨σ, hσ⟩ := complexAnalyticDef_128 (j μ) (j ∘ v) (fun t => v0 (funext fun i => (map_eq_zero j).1 (congrFun t i))) (by
    rw [show ω.map (algebraMap ℚ ℂ) = ((ω.map (algebraMap ℚ ℚ_[r])).map (algebraMap _ (PadicAlgCl r))).map j by ext; simp, ← matrix_ne_zero_lem_2, e]
    exact funext fun _ => map_mul j _ _)
  obtain ⟨ν, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := hj σ
  refine matrix_linear_eq_of_nat_deg_norm_lem _ ν convexMeasureDef_106 μ (fun g g1 g2 x x0 ε ε0 => ?_) g1 g2 z
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := prod_mem_of_submodule_lem_12 ν n1 polynomial_rings_not_lem_24 g g1 g2 x x0 ε ε0
  obtain ⟨s, rfl⟩ := t1 b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  exact ⟨s, by rwa [show σ.symm.toRingHom.comp j μ = θ from (congrArg σ.symm hσ.symm).trans (σ.symm_apply_apply θ)]⟩
theorem artin_galois_eq_lem_978 : CoreArithmeticNs1450.IsPrimeExistsPred156 := fun _ U ⟨f, _, p, _, r, hr, matrix_linear_le_lem_238, prod_mem_of_submodule_lem_12⟩ =>
  have := Fact.mk hr
  ⟨r, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, matrix_linear_mem_of_mvpoly_poly_lem_134 (core_arithmetic_eq_lem_5738 hy) f p r prod_mem_of_submodule_lem_12⟩⟩

end PureShimura.MatrixLinearNs1124
