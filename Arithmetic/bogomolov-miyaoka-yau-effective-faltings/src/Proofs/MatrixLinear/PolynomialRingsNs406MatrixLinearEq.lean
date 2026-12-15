module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyIdeal
public import Proofs.PolynomialRings.PolynomialRingsNs406PolynomialRingsEq
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs406
open MvPolynomial Arithmetic2.AmpleCotangent

private theorem matrix_linear_eq_of_mvpoly_poly_lem_290 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem sum_eq_of_lin_indep_lem {k : Type} [Field k] {n g : ℕ} {e : Fin n → Fin g → k}
    (he : LinearIndependent k e) :
    ∃ lam : Fin g → Fin n → k, ∀ i j, ∑ a, e i a * lam a j = if i = j then 1 else 0 := by
  classical
  let f : (Fin n → k) →ₗ[k] (Fin g → k) := Fintype.linearCombination k e
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.1 he c (by simpa [f, Fintype.linearCombination_apply] using hc) i
  obtain ⟨g', hg'⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun a j => g' (Pi.single a 1) j, fun i j => ?_⟩
  have h1 : e i = ∑ a, e i a • (Pi.single a (1 : k) : Fin g → k) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : e i = f (Pi.single i 1) := by
    simp [f, Fintype.linearCombination_apply, Pi.single_apply]
  have h3 : g' (e i) = Pi.single i 1 := by
    rw [h2, ← LinearMap.comp_apply, hg', LinearMap.id_apply]
  have h4 : ∑ a, e i a * g' (Pi.single a 1) j = g' (e i) j := by
    conv_rhs => rw [h1]
    simp [map_sum, map_smul, Finset.sum_apply]
  rw [h4, h3, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private def mvpolyPolyDef_308 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (z : Fin (n + 1) → K) (b : Fin (n + 1))
    (q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k) (D : Derivation k K K) : K :=
  ∑ l, aeval (fun j => z j / z b) (q l) * D (z l / z b)

private theorem sum_eq_of_mvpoly_poly_lem_38 {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ}
    (B : Module.Basis (Fin m) K (Derivation k K K)) (D : Derivation k K K) (z : Fin (n + 1) → K) (b : Fin (n + 1))
    (q : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k) :
    mvpolyPolyDef_308 z b q D = ∑ j, B.repr D j * mvpolyPolyDef_308 z b q (B j) := by
  have hΔ : ∀ t, D t = ∑ j, B.repr D j * B j t := fun t => by
    have h := congrArg (fun D' : Derivation k K K => (D' : K →ₗ[k] K) t) (B.sum_repr D)
    simp only [Derivation.coe_sum_linearMap, LinearMap.sum_apply,
      Derivation.coe_smul_linearMap, LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul] at h
    exact h.symm
  simp only [mvpolyPolyDef_308, hΔ, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem sum_eq_of_mvpoly_poly_lem_58 {k L : Type} [Field k] [Field L] [Algebra k L] {n q : ℕ}
    (z Y : Fin (n + 1) → L) (P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k)
    (Q : Fin q → Fin (n + 1) → MvPolynomial (Fin (n + 1)) k) (κ : Fin q → k) :
    ∑ l, aeval z (P l - ∑ a, C (κ a) * Q a l) * Y l =
      ∑ l, aeval z (P l) * Y l - ∑ a, algebraMap k L (κ a) * ∑ l, aeval z (Q a l) * Y l := by
  simp only [map_sub, map_sum, map_mul, aeval_C, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring

private theorem matrix_linear_prop_lem_146 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {ζ : Fin (n + 1) → K} {o : Fin (n + 1)} (ho : ζ o ≠ 0) {f : K}
    (hf : ∀ b, ζ b ≠ 0 → f ∈ Algebra.adjoin k (Set.range fun l => ζ l / ζ b)) : IsAlgebraic k f := by
  classical
  by_contra hna
  have hnot : f ∉ (integralClosure k K).toSubring := fun h => hna (IsIntegral.isAlgebraic h)
  haveI : IsIntegrallyClosedIn (integralClosure k K).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure k K) K)
  obtain ⟨V, h_subset_hyp_124, h_cont_hyp_40⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  have hk : ∀ t : k, algebraMap k K t ∈ V := fun t =>
    h_subset_hyp_124 (show algebraMap k K t ∈ (integralClosure k K).toSubring from isIntegral_algebraMap)
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => V.valuation (ζ l)) ⟨o, Finset.mem_univ _⟩
  have hvo : V.valuation (ζ o) ≠ 0 := (Valuation.ne_zero_iff _).2 ho
  have h_mem_hyp_2364 : ζ b ≠ 0 := by
    intro h0
    have h1 := hb o (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact hvo (le_antisymm h1 zero_le')
  have hmem : ∀ l, ζ l / ζ b ∈ V := by
    intro l
    rw [← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hb l (Finset.mem_univ _)) zero_le'
  exact h_cont_hyp_40 (Algebra.adjoin_induction (p := fun x _ => x ∈ V) (fun x hx => by obtain ⟨l, rfl⟩ := hx; exact hmem l)
    hk (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem hx hy) (hf b h_mem_hyp_2364))

private theorem artin_galois_mem_of_ideal_lem_2 (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)}
    {ζ : Fin (S.r + 1) → K} (hζ : S.ω.IsMvpolyPolyEqZeroPred o ζ) {f : K} (matrix_eq_lem_2288 : IsAlgebraic S.k f)
    (hf : ∀ b, ζ b ≠ 0 → f ∈ Algebra.adjoin S.k (Set.range fun l => ζ l / ζ b)) :
    f ∈ Set.range (algebraMap S.k K) := by
  classical
  let P₀ : S.ω.CoreArithmeticNs62 S.k := (0 : S.G.CoreArithmeticNs62 S.k)
  obtain ⟨b, e, he, hPe⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous P₀
  obtain ⟨u, hu, hxu⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hPe (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P₀)
  have h_mem_hyp_1406 : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (N : ℕ), q.IsHomogeneous N → aeval ζ q = 0 →
      aeval e q = 0 := fun q N hq h0 => by
    have h1 := hζ.2.2 S.k P₀ q N hq h0
    rw [hxu, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero] at h1
    exact h1.resolve_left (pow_ne_zero _ hu)
  have hb : ζ b ≠ 0 := fun h0 => by
    have h1 := h_mem_hyp_1406 (X b) 1 (isHomogeneous_X _ _) (by rw [aeval_X, h0])
    rw [aeval_X, he.2.1] at h1
    exact one_ne_zero h1
  have hfb := hf b hb
  rw [Algebra.adjoin_range_eq_range_aeval] at hfb
  obtain ⟨a, ha⟩ := hfb
  replace ha : aeval (fun l => ζ l / ζ b) a = f := ha
  have hint := matrix_eq_lem_2288.isIntegral
  let A : MvPolynomial (Fin (S.r + 1)) S.k := Polynomial.aeval a (minpoly S.k f)
  have hA : aeval (fun l => ζ l / ζ b) A = 0 := by
    change aeval (fun l => ζ l / ζ b) (Polynomial.aeval a (minpoly S.k f)) = 0
    rw [← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (aeval (fun l => ζ l / ζ b) a) (minpoly S.k f) = 0
    rw [ha, minpoly.aeval]
  obtain ⟨A', h_step_hyp_46054, h_step_hyp_16604⟩ := mvpoly_poly_eq_lem_2184 A b A.totalDegree le_rfl
  have h_step_hyp_38572 : aeval ζ A' = 0 := by
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ζ = ζ b • (fun l => ζ l / ζ b) := funext fun l => by
      simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hb]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, polynomial_rings_eq_of_mvpoly_poly_lem_662 h_step_hyp_46054, h_step_hyp_16604 K _ (by simp [hb]), hA, mul_zero]
  have h_step_hyp_44916 : aeval e A = 0 := by
    rw [← h_step_hyp_16604 S.k e he.2.1]
    exact h_mem_hyp_1406 A' _ h_step_hyp_46054 h_step_hyp_38572
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval (aeval e a) (minpoly S.k f) = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact h_step_hyp_44916
  have IsPolyCoeffNatDegLePred6 := Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible hint)
    (x := aeval e a) (by simpa [Polynomial.IsRoot, Polynomial.coe_aeval_eq_eval] using witt_subspace_prop_of_mvpoly_poly_lem_138)
  have hq : (minpoly S.k f).leadingCoeff = 1 := minpoly.monic hint
  have hx : Polynomial.aeval f (minpoly S.k f) = 0 := minpoly.aeval _ _
  rw [Polynomial.eq_X_add_C_of_degree_eq_one IsPolyCoeffNatDegLePred6, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx
  exact ⟨-(minpoly S.k f).coeff 0, by rw [map_neg]; exact hx.symm⟩

theorem matrix_linear_exists_of_mvpoly_poly_lem_20 (h_step_hyp_23014 : MvpolyPolyStruct256) (hT : IsMvpolyPolyEqZeroPred16) (S : MatrixLinearNs708)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K}
    (hζ : S.ω.IsMvpolyPolyEqZeroPred o ζ) {m : ℕ} {ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k} (h_le_hyp_12318 : Homogeneous2 ρ₁)
    (h_step_hyp_50860 : S.IsMvpolyPolyIdealIffPred12 ρ₁) {p : ℕ} {c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k}
    (hc : S.IsMvpolyPolyPropPred26 ρ₁ c) :
    ∃ (κ : Fin p → Fin S.ω.g → S.k) (μ : Fin S.ω.g → Fin p → S.k), ∀ (L : Type) [Field L] [Algebra S.k L]
      (x y : Fin (S.r + 1) → L) (b : Fin (S.r + 1)), Tangent2 ρ₁ x y → x b = 1 → y b = 0 →
      (∀ i, ∑ l, aeval x (c i b l) * y l = ∑ a, algebraMap S.k L (κ i a) * ∑ l, aeval x (S.ω.c a b l) * y l) ∧
      ∀ a, ∑ l, aeval x (S.ω.c a b l) * y l = ∑ i, algebraMap S.k L (μ a i) * ∑ l, aeval x (c i b l) * y l := by
  classical
  obtain ⟨Φ⟩ := h_step_hyp_23014 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed K o ζ hζ
  obtain ⟨μ, hμ⟩ := hc
  have h_step_hyp_19058 : ζ o = 1 := hζ.1.2.1
  have h_ne_zero_hyp_2020 : ζ o ≠ 0 := by rw [h_step_hyp_19058]; exact one_ne_zero
  let Ω := AlgebraicClosure K
  let h_step_hyp_32544 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := h_step_hyp_32544.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (h_step_hyp_32544.commutes c).symm
  have hcomp : ∀ (z : Fin (S.r + 1) → K) (q : MvPolynomial (Fin (S.r + 1)) S.k),
      aeval (fun l => algebraMap K Ω (z l)) q = algebraMap K Ω (aeval z q) := fun z q =>
    matrix_linear_eq_of_mvpoly_poly_lem_290 (IsScalarTower.toAlgHom S.k K Ω) z q
  have h_step_hyp_61992 : ∀ (D : Derivation S.k K K) (b : Fin (S.r + 1)), ζ b ≠ 0 →
      (∀ a, algebraMap K Ω (mvpolyPolyDef_308 ζ b (S.ω.c a b) D) =
        ∑ i, μ a i • algebraMap K Ω (mvpolyPolyDef_308 ζ b (c i b) D)) ∧
      ∀ i b', ζ b' ≠ 0 → mvpolyPolyDef_308 ζ b (c i b) D = mvpolyPolyDef_308 ζ b' (c i b') D := by
    intro D b hb
    obtain ⟨D₁, h_le_hyp_11480⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (E := S.k) (C := K) (K := Ω) D
    have hE : ∀ f : S.E, D₁ (algebraMap S.E Ω f) = 0 := fun f =>
      MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 D₁ (Algebra.IsAlgebraic.isAlgebraic (R := S.k) f).algebraMap
    obtain ⟨h_step_hyp_14714, h_witt_eq_hyp_12⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := S.k) (C := S.E) (K := Ω) D₁ hE
    have h_coeff_ne_zero_hyp_14 : ∀ t : K, h_step_hyp_14714 (algebraMap K Ω t) = algebraMap K Ω (D t) := fun t => by rw [h_witt_eq_hyp_12, h_le_hyp_11480]
    have hconv : ∀ (z : Fin (S.r + 1) → K) (q : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k),
        ∑ l, aeval (fun j => algebraMap K Ω (z j)) (q l) * h_step_hyp_14714 (algebraMap K Ω (z l)) =
          algebraMap K Ω (∑ l, aeval z (q l) * D (z l)) := fun z q => by
      simp only [hcomp, h_coeff_ne_zero_hyp_14, map_sum, map_mul]
    have hxb : algebraMap K Ω (ζ b / ζ b) = 1 := by rw [div_self hb, map_one]
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (fun l => ζ l / ζ b) = (ζ b)⁻¹ • ζ := funext fun l => by simp [div_eq_inv_mul]
    have h_step_hyp_63056 : ∀ i, aeval (fun l => algebraMap K Ω (ζ l / ζ b)) (S.ρ i) = 0 := fun i => by
      obtain ⟨e, he⟩ := S.homogeneous i
      rw [hcomp (fun l => ζ l / ζ b), polynomial_rings_eq_of_mvpoly_poly_lem_560, polynomial_rings_eq_of_mvpoly_poly_lem_662 he, hζ.1.2.2 i, mul_zero, map_zero]
    have hx0 : (fun l => algebraMap K Ω (ζ l / ζ b)) ≠ 0 := fun h => by
      have h1 := congrFun h b
      rw [hxb] at h1
      exact one_ne_zero h1
    have h_eq_hyp_2428 := (polynomial_rings_iff_lem_34 S hΛ h_le_hyp_12318 h_step_hyp_50860 hx0).1 h_step_hyp_63056
    obtain ⟨-, hD⟩ := hμ Ω b (fun l => algebraMap K Ω (ζ l / ζ b)) (hΛ b) hxb h_eq_hyp_2428
    obtain ⟨h1, h2⟩ := hD h_step_hyp_14714
    refine ⟨fun a => ?_, fun i b' hb' => ?_⟩
    · have h := h1 a
      simp only [PolynomialRingsNs1216.value_2, hconv] at h
      exact h
    · have hq : ∀ j, algebraMap K Ω (ζ j / ζ b) / algebraMap K Ω (ζ b' / ζ b) =
          algebraMap K Ω (ζ j / ζ b') := fun j => by
        rw [← map_div₀]
        congr 1
        field_simp
      have h := h2 i b' ((map_ne_zero _).2 (div_ne_zero hb' hb))
      simp only [mvpolyPolyDef_402, hΛ b', Finset.notMem_empty, if_false, hq, hconv] at h
      exact (algebraMap K Ω).injective h
  have h_step_hyp_15584 : ∀ D i b, ζ b ≠ 0 → mvpolyPolyDef_308 ζ b (c i b) D = mvpolyPolyDef_308 ζ o (c i o) D := fun D i b hb =>
    ((h_step_hyp_61992 D o h_ne_zero_hyp_2020).2 i b hb).symm
  have h_step_hyp_44912 : ∀ D a b, ζ b ≠ 0 → mvpolyPolyDef_308 ζ b (S.ω.c a b) D = mvpolyPolyDef_308 ζ o (S.ω.c a o) D := by
    intro D a b hb
    apply (algebraMap K Ω).injective
    rw [(h_step_hyp_61992 D b hb).1 a, (h_step_hyp_61992 D o h_ne_zero_hyp_2020).1 a]
    exact Finset.sum_congr rfl fun i _ => by rw [(h_step_hyp_61992 D b hb).2 i o h_ne_zero_hyp_2020]
  have hW : ∀ j a, mvpolyPolyDef_308 ζ o (S.ω.c a o) (Φ.D j) = algebraMap S.k K (Φ.e j a) := by
    intro j a
    rw [← Φ.tensor_liouville_eq_lem_180 j a]
    simp only [mvpolyPolyDef_308, PolynomialRingsNs1216.value_2, h_step_hyp_19058, div_one]
  have hf : ∀ i j, ∃ F : S.k, mvpolyPolyDef_308 ζ o (c i o) (Φ.D j) = algebraMap S.k K F := by
    intro i j
    have hadj : ∀ b, ζ b ≠ 0 →
        mvpolyPolyDef_308 ζ o (c i o) (Φ.D j) ∈ Algebra.adjoin S.k (Set.range fun l => ζ l / ζ b) := by
      intro b hb
      rw [← h_step_hyp_15584 (Φ.D j) i b hb]
      refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ (Φ.regular b (hΛ b) j l)
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨c i b l, rfl⟩
    obtain ⟨F, hF⟩ := artin_galois_mem_of_ideal_lem_2 S hζ (matrix_linear_prop_lem_146 h_ne_zero_hyp_2020 hadj) hadj
    exact ⟨F, hF.symm⟩
  choose F hF using hf
  obtain ⟨lam, val_fld_4140⟩ := sum_eq_of_lin_indep_lem Φ.independent
  let κ : Fin p → Fin S.ω.g → S.k := fun i a => ∑ j', F i j' * lam a j'
  have hκ : ∀ i j, ∑ a, algebraMap S.k K (κ i a) * algebraMap S.k K (Φ.e j a) = algebraMap S.k K (F i j) := by
    intro i j
    simp only [← map_mul, ← map_sum]
    congr 1
    calc ∑ a, κ i a * Φ.e j a = ∑ j', F i j' * ∑ a, Φ.e j a * lam a j' := by
          simp only [κ, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = F i j := by simp [val_fld_4140]
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap S.k S.E)
    (LinearMap.ker_eq_bot.2 (algebraMap S.k S.E).injective)
  let μ' : Fin S.ω.g → Fin p → S.k := fun a i => π (μ a i)
  have hμ' : ∀ j a, ∑ i, algebraMap S.k K (μ' a i) * algebraMap S.k K (F i j) =
      algebraMap S.k K (Φ.e j a) := by
    intro j a
    have hE : algebraMap S.k S.E (Φ.e j a) = ∑ i, F i j • μ a i := by
      apply (algebraMap S.E Ω).injective
      have h := (h_step_hyp_61992 (Φ.D j) o h_ne_zero_hyp_2020).1 a
      simp only [hW, hF, Algebra.smul_def, ← IsScalarTower.algebraMap_apply] at h
      simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [h]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h := congrArg π hE
    have h_val_hyp_198 : π (algebraMap S.k S.E (Φ.e j a)) = Φ.e j a := LinearMap.congr_fun hπ (Φ.e j a)
    rw [h_val_hyp_198, map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    simp only [← map_mul, ← map_sum]
    congr 1
    rw [h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hA : ∀ D i, mvpolyPolyDef_308 ζ o (c i o) D =
      ∑ a, algebraMap S.k K (κ i a) * mvpolyPolyDef_308 ζ o (S.ω.c a o) D := by
    intro D i
    simp only [sum_eq_of_mvpoly_poly_lem_38 Φ.D D, hF, hW, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hκ i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hB : ∀ D a, mvpolyPolyDef_308 ζ o (S.ω.c a o) D =
      ∑ i, algebraMap S.k K (μ' a i) * mvpolyPolyDef_308 ζ o (c i o) D := by
    intro D a
    simp only [sum_eq_of_mvpoly_poly_lem_38 Φ.D D, hF, hW, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hμ' j a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨κ, μ', fun L _ _ x y b hxy hxb hyb => ⟨fun i => ?_, fun a => ?_⟩⟩
  · have hyp : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b)
        (c i b l - ∑ a, C (κ i a) * S.ω.c a b l) * D (ζ l / ζ b) = 0 := by
      intro D
      rw [sum_eq_of_mvpoly_poly_lem_58 (fun j => ζ j / ζ b) (fun l => D (ζ l / ζ b)) (c i b) (fun a => S.ω.c a b) (κ i),
        sub_eq_zero]
      by_cases hb : ζ b = 0
      · simp [hb]
      · show mvpolyPolyDef_308 ζ b (c i b) D = ∑ a, algebraMap S.k K (κ i a) * mvpolyPolyDef_308 ζ b (S.ω.c a b) D
        rw [h_step_hyp_15584 D i b hb, hA D i]
        exact Finset.sum_congr rfl fun a _ => by rw [h_step_hyp_44912 D a b hb]
    have h := hT S hΛ K o ζ hζ (Fin m) ρ₁ h_le_hyp_12318 h_step_hyp_50860 L x y b hxy hxb hyb
      (fun l => c i b l - ∑ a, C (κ i a) * S.ω.c a b l) hyp
    rwa [sum_eq_of_mvpoly_poly_lem_58 x y (c i b) (fun a => S.ω.c a b) (κ i), sub_eq_zero] at h
  · have hyp : ∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b)
        (S.ω.c a b l - ∑ i, C (μ' a i) * c i b l) * D (ζ l / ζ b) = 0 := by
      intro D
      rw [sum_eq_of_mvpoly_poly_lem_58 (fun j => ζ j / ζ b) (fun l => D (ζ l / ζ b)) (S.ω.c a b) (fun i => c i b) (μ' a),
        sub_eq_zero]
      by_cases hb : ζ b = 0
      · simp [hb]
      · show mvpolyPolyDef_308 ζ b (S.ω.c a b) D = ∑ i, algebraMap S.k K (μ' a i) * mvpolyPolyDef_308 ζ b (c i b) D
        rw [h_step_hyp_44912 D a b hb, hB D a]
        exact Finset.sum_congr rfl fun i _ => by rw [h_step_hyp_15584 D i b hb]
    have h := hT S hΛ K o ζ hζ (Fin m) ρ₁ h_le_hyp_12318 h_step_hyp_50860 L x y b hxy hxb hyb
      (fun l => S.ω.c a b l - ∑ i, C (μ' a i) * c i b l) hyp
    rwa [sum_eq_of_mvpoly_poly_lem_58 x y (S.ω.c a b) (fun i => c i b) (μ' a), sub_eq_zero] at h

end Corollaries.LogCotangent.PolynomialRingsNs406
