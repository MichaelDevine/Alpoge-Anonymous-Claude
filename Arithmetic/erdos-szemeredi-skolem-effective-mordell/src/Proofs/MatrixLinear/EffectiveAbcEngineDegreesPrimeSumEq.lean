import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists

open scoped BigOperators NNReal
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs170 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 CoreArithmeticNs1034 ConvexMeasureNs1122 artinGaloisDef_1574 InjSurjStruct)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CombinatoricsGraphNs4 ConvexMeasureNs106 CoreArithmeticNs16 submoduleDef_258 SubmoduleStruct50 poly_deriv_ne_zero_of_inf_place_finrank_lem matrixLinearDef_1512 IsSubmoduleAbsLePred6 IsSubmodulePrimeAbsLePred ConvexMeasureConeNs4 IsSubmoduleAbsLtPred2 submoduleDef_36 wittSubspaceDef_564 wittDef_82)

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem prime_sum_eq_lem [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    matrixLinearDef_1512 p ω a = ∑ l, ω l * matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a := by
  simp only [matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [wittSubspaceDef_564, Ne.symm hl]) (by simp)]
  simp only [wittSubspaceDef_564, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring

private theorem prime_ne_zero_lem_48 (a : CombinatoricsGraphNs4 dep) : 0 ≤ matrixLinearDef_1512 p 1 a := by
  simp only [matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity

private theorem matrix_linear_lt_of_prime_lem_4 [Fact p.Prime] {a : CombinatoricsGraphNs4 dep} (ha : a ≠ 0) : 0 < matrixLinearDef_1512 p 1 a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have : 0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity

private theorem matrix_linear_mem_lem_2674 {K : Type} [CommRing K] {N : ℝ} (φ : CoreArithmeticNs16 K dep) {g : CoreArithmeticNs16 K dep}
    (hg : g ∈ IsSubmodulePrimeAbsLePred p dep K 1 N) : φ * g ∈ IsSubmodulePrimeAbsLePred p dep K 1 N := by
  have hs : IsUpperSet {a : CombinatoricsGraphNs4 dep | N ≤ matrixLinearDef_1512 p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ matrixLinearDef_1512 p 1 (a + c)
    simp only [matrixLinearDef_1512, map_add]
    exact (show N ≤ matrixLinearDef_1512 p 1 a from ha).trans (le_add_of_nonneg_right (prime_ne_zero_lem_48 c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg

private theorem matrix_linear_mem_of_prime_lem_2 [Fact p.Prime] {K : Type} [CommRing K] {N : ℝ} {u g : CoreArithmeticNs16 K dep}
    (hu : constantCoeff u = 1) (h : u * g ∈ IsSubmodulePrimeAbsLePred p dep K 1 N) : g ∈ IsSubmodulePrimeAbsLePred p dep K 1 N := by
  classical
  rw [IsSubmodulePrimeAbsLePred, mem_restrictSupport_iff] at h ⊢
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 coeff_ne_zero_of_val_lem
  obtain ⟨c, hc, artin_galois_exists_of_submodule_matrix_lem⟩ := (g.support.filter fun a => matrixLinearDef_1512 p 1 a < N).exists_min_image (matrixLinearDef_1512 p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, h_le_hyp_2026⟩ := Finset.mem_filter.1 hc
  have h0 : (u * g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 h_le_hyp_2026)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have matrix_linear_le_lem_250 : matrixLinearDef_1512 p 1 (x + y) = matrixLinearDef_1512 p 1 x + matrixLinearDef_1512 p 1 y := map_add (Finsupp.weight _) x y
      have hlt : matrixLinearDef_1512 p 1 y < matrixLinearDef_1512 p 1 c := by
        rw [← hxy]
        change matrixLinearDef_1512 p 1 y < matrixLinearDef_1512 p 1 (x + y)
        linarith [matrix_linear_lt_of_prime_lem_4 (p := p) hx]
      exact absurd (artin_galois_exists_of_submodule_matrix_lem y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans h_le_hyp_2026⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'

variable [Fintype ι] [DecidableEq ι]

private theorem sum_mem_lem_1788 (ω : ι → ℝ) (t : ConvexMeasureNs106 dep → ℕ) :
    primeSumDef_6 p ω t = ∑ l, ω l * ∑ β ∈ InjSurjStruct dep {l}, convexMeasureDef_572 p t β := by
  simp only [primeSumDef_6, InjSurjStruct, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β : ConvexMeasureNs106 dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]

private theorem matrix_linear_eq_of_sum_lem_52 {a : CombinatoricsGraphNs4 dep} {t : ConvexMeasureNs106 dep → ℕ}
    (h : ∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a = ∑ β ∈ InjSurjStruct dep {l}, convexMeasureDef_572 p t β) (ω : ι → ℝ) :
    matrixLinearDef_1512 p ω a = primeSumDef_6 p ω t := by
  rw [prime_sum_eq_lem, sum_mem_lem_1788]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]

private theorem sum_mem_lem_1860 (T : Finset ι) (t : ConvexMeasureNs106 dep → ℕ) :
    primeSumDef_6 p (wittSubspaceDef_564 T) t = ∑ β ∈ InjSurjStruct dep T, convexMeasureDef_572 p t β := by
  simp [primeSumDef_6, InjSurjStruct, wittSubspaceDef_564, Finset.sum_filter]
end Degrees

section CoreArithmeticNs2216
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {Z : ConvexMeasureBlocksNs2 p dep} {h : ℕ}

private def polynomialRingsDef_258 (ρ : Z.CoreArithmeticNs2216 h) (f : Module.Dual (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.W) (v : Z.N.toCoreArithmeticNs170.W) :
    CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282 => f (g.1 v)) (by simp) ρ.π)

private theorem coeff_eq_lem_82 (ρ : Z.CoreArithmeticNs2216 h) (f : Module.Dual (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.W)
    (v : Z.N.toCoreArithmeticNs170.W) (a : CombinatoricsGraphNs4 dep) : (polynomialRingsDef_258 ρ f v).coeff a = f ((ρ.π a).1 v) := rfl

private theorem matrix_linear_eq_lem_6054 (ρ : Z.CoreArithmeticNs2216 h) (f : Module.Dual (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.W)
    (v w : Z.N.toCoreArithmeticNs170.W) :
    polynomialRingsDef_258 ρ f (v + w) = polynomialRingsDef_258 ρ f v + polynomialRingsDef_258 ρ f w := by
  ext a
  simp [coeff_eq_lem_82]

private theorem matrix_linear_eq_lem_7220 (ρ : Z.CoreArithmeticNs2216 h) (f : Module.Dual (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.W) (c : CoreArithmeticNs2718 p)
    (v : Z.N.toCoreArithmeticNs170.W) : polynomialRingsDef_258 ρ f (c • v) = C c * polynomialRingsDef_258 ρ f v := by
  ext a
  simp [coeff_eq_lem_82, coeff_C_mul]

private theorem matrix_linear_mem_lem_1654 (ρ : Z.CoreArithmeticNs2216 h) (f : Module.Dual (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.W)
    (v : Z.N.toCoreArithmeticNs170.W) {N : ℝ} (hN : N ≤ h) (β : ConvexMeasureNs106 dep) :
    polynomialRingsDef_258 ρ f ((Z.ϱ (X β)).1 v) - X β * polynomialRingsDef_258 ρ f v ∈ IsSubmodulePrimeAbsLePred p dep (CoreArithmeticNs2718 p) 1 N := by
  classical
  rw [IsSubmodulePrimeAbsLePred, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g : Z.N.toCoreArithmeticNs170.matrixLinearDef_1282 => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, Module.End.mul_apply] at hl
  rw [coeff_sub, coeff_eq_lem_82, hl, coeff_X_mul']
  by_cases hβ : a β = 0
  · simp [hβ]
  · simp [hβ, coeff_eq_lem_82]

private theorem matrix_linear_mem_lem_2448 (ρ : Z.CoreArithmeticNs2216 h) (f : Module.Dual (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.W) {N : ℝ}
    (hN : N ≤ h) (φ : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep) :
    ∀ v, polynomialRingsDef_258 ρ f ((Z.ϱ φ).1 v) - φ * polynomialRingsDef_258 ρ f v ∈ IsSubmodulePrimeAbsLePred p dep (CoreArithmeticNs2718 p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc : Z.ϱ (C c) = algebraMap (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.matrixLinearDef_1282 c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.ϱ.commutes c
    rw [hc, show (algebraMap (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.matrixLinearDef_1282 c).1 v = c • v from rfl, matrix_linear_eq_lem_7220,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, matrix_linear_eq_lem_6054]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply]
    convert add_mem (hφ ((Z.ϱ (X β)).1 v)) (matrix_linear_mem_lem_2674 φ (matrix_linear_mem_lem_1654 ρ f v hN β))
      using 1
    ring

private theorem matrix_linear_eq_lem_10402 {π : ∀ N : ℝ, CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep →ₗ[CoreArithmeticNs2718 p] SubmoduleStruct50 p dep (CoreArithmeticNs2718 p) N}
    {E : (ι → ℤ) → CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep} (hd : ConvexMeasureConeNs4 p dep (CoreArithmeticNs2718 p) π E) (ρ : Z.CoreArithmeticNs2216 h)
    (f : Module.Dual (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.W) {N : ℝ} (hN : N ≤ h) (h_lt_hyp_628 : N ≤ p) (φ : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep)
    (v : Z.N.toCoreArithmeticNs170.W) : π N (polynomialRingsDef_258 ρ f ((Z.ϱ φ).1 v)) = π N (φ * polynomialRingsDef_258 ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N h_lt_hyp_628]
  exact matrix_linear_mem_lem_2448 ρ f hN φ v

private theorem matrix_linear_mem_lem_1730 (ρ : Z.CoreArithmeticNs2216 h) (f : Module.Dual (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.W)
    {s : Set (ConvexMeasureNs106 dep → ℕ)} {x : Unit → Z.N.toCoreArithmeticNs170.W} (hx : x ∈ (Z.G.core_arithmetic_prop_lem_12 s).1) {Q : Set (CombinatoricsGraphNs4 dep)}
    (hQ : ∀ a, ∀ t ∈ s, (∀ ω : ι → ℝ, matrixLinearDef_1512 p ω a = primeSumDef_6 p ω t) → a ∈ Q) :
    polynomialRingsDef_258 ρ f (x ()) ∈ restrictSupport (CoreArithmeticNs2718 p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra h_le_hyp_7376
  refine mem_support_iff.1 ha ?_
  have h0 : ρ.π a * Z.G.card_abs_prod_le_lem s = 0 := by
    simp only [PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra coeff_ne_zero_of_val_lem
      exact h_le_hyp_7376 (hQ a t ht (matrix_linear_eq_of_sum_lem_52 (ρ.degree a t coeff_ne_zero_of_val_lem)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [coeff_eq_lem_82]
  change f ((ρ.π a).1 ((Z.G.card_abs_prod_le_lem s).1 (y ()))) = 0
  rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, h0]
  simp

private theorem matrix_linear_eq_zero_of_abs_lem_2 {π : ∀ N : ℝ, CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep →ₗ[CoreArithmeticNs2718 p] SubmoduleStruct50 p dep (CoreArithmeticNs2718 p) N}
    {E : (ι → ℤ) → CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep} (hd : ConvexMeasureConeNs4 p dep (CoreArithmeticNs2718 p) π E) (ρ : Z.CoreArithmeticNs2216 h)
    (f : Module.Dual (CoreArithmeticNs2718 p) Z.N.toCoreArithmeticNs170.W) {N : ℝ} (h_lt_hyp_628 : N ≤ p) {x : Unit → Z.N.toCoreArithmeticNs170.W}
    (hx : x ∈ (Z.G.core_arithmetic_prop_lem_12 {t | N ≤ primeSumDef_6 p 1 t}).1) : π N (polynomialRingsDef_258 ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N h_lt_hyp_628]
  exact matrix_linear_mem_lem_1730 ρ f hx fun a t ht hat => by
    change N ≤ matrixLinearDef_1512 p 1 a
    rw [hat 1]
    exact ht
end CoreArithmeticNs2216

section CMFieldProperties
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep →ₗ[CoreArithmeticNs2718 p] SubmoduleStruct50 p dep (CoreArithmeticNs2718 p) N} {E : (ι → ℤ) → CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep}

private theorem matrix_linear_eq_zero_lem_1234 (hd : ConvexMeasureConeNs4 p dep (CoreArithmeticNs2718 p) π E) {N : ℝ} (h_lt_hyp_628 : N ≤ p)
    (z : ι → ℤ) (T : Finset ι) (θ : ℝ) {g : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep} (hg : g ∈ IsSubmoduleAbsLePred6 p dep (CoreArithmeticNs2718 p) (wittSubspaceDef_564 T) θ)
    {F : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep}
    (hF : F ∈ submoduleDef_258 p dep (CoreArithmeticNs2718 p) N) (h_step_hyp_10432 : F ∈ submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) z) (wittSubspaceDef_564 T) θ) :
    π N (E z * g) ⟨F, hF⟩ = 0 := by
  have hmem : π N (E z * g) ∈
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (CoreArithmeticNs2718 p) N (submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) z) (wittSubspaceDef_564 T) θ) := by
    rw [← hd.prop_fld_2186 N h_lt_hyp_628 z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (CoreArithmeticNs2718 p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ h_step_hyp_10432

private theorem matrix_linear_eq_zero_lem_314 (hd : ConvexMeasureConeNs4 p dep (CoreArithmeticNs2718 p) π E) {N : ℝ} (h_lt_hyp_628 : N ≤ p)
    (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l) (γ : ℝ) {g : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep} (hg : g ∈ IsSubmodulePrimeAbsLePred p dep (CoreArithmeticNs2718 p) τ γ)
    {F : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep}
    (hF : F ∈ submoduleDef_258 p dep (CoreArithmeticNs2718 p) N) (h_eq_hyp_682 : F ∈ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) τ γ) : π N g ⟨F, hF⟩ = 0 := by
  have hmem : π N g ∈ poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (CoreArithmeticNs2718 p) N (IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) τ γ) := by
    rw [← hd.log_eventually_lem_8 N h_lt_hyp_628 τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ h_eq_hyp_682

omit [Fintype ι] in
private theorem abs_le_lem_836 (N N' : ℝ) (K : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι (ι → ℤ))) :
    submoduleAbsPrimeDef p dep N N' K ≤ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy

variable {Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {κ : ℝ} {X : CoreArithmeticNs1034 p Ω (artinGaloisDef_1574 dep) κ} {P : ConvexMeasureNs1122} {η : ℝ}
  {MatrixLinearNs332 : ConvexMeasureBlocksNs X P η E} {h : ℕ}

private theorem matrix_linear_prop_of_abs_lem_30 (hd : ConvexMeasureConeNs4 p dep (CoreArithmeticNs2718 p) π E) (ρ : MatrixLinearNs332.CoreArithmeticNs2216 h)
    (f : Module.Dual (CoreArithmeticNs2718 p) MatrixLinearNs332.N.toCoreArithmeticNs170.W) {e : ℝ} (h_eq_hyp_7904 : (1 - e) * P.N ≤ h) (h_lt_hyp_628 : (1 - e) * P.N ≤ p)
    (hO : MatrixLinearNs332.L.lift (X.CoreArithmeticNs16 P) ≤ MatrixLinearNs332.G.core_arithmetic_prop_lem_12 {t | (1 - e) * P.N ≤ primeSumDef_6 p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → MatrixLinearNs332.L.lift (coreArithmeticDef_646 X P (.c ω γ)) ≤
      MatrixLinearNs332.G.core_arithmetic_prop_lem_12 {t | (γ - e) * P.N ≤ primeSumDef_6 p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ primeSumDef_6 p 1 t})
    (hT : ∀ T : Finset ι, ((InjSurjStruct dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (K : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι (ι → ℤ))) :
    K.CoreArithmeticNs186 MatrixLinearNs106 → ∀ x ∈ (K.eval MatrixLinearNs332.convexMeasureDef_26).1, ∀ F (hF : F ∈ submoduleDef_258 p dep (CoreArithmeticNs2718 p) ((1 - e) * P.N)),
      F ∈ submoduleAbsPrimeDef p dep P.N ((1 - e) * P.N) (K.map (convex_measure_le_lem_586 e)) →
        π _ (polynomialRingsDef_258 ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF h_step_hyp_24142
    cases l with
    | t z T θ =>
      have hx' : x ∈ ((MatrixLinearNs332.G.core_arithmetic_prop_lem_12 {t | ∑ β ∈ InjSurjStruct dep T, (convexMeasureDef_572 p t β - P.Δ + 6) ≤
        θ * P.N}).matrixLinearDef_58 (MatrixLinearNs332.ϱ (E z))).1 ⊔ (MatrixLinearNs332.L.lift (X.CoreArithmeticNs16 P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have h_mem_hyp_1048 : F ∈ submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) z) (wittSubspaceDef_564 T) ((θ + e) * P.N) ⊓
        IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 ((1 - e) * P.N) := h_step_hyp_24142
      have h_step_hyp_10432 := (Submodule.mem_inf.1 h_mem_hyp_1048).1
      change π _ (polynomialRingsDef_258 ρ f ((MatrixLinearNs332.ϱ (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [matrix_linear_eq_lem_6054, map_add, LinearMap.add_apply, matrix_linear_eq_zero_of_abs_lem_2 hd ρ f h_lt_hyp_628 (hO ho),
        LinearMap.zero_apply, add_zero, matrix_linear_eq_lem_10402 hd ρ f h_eq_hyp_7904 h_lt_hyp_628]
      refine matrix_linear_eq_zero_lem_1234 hd h_lt_hyp_628 z T _ ?_ hF h_step_hyp_10432
      refine matrix_linear_mem_lem_1730 ρ f hw fun a t ht hat => ?_
      change matrixLinearDef_1512 p (wittSubspaceDef_564 T) a ≤ (θ + e) * P.N
      have ht' : ∑ β ∈ InjSurjStruct dep T, (convexMeasureDef_572 p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, sum_mem_lem_1860]
      have h_step_hyp_45116 := hT T
      rw [mul_sub] at h_step_hyp_45116
      rw [add_mul]
      linarith
    | c ω γ =>
      have h_mem_hyp_1048 : F ∈ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) (fun l => (ω l : ℝ)) ((γ - e) * P.N) ⊓
        IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 ((1 - e) * P.N) := h_step_hyp_24142
      have h_submodule_eq_hyp_8 := (Submodule.mem_inf.1 h_mem_hyp_1048).1
      have hg := matrix_linear_mem_lem_1730 ρ f (hc ω γ hK hx) (Q := {a | (γ - e) * P.N ≤
        matrixLinearDef_1512 p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ matrixLinearDef_1512 p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e) * P.N ≤ matrixLinearDef_1512 p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ matrixLinearDef_1512 p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have h_eq_hyp_5572 : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ h_lt_hyp_628]
        exact hg'
      rw [← hgg, map_add, h_eq_hyp_5572, add_zero]
      exact matrix_linear_eq_zero_lem_314 hd h_lt_hyp_628 _ (fun l => (ω l).2) _ hg hF h_submodule_eq_hyp_8
  | sup x y ihx ihy =>
    intro hK v core_arithmetic_eq_lem_15176 F hF h_step_hyp_24142
    have hv' : v ∈ (x.eval MatrixLinearNs332.convexMeasureDef_26).1 ⊔ (y.eval MatrixLinearNs332.convexMeasureDef_26).1 := core_arithmetic_eq_lem_15176
    have h_mem_hyp_1048 : F ∈ submoduleAbsPrimeDef p dep P.N ((1 - e) * P.N) (x.map (convex_measure_le_lem_586 e)) ⊓
      submoduleAbsPrimeDef p dep P.N ((1 - e) * P.N) (y.map (convex_measure_le_lem_586 e)) := h_step_hyp_24142
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (polynomialRingsDef_258 ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [matrix_linear_eq_lem_6054, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 h_mem_hyp_1048).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 h_mem_hyp_1048).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v core_arithmetic_eq_lem_15176 F hF h_step_hyp_24142
    have hv' : v ∈ (x.eval MatrixLinearNs332.convexMeasureDef_26).1 ⊓ (y.eval MatrixLinearNs332.convexMeasureDef_26).1 := core_arithmetic_eq_lem_15176
    have h_mem_hyp_1048 : F ∈ submoduleAbsPrimeDef p dep P.N ((1 - e) * P.N) (x.map (convex_measure_le_lem_586 e)) ⊔
      submoduleAbsPrimeDef p dep P.N ((1 - e) * P.N) (y.map (convex_measure_le_lem_586 e)) := h_step_hyp_24142
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 h_mem_hyp_1048
    have h₁ := abs_le_lem_836 _ _ _ hF₁
    have h₂ := abs_le_lem_836 _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : submoduleDef_258 p dep (CoreArithmeticNs2718 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
end CMFieldProperties

theorem matrix_linear_eq_lem_2084 : IsPolynomialRingsEqPred620 := by
  intro scale log_eventually_lem_8 p _ ι _ _ dep n a e σ S ρ z K U hK h_submodule_eq_hyp_12 hU hUK c hc
  obtain ⟨h80, h_dvd_hyp_98, h2, h_le_hyp_12202, -, -, h_step_hyp_54196, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, h_eq_hyp_4572⟩ := log_eventually_lem_8 p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ
  have hb : (1 : ℝ) ≤ Fintype.card (ConvexMeasureNs106 dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.abelian_heights_eq_lem_3072
  have core_arithmetic_prop_lem_3428 : (1 : ℝ) ≤ Fintype.card (ConvexMeasureNs106 dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have val_fld_4070 : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le val_fld_4070
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have h_lt_hyp_628 : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have h_eq_hyp_7904 : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((InjSurjStruct dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((InjSurjStruct dep T).card : ℝ) ≤ Fintype.card (ConvexMeasureNs106 dep) := by
      exact_mod_cast Finset.card_le_univ _
    have h_le_hyp_10234 : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard h_le_hyp_10234, (InjSurjStruct dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.matrix_linear_iff_lem_580]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.submodule_iff_lem_2]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (CoreArithmeticNs2718 p)]
  intro f
  have key : polynomialRingsDef_258 ρ f (x ()) ∈ IsSubmodulePrimeAbsLePred p dep (CoreArithmeticNs2718 p) 1 ((1 - e) * P.N) := by
    refine matrix_linear_mem_of_prime_lem_2 (hd.supp_coeff_eq_zero_of_mvpoly_poly_lem z) ?_
    rw [← hd.ker _ h_lt_hyp_628, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF' : F ∈ submoduleAbsPrimeDef p dep P.N ((1 - e) * P.N) (K.map (convex_measure_le_lem_586 e)) ⊔
      (submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) z) (wittSubspaceDef_564 Finset.univ) (2 * e * P.N) ⊓
        IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 ((1 - e) * P.N)) := h_submodule_eq_hyp_12 hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := abs_le_lem_836 _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : submoduleDef_258 p dep (CoreArithmeticNs2718 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : polynomialRingsDef_258 ρ f (x ()) ∈ IsSubmoduleAbsLePred6 p dep (CoreArithmeticNs2718 p) (wittSubspaceDef_564 Finset.univ) (2 * e * P.N) :=
      matrix_linear_mem_lem_1730 ρ f (hU hx) fun a t ht hat => by
        change matrixLinearDef_1512 p (wittSubspaceDef_564 Finset.univ) a ≤ 2 * e * P.N
        have h1 : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [wittSubspaceDef_564]
        rw [hat, h1]
        exact ht
    rw [matrix_linear_eq_zero_lem_1234 hd h_lt_hyp_628 z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← matrix_linear_eq_lem_10402 hd ρ f h_eq_hyp_7904 h_lt_hyp_628]
    exact matrix_linear_prop_of_abs_lem_30 hd ρ f h_eq_hyp_7904 h_lt_hyp_628 hO h_eq_hyp_4572 hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra coeff_ne_zero_of_val_lem
  exact not_le.2 hc (((mem_restrictSupport_iff (CoreArithmeticNs2718 p)).1 key)
    (mem_support_iff.2 (by rwa [coeff_eq_lem_82])))

end Arithmetic2.EffectiveAbcEngine
