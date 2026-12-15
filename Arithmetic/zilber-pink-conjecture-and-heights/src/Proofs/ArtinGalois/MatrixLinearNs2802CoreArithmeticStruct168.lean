import Proofs.ArtinGalois.ArtinGaloisNs1916FinrankExists6
import Proofs.ArtinGalois.MatrixLinearNs1842NcardExistsPred50
import Proofs.CoreArithmetic.MatrixLinearNs2802PolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs2802
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MixedShimura.ArtinGaloisNs1916
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (ArtinGaloisNs4 polynomial_rings_iff_lem_218 CoreArithmeticNs78)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 IsAbelianHeightsExistsPred94 ConvexMeasureNs1494 PolynomialRingsNs1702 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 WittSubspaceNs24 CoreArithmeticNs3204 ArtinGaloisNs1728 hasDerivDef_8 artin_galois_eq_lem_1958 artin_galois_iff_lem_850 matrix_linear_eq_lem_8806 log_height_le_lem_88 finrank_lt_lem_86 artin_galois_le_lem_1782 artin_galois_prop_lem_2656)
open ArtinGaloisNs298 (ArtinGaloisNs1916 CoreArithmeticNs1386 TensorLiouvilleUltraNs)
open ArtinGaloisNs298.P (complexAnalyticDef_2 artin_galois_le_lem_1020 artin_galois_eq_of_card_lem_6 artin_galois_eq_lem_8114 matrix_linear_eq_lem_14054)
open CoreArithmeticNs1418 (E Le matrix_linear_prop_of_surj_lem_4)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {B : CoreArithmeticNs3622 g} (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (C : B.D.LinearRecurrenceNs6) (C' : B.E.LinearRecurrenceNs6)

structure CoreArithmeticStruct168 (U c c1 val_fld_682 : ℕ) {μ : ℕ} (α : Fin μ → ℂ) (ρ : ℂ) (V : Set (B.P r)) : Prop where
  matrix_linear_mem_of_mvpoly_poly_lem_134 : CoreArithmeticNs1418.ContainsSpecialLinear U
  le : c1 ≤ c ∧ c ≤ U ∧ Real.log val_fld_682 ≤ U ∧ 0 < val_fld_682 ∧ (∀ i, (𝒟.α i).degree ≤ U) ∧
    Fintype.card (Fin μ ⊕ (Fin 𝒟.n × Fin (C.r M)) × (Fin 𝒟.n × Fin (C.r M))) ≤ U
  fd : ∃ K : AlgClosureLoc10, (∀ k : AlgClosureLoc10, ρ ∈ k → K ≤ k) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ t ∈ K, σ t = t) ∧ ArtinGaloisNs220 𝒟 C C' K
  ar : ArtinGaloisNs1916 (fun _ : Unit => ρ) U U
  ne : ∀ p ∈ V, p ∈ B.X r ∧ (artin_galois_exists_lem_240 𝒟.θ (C.θ M)) p ≠ 0
  cf : ∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → (∀ i, σ (α i) = α i) → ∀ q q', ArtinGaloisNs4 (B.X r) (artin_galois_exists_lem_240 𝒟.θ (C.θ M)) σ q q' → q ∈ V → ¬ CoreArithmeticNs78 (B.X r) (artin_galois_exists_lem_240 𝒟.θ (C.θ M)) (coreArithmeticDef_62 M 𝔲) V q →
    q' ∈ V ∧ MatrixLinearNs2372.F.dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ (C.θ M))) (coreArithmeticDef_62 M 𝔲 q') = MatrixLinearNs2372.F.dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ (C.θ M))) (coreArithmeticDef_62 M 𝔲 q) ∧ ¬ CoreArithmeticNs78 (B.X r) (artin_galois_exists_lem_240 𝒟.θ (C.θ M)) (coreArithmeticDef_62 M 𝔲) V q'
  li : ∀ p ∈ OptimalSubvarieties.absDef_574 g r, ∃ T ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) p, OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1586 M 𝔲 T ∧ ∀ (k : AlgClosureLoc10) [NumberField k], hasDerivDef_8 M ∈ k → (∀ i, IsMvpolyPolyCoeffNeZeroPred (𝒟.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i)) ∧ (CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T))).ncard ≤ U
  sum_mem_of_ideal_lem_10 : ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, U ≤ R' → A ≤ R' → ∀ (T T' : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y y', PolynomialRingsNs1702 M T k y → PolynomialRingsNs1702 M T' k y' →
    (ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T'))) (ht y / A + A ^ c1) ∨ IsCoreArithmeticExistsPred424 𝔲 (A ^ c1) T T') ∧
    (ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧
      (T' ∉ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T) ∨ WittSubspaceNs24 M 𝔲 T' O)) (ht y / A + A ^ c1) ∨ IsCoreArithmeticExistsPred482 𝔲 (E 170 R') T')
  coreArithmeticDef_1350 : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : AlgClosureLoc10) [NumberField k] ξ, IsArtinGaloisEqPred1890 C y k ξ → C.ArtinGaloisNs846 k y' → PureShimura.H.ConvexMeasurePermNs B.D y (A ^ c) ∨
    ConvexMeasureNs1494 k (fun O => PureShimura.H.ArtinGaloisNs2700 C y O ∨ (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y')) O ∧ y' ∉ PureShimura.abelian_heights_le_lem_94 (B.D.core_arithmetic_eq_of_matrix_lem_476 3) {y})) (ht ξ / A + A ^ c)
  artin_galois_eq_lem_2710 : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : AlgClosureLoc10) [NumberField k₀] [NumberField k], C'.ArtinGaloisNs846 k₀ y → k₀ ≤ k → C'.ArtinGaloisNs846 k y' →
    CoreArithmeticNs1070 B.E (A ^ c) y y' ∨ ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (C'.θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred (C'.θ 3 y'))) (discrFinrankLogDef_6 k₀ / A + (A + finrank ℚ k) ^ c)
  combinatorics_graph_eq_lem_5898 : ∀ y (k : AlgClosureLoc10) [NumberField k] ξ (t : ℝ), IsArtinGaloisEqPred1890 C y k ξ → ConvexMeasureNs1494 k (PureShimura.H.ArtinGaloisNs2700 C y) t → ht ξ ≤ c * (discrFinrankLogDef_6 k + t + (finrank ℚ k : ℝ) ^ 2)
  polynomial_rings_le_lem_124 : ∀ y ∈ B.D.X, ∀ (k : AlgClosureLoc10) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k →
    (∀ i, (η i : ℂ) = IsMvpolyPolyCoeffNeZeroPred (C.θ M y) i) → (∃ ξ, IsArtinGaloisEqPred1890 C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ B.D.X, ∀ O : ValuationSubring ℂ,
      O.valuation (val_fld_682 : ℂ) = 1 → IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (C.θ M y)) (IsMvpolyPolyCoeffNeZeroPred (C.θ M y')) O → IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred (C.θ 3 y')) O ∧
        (¬ PureShimura.H.ArtinGaloisNs2700 C y O → y' ∈ PureShimura.abelian_heights_le_lem_94 (B.D.core_arithmetic_eq_of_matrix_lem_476 3) {y} → y' ∈ PureShimura.abelian_heights_le_lem_94 (B.D.core_arithmetic_eq_of_matrix_lem_476 M) {y})
  core_arithmetic_eq_lem_18220 : ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (T : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ MatrixLinearNs2372.F.dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ (C.θ M))) (coreArithmeticDef_62 M 𝔲 p) = k ∧ IsCoreArithmeticExistsPred424 𝔲 N s.1 p.1 ∧ CoreArithmeticNs1070 B.E N (B.IsMatrixLinearLePred p) (B.IsMatrixLinearLePred s)) →
    (∀ p ∈ T, ∀ q ∈ T, ConvexMeasureNs1122 ((artin_galois_exists_lem_240 𝒟.θ (C.θ M)) p) ((artin_galois_exists_lem_240 𝒟.θ (C.θ M)) q) → p = q) → U * N ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < T.card →
      ∃ p ∈ T, CoreArithmeticNs78 (B.X r) (artin_galois_exists_lem_240 𝒟.θ (C.θ M)) (coreArithmeticDef_62 M 𝔲) V p
  hb : ∀ x ∈ V, ¬ CoreArithmeticNs78 (B.X r) (artin_galois_exists_lem_240 𝒟.θ (C.θ M)) (coreArithmeticDef_62 M 𝔲) V x → ∀ (k k₁ : AlgClosureLoc10) [NumberField k] [NumberField k₁] (α' : Fin μ → k)
    (ω : Fin (C.r M) × Fin (C.r M) → k), (∀ i, (α' i : ℂ) = α i) → (∀ i, (ω i : ℂ) = IsMvpolyPolyCoeffNeZeroPred (C.θ M x.2) i) → ∀ y (t : ℝ), 0 ≤ t → hasDerivDef_8 M ∈ k →
      (∀ i, IsMvpolyPolyCoeffNeZeroPred (𝒟.θ x.1) i ∈ k) → PolynomialRingsNs1702 M x.1 k₁ y → OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1586 M 𝔲 x.1 → ConvexMeasureNs1494 k (WittSubspaceNs24 M 𝔲 x.1) t →
        ht y ≤ U * (discrFinrankLogDef_6 k + t + finrank ℚ k + (ht α' + ht ω))

theorem core_arithmetic_eq_of_matrix_lem_476 {U c β : ℕ} (h_step_hyp_5776 : CoreArithmeticNs1418.ContainsSpecialLinear U) (h1 : c ≤ U) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) : β ^ 2 ≤ E 1 U ∧
    (β ^ 2) ^ c ≤ E 1 U ∧ 2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧ U + 1 ≤ E 1 U := by
  subst hβ
  have h5 := le_refl U
  refine ⟨matrix_linear_prop_of_surj_lem_4 h_step_hyp_5776 ?_, matrix_linear_prop_of_surj_lem_4 h_step_hyp_5776 ?_, matrix_linear_prop_of_surj_lem_4 h_step_hyp_5776 ?_, matrix_linear_prop_of_surj_lem_4 h_step_hyp_5776 ?_, matrix_linear_prop_of_surj_lem_4 h_step_hyp_5776 ?_⟩ <;>
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (apply Le.core_arithmetic_eq_lem_126; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

theorem core_arithmetic_eq_lem_22820 (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) {k : AlgClosureLoc10} [NumberField k] {x y : ℂ} (a : x ∈ k) (b : y ∈ k) : complexAnalyticDef_2 (x * y) ≤ complexAnalyticDef_2 x + complexAnalyticDef_2 y := by
  have e := matrix_linear_eq_lem_14054 h0 k (⟨x, a⟩ * ⟨y, b⟩)
  rw [show complexAnalyticDef_2 (x * y) = _ from e, show complexAnalyticDef_2 x = _ from matrix_linear_eq_lem_14054 h0 k ⟨x, a⟩, show complexAnalyticDef_2 y = _ from matrix_linear_eq_lem_14054 h0 k ⟨y, b⟩, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

theorem log_le_lem_464 (k : AlgClosureLoc10) [NumberField k] : 0 ≤ discrFinrankLogDef_6 k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)

variable {𝒟 C C'}
set_option maxHeartbeats 800000 in
attribute [local irreducible] CoreArithmeticNs1418.E in
theorem matrix_linear_prop_of_matrix_lem (a : CoreArithmeticStruct268) {U c c1 val_fld_682 μ d : ℕ} {α : Fin μ → ℂ} {ρ : ℂ} {V : Set (B.P r)} (J : CoreArithmeticStruct168 𝒟 C C' U c c1 val_fld_682 α ρ V) {H t : ℝ} {p : B.P r}
    (hp : p ∈ V) (A1 : ArtinGaloisNs1916 α d H) (A2 : ArtinGaloisNs1916 (Sum.elim α (IsMvpolyPolyCoeffNeZeroPred ((artin_galois_exists_lem_240 𝒟.θ (C.θ M)) p))) d t) (IsAbsExistsPred342 : ¬ CoreArithmeticNs78 (B.X r) (artin_galois_exists_lem_240 𝒟.θ (C.θ M)) (coreArithmeticDef_62 M 𝔲) V p) :
    ArtinGaloisNs1916 (Sum.elim α (IsMvpolyPolyCoeffNeZeroPred ((artin_galois_exists_lem_240 𝒟.θ (C.θ M)) p))) d ((d + H + 2) ^ E 1 (E 1 U)) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ i, σ (α i) = α i) ∧
      ArtinGaloisNs4 (B.X r) (artin_galois_exists_lem_240 𝒟.θ (C.θ M)) σ p p' ∧ (IsCoreArithmeticExistsPred482 𝔲 (E 170 (E 1 U)) p'.1 ∨ PureShimura.H.ConvexMeasurePermNs B.D p'.2 (E 1 U : ℕ)) := by
  classical
  obtain ⟨h_step_hyp_5776, ⟨l1, h_le_hyp_6934, h_eq_hyp_106, h_eq_hyp_7516, matrix_linear_eq_lem_1834, polynomial_rings_eq_lem_2634⟩, ⟨K, absSumDef_12, artinGaloisDef_710, F⟩, h_step_hyp_60880, ne, cf, li, sum_mem_of_ideal_lem_10, coreArithmeticDef_1350, artin_galois_eq_lem_2710, combinatorics_graph_eq_lem_5898, polynomial_rings_le_lem_124, core_arithmetic_eq_lem_18220, hb⟩ := J
  have A := MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_3544 a.G.f.val_fld_3218
  have h0 := a.h0
  obtain ⟨q0, core_arithmetic_eq_lem_8902, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := core_arithmetic_eq_of_matrix_lem_476 h_step_hyp_5776 h_le_hyp_6934 rfl
  have bQ := h_step_hyp_5776.E 1
  generalize E 1 U = Q at *
  have PolynomialRingsNs994 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) h_step_hyp_5776)
  obtain ⟨β, hβ, q0, core_arithmetic_eq_lem_8902, witt_subspace_eq_lem_336⟩ : ∃ β : ℝ, β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4 ∧ (β * 2 ^ 0) ^ 2 ≤ Q ∧ ((β * 2 ^ 0) ^ 2) ^ c ≤ Q ∧
      2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ Q :=
    ⟨_, rfl, by rw [pow_zero, mul_one]; exact_mod_cast q0, by rw [pow_zero, mul_one]; exact_mod_cast core_arithmetic_eq_lem_8902, by exact_mod_cast witt_subspace_eq_lem_336⟩
  have SchemesCurvesNs650 : 2 ≤ β := by
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 1 + U + U ^ 3 * (1 + 4 * U) by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have PolynomialRingsNs498 : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith only [SchemesCurvesNs650]
  have h_eq_hyp_5966 := sum_mem_of_ideal_lem_10 _ PolynomialRingsNs498 Q (by omega) q0
  have lL := Real.log_natCast_nonneg val_fld_682
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have CoreArithmeticNs2152 : 0 ≤ W := by rw [hW]; positivity
  rw [← hW] at witt_subspace_eq_lem_336
  refine or_iff_not_imp_right.2 fun h_step_hyp_16910 => ?_
  obtain ⟨pm, p0⟩ := ne p hp
  obtain ⟨T, CombinatoricsGraphNs618, nm, hn⟩ := li p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have wittSubspaceDef_836 : x ∈ B.X r := ⟨CombinatoricsGraphNs618.1, ex ▸ pm.2⟩
  have norm_le_lem_972 : ∀ {κ : Type} (v : κ → ℂ), ConvexMeasureNs1122 v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have mvpolyPolyIdealDef_116 : ConvexMeasureNs1122 ((artin_galois_exists_lem_240 𝒟.θ (C.θ M)) p) ((artin_galois_exists_lem_240 𝒟.θ (C.θ M)) x) := artin_galois_prop_lem_1230 ((𝒟.sep _ pm.1 _ CombinatoricsGraphNs618.1).2 (OptimalSubvarieties.artin_galois_mem_lem_1248 _ CombinatoricsGraphNs618)) (ex ▸ norm_le_lem_972 _)
  obtain ⟨IsPolynomialRingsEqPred1002, -, artinGaloisDef_534⟩ := cf (RingEquiv.refl ℂ) rfl (fun _ => rfl) p x ⟨pm, wittSubspaceDef_836, mvpolyPolyIdealDef_116⟩ hp IsAbsExistsPred342
  let a' : Option (Fin μ) → ℂ := fun o => o.elim ρ α
  have h_step_hyp_16592 : ∀ (σ : ℂ ≃+* ℂ) x', (∀ o, σ (a' o) = a' o) → ArtinGaloisNs4 (B.X r) (artin_galois_exists_lem_240 𝒟.θ (C.θ M)) σ x x' →
      ¬ IsCoreArithmeticExistsPred482 𝔲 (E 170 Q) x'.1 ∧ ¬ PureShimura.H.ConvexMeasurePermNs B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c) := fun σ x' s val_lt_lem_128 => not_or.1 fun u =>
    h_step_hyp_16910 ⟨σ, x', fun i => s (some i), ⟨pm, val_lt_lem_128.2.1, artin_galois_iff_lem_850 (fun z => p0 (funext fun i => by simpa using congrFun z i))
      (by rw [matrix_linear_eq_lem_8806 val_lt_lem_128, artin_galois_eq_lem_1958 mvpolyPolyIdealDef_116]; ext i; simp [IsMvpolyPolyCoeffNeZeroPred])⟩, u.imp_right fun ⟨U, Y, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ => ⟨U, Y, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756.trans core_arithmetic_eq_lem_8902⟩⟩
  obtain ⟨core_arithmetic_eq_lem_18448, deriv_norm_integral_le_lem⟩ := h_step_hyp_16592 (RingEquiv.refl ℂ) x (fun _ => rfl) ⟨wittSubspaceDef_836, wittSubspaceDef_836, norm_le_lem_972 _⟩
  clear h_step_hyp_16910
  obtain ⟨dg, -, -⟩ := artin_galois_le_lem_1020 h0 A2
  obtain ⟨-, Ha, H0⟩ := artin_galois_le_lem_1020 h0 A1
  obtain ⟨h_step_hyp_2680, h_step_hyp_51950, -⟩ := artin_galois_le_lem_1020 h0 h_step_hyp_60880
  rw [← artin_galois_eq_lem_1958 mvpolyPolyIdealDef_116] at dg ⊢
  have h_step_hyp_28904 : ∀ o, complexAnalyticDef_2 (a' o) ≤ H + U := by
    rintro (_ | i)
    exacts [(h_step_hyp_51950 ()).trans (le_add_of_nonneg_left H0), (Ha i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))]
  let ξ := Sum.elim a' (IsMvpolyPolyCoeffNeZeroPred ((artin_galois_exists_lem_240 𝒟.θ (C.θ M)) x))
  have nb : NumberField (⊥ : AlgClosureLoc10) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, IsHasSumEqPred⟩ : ∃ (k : AlgClosureLoc10) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧ finrank ℚ k ≤ U * d := by
    obtain ⟨k₀, _, d0, m0⟩ := h_step_hyp_2680.elim dg
    have h_step_hyp_62758 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, artin_galois_prop_lem_2656 ⊥ fun i => MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 k₀ (h_step_hyp_62758 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_step_hyp_62758)))).trans d0⟩
  have polynomial_rings_eventually_lem_36 : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → ArtinGaloisNs1728 O σ → ∀ a ∈ (⊥ : AlgClosureLoc10), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ artin_galois_le_lem_1782 ⊥ ξ i
  replace absSumDef_12 := absSumDef_12 k (mk (.inl none))
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := F.convex_measure_mem_lem_12 a wittSubspaceDef_836 absSumDef_12 fun i => mk (.inr i)
  obtain ⟨h_eq_hyp_9032, core_arithmetic_eq_lem_13336⟩ := hn k (absSumDef_12 F.z) m1
  replace h_eq_hyp_9032 : ∀ i, IsAlgebraic ℚ (measurableDef_2 𝒟 C C' x i) := Sum.rec h_eq_hyp_9032 fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, log_sum_prod_exists_lem i⟩ : k))
  obtain ⟨k₁, _, h_step_hyp_62300, h_mem_hyp_1502, core_arithmetic_eq_lem_13336, h_step_hyp_6176⟩ : ∃ (k₁ : AlgClosureLoc10) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, measurableDef_2 𝒟 C C' x i ∈ k₁) ∧
      (CoreArithmeticNs3204 k (measurableDef_2 𝒟 C C' x)).ncard ≤ U ∧ finrank ℚ k₁ ≤ U * finrank ℚ k := by
    have := artin_galois_prop_lem_2656 k h_eq_hyp_9032
    have u : (CoreArithmeticNs3204 k (measurableDef_2 𝒟 C C' x)).ncard ≤ U := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (log_sum_prod_exists_lem i)).trans (s' _ (log_sum_prod_exists_lem i)).symm))
      (OptimalSubvarieties.MatrixLinearNs1842.finrank_ncard_le_lem k _ fun i => artin_galois_le_lem_1782 k (measurableDef_2 𝒟 C C' x) (Sum.inl i)).1).trans core_arithmetic_eq_lem_13336
    exact ⟨_, this, le_sup_left, artin_galois_le_lem_1782 k _, u, OptimalSubvarieties.MatrixLinearNs1842.mvpoly_poly_tot_deg_iff_lem_8 A k h_eq_hyp_9032 u⟩
  obtain ⟨y, matrix_linear_nonempty_lem_12⟩ : ∃ y, PolynomialRingsNs1702 M x.1 k₁ y := ⟨_, (F.matrix_linear_nonempty_lem_12 wittSubspaceDef_836 (absSumDef_12.trans h_step_hyp_62300) h_mem_hyp_1502).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = IsMvpolyPolyCoeffNeZeroPred (C.θ M x.2) i := ⟨fun i => ⟨_, log_sum_prod_exists_lem (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, core_arithmetic_eq_zero_lem_70, matrix_linear_eq_lem_662⟩, lv⟩ := polynomial_rings_le_lem_124 _ wittSubspaceDef_836.2 k ω (absSumDef_12 F.matrix_linear_mem_lem_616) (absSumDef_12 F.IsMatrixLinearExistsPred624) hω
  obtain ⟨h_step_hyp_54740, h_step_hyp_27442⟩ := OptimalSubvarieties.MatrixLinearNs1842.finrank_ncard_le_lem ⊥ k mk
  obtain ⟨𝒮, h_mem_hyp_212, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = CoreArithmeticNs3204 ⊥ ξ \ {ξ} ∧ 𝒮.card ≤ finrank ℚ k := ⟨h_step_hyp_54740.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ h_step_hyp_54740.diff]; exact (Set.ncard_le_ncard Set.diff_subset h_step_hyp_54740).trans h_step_hyp_27442⟩
  have h_step_hyp_59176 : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, IsCoreArithmeticLePred400, polynomialRingsDef_1182⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := OptimalSubvarieties.MatrixLinearNs1842.core_arithmetic_eventually_lem_84 𝒮 (fun i val_fld_48 => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧ ArtinGaloisNs4 (B.X r) (artin_galois_exists_lem_240 𝒟.θ (C.θ M)) σ x x') ∧
      Sum.elim a' (IsMvpolyPolyCoeffNeZeroPred ((artin_galois_exists_lem_240 𝒟.θ (C.θ M)) x')) = val_fld_48 ∧
      IsCoreArithmeticExistsPred424 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ CoreArithmeticNs1070 B.E (((β * 2 ^ i) ^ 2) ^ c) (B.IsMatrixLinearLePred x') (B.IsMatrixLinearLePred x)) |(U : ℝ)| β I (by linarith)
    (abs_nonneg _) (fun i s _ hS => by
      have PolynomialRingsNs1210 : 2 ≤ β * 2 ^ i := SchemesCurvesNs650.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun u hu u' hu' e => by
        obtain ⟨_, -, rfl, -⟩ := hS u hu
        obtain ⟨_, -, rfl, -⟩ := hS u' hu'
        exact congrArg _ e]
      refine abs_sum_le_of_matrix_det_lem PolynomialRingsNs1210 (fun f => core_arithmetic_eq_lem_18220 x wittSubspaceDef_836 (MatrixLinearNs2372.F.dim (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ (C.θ M))) (coreArithmeticDef_62 M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans PolynomialRingsNs1210)))) _ (Finset.forall_mem_image.2 fun t ht => ?_)
      obtain ⟨x', ⟨σ, hσ, val_lt_lem_128⟩, rfl, nb⟩ := hS t ht
      obtain ⟨v1, v2, v3⟩ := cf σ (hσ none) (fun i => hσ (some i)) x x' val_lt_lem_128 IsPolynomialRingsEqPred1002 artinGaloisDef_534
      exact ⟨x', ⟨v1, v2, nb⟩, v3, rfl⟩)
    ((Nat.cast_le.2 cS).trans (IsCoreArithmeticLePred400.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  rw [Nat.abs_cast] at sj
  have sumDef_200 := log_height_le_lem_88 y
  have z0 := log_height_le_lem_88 z
  have primeDef_224 := log_le_lem_464 k
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have IsPolynomialRingsExistsPred146 : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + discrFinrankLogDef_6 k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + discrFinrankLogDef_6 k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right abelianHeightsDef_260 (sq_nonneg _)) ((matrix_linear_eq_of_mvpoly_poly_lem_4 SchemesCurvesNs650 polynomialRingsDef_1182 u v).2.2.2 s complexAnalyticDef_38 complexAnalyticDef_128)
  have matrix_linear_mem_lem_1976 := fun i u c' v w abelianHeightsDef_260 => le i u c' v w 0 abelianHeightsDef_260 le_rfl (sq_nonneg _)
  simp only [add_zero] at matrix_linear_mem_lem_1976
  obtain ⟨idealNormIdealDiscrDef_2, hl⟩ : ∃ idealNormIdealDiscrDef_2, idealNormIdealDiscrDef_2 = 3 * (H + U) + 1 := ⟨_, rfl⟩
  have e1 := OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs88.artin_galois_prop_of_val_lem_14 a.G.f.val_fld_3218 ⊥ 1 one_pos polynomial_rings_eventually_lem_36 _ ξ k 𝒮
    (fun t => idealNormIdealDiscrDef_2 + U ^ 3 * ((ht y + ht z + discrFinrankLogDef_6 k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log val_fld_682 + Y))) hk h_mem_hyp_212 fun val_fld_48 h' k' _ IsCoreArithmeticLePred110 h_lt_hyp_1590 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := h_mem_hyp_212.le h'
      obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := hj fun i => σ₀ (ξ i)
      show ConvexMeasureNs1494 k' _ (idealNormIdealDiscrDef_2 + U ^ 3 * ((ht y + ht z + discrFinrankLogDef_6 k) * (1 / (β * 2 ^ j fun i => σ₀ (ξ i)) ^ 2) + (Real.log val_fld_682 + Y)))
      generalize j _ = i at mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (OptimalSubvarieties.MatrixLinearNs1842.abelian_heights_exists_lem_144 a.wt h0 k' (IsCoreArithmeticLePred110 (mk (.inl o))) (h_lt_hyp_1590 (.inl o)) ho (h_step_hyp_28904 o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (OptimalSubvarieties.MatrixLinearNs1842.artin_galois_prop_of_ncard_val_lem A a.wt ⊥ k k' hk one_pos polynomial_rings_eventually_lem_36 h_eq_hyp_9032 core_arithmetic_eq_lem_13336 s0 IsCoreArithmeticLePred110 h_lt_hyp_1590
        (t := (ht y + ht z + discrFinrankLogDef_6 k) * (1 / (β * 2 ^ i) ^ 2) + (Real.log val_fld_682 + Y)) (by positivity) fun σ witt_subspace_eq_lem_2272 s2 k₃ _ h_step_hyp_9928 abelian_heights_eq_lem_2914 val_fld_1812 => ?_).mono
        (fun _ u => u) (add_le_add (by rw [Nat.cast_one, Real.log_one, hl]; positivity) le_rfl)
      have witt_subspace_eq_lem_3180 : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      have s1 := artinGaloisDef_710 σ (witt_subspace_eq_lem_3180 none)
      obtain ⟨x', val_lt_lem_128, e⟩ := F.val_lt_lem_128 a s1 wittSubspaceDef_836
      have e' : Sum.elim a' (IsMvpolyPolyCoeffNeZeroPred ((artin_galois_exists_lem_240 𝒟.θ (C.θ M)) x')) = fun i => σ₀ (ξ i) :=
        funext (Sum.rec (fun o => (fx o).symm) fun i => (congrFun (matrix_linear_eq_lem_8806 val_lt_lem_128) i).trans (s2 (.inr i)))
      obtain ⟨p1, r1⟩ := F.matrix_linear_nonempty_lem_12 wittSubspaceDef_836 (absSumDef_12.trans h_step_hyp_9928) abelian_heights_eq_lem_2914
      obtain ⟨p2, r2⟩ := F.matrix_linear_nonempty_lem_12 val_lt_lem_128.2.1 (absSumDef_12.trans h_step_hyp_9928) (e ▸ val_fld_1812)
      have hy := (finrank_lt_lem_86 h0 fun i => (p1.2.2 i).trans (matrix_linear_nonempty_lem_12.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + discrFinrankLogDef_6 k by linarith only [z0, primeDef_224])
      have hz := (finrank_lt_lem_86 h0 fun i => (r1.2 i).trans (core_arithmetic_eq_zero_lem_70.2 i).symm).trans_le (show ht z ≤ ht y + ht z + discrFinrankLogDef_6 k by linarith only [sumDef_200, primeDef_224])
      have A2 := (matrix_linear_eq_of_mvpoly_poly_lem_4 SchemesCurvesNs650 polynomialRingsDef_1182 mvpolyPolyDef_950 l1).2.1.trans' SchemesCurvesNs650
      rw [← e]
      rcases core_arithmetic_eq_lem_9840 with rfl | euclid_norm_eq_lem_8
      · by_cases o : x'.1 ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) x.1)
        · refine OptimalSubvarieties.MatrixLinearNs1842.ConvexMeasureNs1494.mono (log_prop_of_val_lem a.wt h_eq_hyp_7516 ((coreArithmeticDef_1350 _ PolynomialRingsNs498 _ _ k₃ _ r1 r2.1).resolve_left deriv_norm_integral_le_lem) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨artin_galois_eq_lem_5246 m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.log_eventually_lem_8 wittSubspaceDef_836 val_lt_lem_128.2.1 (fun w => ne (e'.symm.trans (congrArg (Sum.elim a') w))) o
                ((lv _ val_lt_lem_128.2.1.2 O v (artin_galois_eq_lem_5246 m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith only [matrix_linear_mem_lem_1976 0 mvpolyPolyDef_950 _ le_rfl _ hz]
        · exact ((h_eq_hyp_5966 _ _ k₃ _ _ p1 p2).2.resolve_right (h_step_hyp_16592 _ _ witt_subspace_eq_lem_3180 val_lt_lem_128).1).mono (fun O m => ⟨artin_galois_eq_lem_5246 m .inl, .inl o⟩)
            (by linarith only [lL, matrix_linear_mem_lem_1976 0 mvpolyPolyDef_950 _ l1 _ hy])
      rcases (sum_mem_of_ideal_lem_10 _ A2 (U + ⌈(β * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))
        _ _ k₃ _ _ p1 p2).1 with w | ⟨𝔮, N₁, abelianHeightsDef_260, w⟩
      · exact w.mono (fun O m => artin_galois_eq_lem_5246 m .inl) (by linarith only [lL, matrix_linear_mem_lem_1976 i mvpolyPolyDef_950 _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := finrank_exists_lem_28 σ hk (k₃ := k₃) (fun t u => (witt_subspace_eq_lem_2272 t u).symm ▸ bot_le (a := k₃) u)
        (Sum.rec (fun o => Set.mem_of_eq_of_mem (witt_subspace_eq_lem_3180 o) (h_step_hyp_9928 (mk (.inl o)))) fun i => val_fld_1812 (.inr (.inl i)))
      rcases artin_galois_eq_lem_2710 _ A2 _ _ k₀ (k ⊔ k₀) ⟨finrank_exists_lem_6 val_lt_lem_128.2.1, inferInstance, s1 _ F.prop_fld_264 ▸ linear_recurrence_eq_lem_228 _ (absSumDef_12 F.prop_fld_264), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.IsSumEqPred54 s1 val_lt_lem_128) (s, t)) (linear_recurrence_eq_lem_228 _ (log_sum_prod_exists_lem (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨finrank_exists_lem_6 wittSubspaceDef_836, inferInstance,
          le_sup_left (a := k) (absSumDef_12 F.prop_fld_264), fun s t => le_sup_left (a := k) (log_sum_prod_exists_lem (.inr (.inr (.inr (s, t)))))⟩ with v | v
      · exact (euclid_norm_eq_lem_8 ⟨x', ⟨σ, witt_subspace_eq_lem_3180, val_lt_lem_128⟩, e', ⟨𝔮, N₁, abelianHeightsDef_260.trans (matrix_linear_eq_of_mvpoly_poly_lem_4 SchemesCurvesNs650 polynomialRingsDef_1182 mvpolyPolyDef_950 l1).2.2.1, w⟩, v⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le h_step_hyp_9928 linear_recurrence_eq_lem_836)).1 v).mono (fun O m => artin_galois_eq_lem_468 (artin_galois_eq_lem_5246 m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith only [lL, le i mvpolyPolyDef_950 _ le_rfl (discrFinrankLogDef_6 k₀) _ (by linarith only [f1, sumDef_200, z0]) (Nat.cast_nonneg _) f2])
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + discrFinrankLogDef_6 k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + discrFinrankLogDef_6 k) / β + Y :=
    fun c' v u w => (matrix_linear_mem_lem_1976 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (two_pos.trans_le SchemesCurvesNs650) (matrix_linear_eq_of_mvpoly_poly_lem_4 SchemesCurvesNs650 polynomialRingsDef_1182 (Nat.zero_le _) v).2.1) le_rfl)
  have h_ne_zero_hyp_1158 := two_pos.trans_le SchemesCurvesNs650
  have e2 := (combinatorics_graph_eq_lem_5898 _ k z _ core_arithmetic_eq_zero_lem_70 (((coreArithmeticDef_1350 _ PolynomialRingsNs498 _ _ k z core_arithmetic_eq_zero_lem_70 core_arithmetic_eq_zero_lem_70.1).resolve_left deriv_norm_integral_le_lem).mono (fun _ => .inl)
    (witt_subspace_le_of_fin_place_ideal_lem_2 _ le_rfl _ (by linarith only [sumDef_200, primeDef_224])))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_hyp_6934) (by positivity))
  have matrix_linear_eq_lem_9940 := hb x IsPolynomialRingsEqPred1002 artinGaloisDef_534 k k₁ (fun i => ⟨α i, mk (.inl (some i))⟩) ω (fun _ => rfl) hω y (U * ((ht y + ht z + discrFinrankLogDef_6 k) / β + Y)) (by positivity) (absSumDef_12 F.z) m1 matrix_linear_nonempty_lem_12 nm
    (((a.wt k).2.2.2 k₁ _ _ U h_step_hyp_62300).2 h_step_hyp_6176 (((h_eq_hyp_5966 _ _ k₁ y y matrix_linear_nonempty_lem_12 matrix_linear_nonempty_lem_12).2.resolve_right core_arithmetic_eq_lem_18448).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, .inr u⟩) (witt_subspace_le_of_fin_place_ideal_lem_2 _ l1 _ (by linarith only [z0, primeDef_224]))))
  have ha : ht (k := k) (fun i => ⟨α i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (finrank_lt_lem_86 h0 fun i => (b i).symm).trans_le c
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  rw [hl] at e1
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have h_le_hyp_13100 : (U : ℝ) + 1 ≤ Q := by exact_mod_cast matrix_linear_ne_zero_lem_334
  obtain ⟨matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := abelian_heights_le_lem_14 (X := d + H + 2) sumDef_200 z0 primeDef_224 PolynomialRingsNs994 CoreArithmeticNs2152 H0 (Nat.cast_nonneg _) (Nat.cast_le.2 cS) (Nat.one_le_cast.2 h_step_hyp_59176)
    (le_trans (by exact_mod_cast IsHasSumEqPred) (mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ _ by linarith only [H0]) (Nat.cast_nonneg U)))
    (by linarith only [d0]) h_eq_hyp_106 (by
      rw [Nat.cast_one, Real.log_one, add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_right zero_le_two (Real.log_two_lt_d9.le.trans (by norm_num))) ha hY hβ sj witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 h_le_hyp_13100 e1 e2
    (matrix_linear_eq_lem_662.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_hyp_6934) (by positivity))) matrix_linear_eq_lem_9940
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ d + H + 2 := by linarith only [d0, H0]
  have MatrixLinearNs1970 : H ≤ d + H + 2 := by linarith only [d0]
  generalize d + H + 2 = X at PolynomialRingsNs1210 MatrixLinearNs1970 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 ⊢
  have CoreArithmeticNs1878 : (1 : ℝ) ≤ Q := by linarith only [h_le_hyp_13100, PolynomialRingsNs994]
  have h_step_hyp_47392 : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith only [PolynomialRingsNs1210]) CoreArithmeticNs1878).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le CoreArithmeticNs1878 (by linarith only [PolynomialRingsNs1210])) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := OptimalSubvarieties.MatrixLinearNs1842.abelian_heights_prop_of_deg_lem h0 𝒟.α (x := MatrixLinearNs2372.F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, cc none) x.1) ⟨k₁, inferInstance, le_rfl, fun i => h_mem_hyp_1502 (.inl (i, _))⟩
    (fun i => ((artin_galois_le_lem_1020 h0 ⟨k₁, inferInstance, y, le_rfl, matrix_linear_nonempty_lem_12.2.2, matrix_linear_eq_lem_8308⟩).2.1 (i, _) :)) (sumDef_200.trans matrix_linear_eq_lem_8308) matrix_linear_eq_lem_1834
  have convexMeasureDef_106 := artin_galois_eq_lem_8114 h0 n1 polynomial_rings_not_lem_24
  rw [OptimalSubvarieties.MatrixLinearNs1842.abelian_heights_eq_lem_2532 𝒟 (ArtinGaloisNs298.P.mvpoly_poly_iff_lem_150 n0)] at convexMeasureDef_106
  have polynomial_rings_le_lem_1608 := (artin_galois_le_lem_1020 h0 ⟨k, inferInstance, ω, le_rfl, hω, core_arithmetic_eq_lem_18972⟩).2.1
  have CoreArithmeticNs3124 := sumDef_200.trans matrix_linear_eq_lem_8308
  have polynomial_rings_le_lem_1756 := mul_le_mul_of_nonneg_right h_le_hyp_13100 CoreArithmeticNs3124
  have polynomial_rings_le_lem_1080 := le_mul_of_one_le_left CoreArithmeticNs3124 CoreArithmeticNs1878
  obtain ⟨k₂, n₂, w, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := artin_galois_eq_of_card_lem_6 h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    · exact (Ha i).trans (by linarith only [MatrixLinearNs1970, h_step_hyp_47392, polynomial_rings_le_lem_1080, CoreArithmeticNs3124])
    · exact (congrArg complexAnalyticDef_2 (mul_div_mul_comm _ _ _ _)).trans_le ((core_arithmetic_eq_lem_22820 h0 (m1 (i.1.1, i.2.1)) (log_sum_prod_exists_lem (.inr (.inl (i.1.2, i.2.2))))).trans
        ((add_le_add (convexMeasureDef_106 _) (polynomial_rings_le_lem_1608 (i.1.2, i.2.2))).trans (by linarith only [polynomial_rings_le_lem_1756, CoreArithmeticNs3124])))) (by positivity) (by omega)
  exact ⟨k₂, n₂, w, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516.trans (ArtinGaloisNs298.P.abelian_heights_le_lem_14 bQ PolynomialRingsNs1210 (by linarith only [CoreArithmeticNs1878]))⟩
end MixedShimuraBounds.MatrixLinearNs2802
