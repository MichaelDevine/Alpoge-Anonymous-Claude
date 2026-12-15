import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites
import Proofs.ComplexAnalytic.PMatrixLinearNs774

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.C
open MatrixLinearNs2372 Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
open CoreArithmeticNs1418 (E absDef_436 ContainsSpecialLinear ConvexMeasureNs1340 CoreArithmeticNs226 CardStruct90 CoreArithmeticNs2090 polynomialRingsDef_1176 Ext IsPolynomialRingsEqPred1404 polynomialRingsDef_766)
open CoreArithmeticNs1418.P (MatrixLinearNs774 ConvexMeasureDynNs matrix_linear_le_lem_2338 sumDef_210 CoreArithmeticNs1748 MatrixLinearNs2180 complexAnalyticDef_78 complexAnalyticDef_2 absDef_232 MatrixLinearNs996 complexAnalyticDef_58 MatrixLinearNs1324)
open OptimalSubvarieties (absDef_574 tau_2 submoduleDef_176 tensorLiouvilleDef_74)
open MatrixLinearNs2726 (CoreArithmeticNs2252 CoreArithmeticNs3798 IsMatrixLinearMemPred44)
variable {g r : ℕ}

def IsMatrixAbsExistsPred14 (τ : ArtinGaloisNs1088 g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν
def mvpolyPolySumDef_62 (i : Option (Fin g)) (u : MatrixLinearNs774 g) : ℂ := i.elim 1 u
abbrev CoreArithmeticNs2062 (g M : ℕ) := MatrixLinearNs1568 g M × Option (Fin g) × Option (Fin g)
def mvpolyPolyDef_182 (M : ℕ) (a : CoreArithmeticNs2062 g M) (p : complexAnalyticDef_90 g × MatrixLinearNs774 g) : ℂ :=
  sumDef_210 M a.1 (fun u => mvpolyPolySumDef_62 a.2.1 u * mvpolyPolySumDef_62 a.2.2 u * complexAnalyticDef_58 p.2 u) p.1 / MatrixLinearNs2180 M p.1
def complexAnalyticDef_138 (M : ℕ) : MatrixLinearNs996 g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g → complexAnalyticDef_90 g → ℂ :=
  Sum.elim (absDef_232 M) (Sum.elim (fun p v => complexAnalyticDef_78 M v p.1 p.2) fun p v => complexAnalyticDef_2 M v p.1 p.2)
def absDef_316 (g M : ℕ) : Set (complexAnalyticDef_90 g × MatrixLinearNs774 g) := {p | p.1 ∈ ConvexMeasureNs1340 g ∧ CoreArithmeticNs1748 M 0 0 (complexAnalyticDef_58 p.2) p.1 ≠ 0}
def MatrixLinearNs342 (M : ℕ) {ν : Type} (φ : ν → complexAnalyticDef_90 g × MatrixLinearNs774 g → ℂ) (b : ℕ) (f : complexAnalyticDef_90 g × MatrixLinearNs774 g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ p ∈ absDef_316 g M, f p = MvPolynomial.eval (fun a => φ a p) P
def log_sum_prod_exists_lem (M : ℕ) : CoreArithmeticNs2062 g M ⊕ CoreArithmeticNs2062 g M → complexAnalyticDef_90 g × MatrixLinearNs774 g → ℂ := Sum.elim (fun a p => mvpolyPolyDef_182 M a (p.1, 0)) (mvpolyPolyDef_182 M)
def mvpoly_poly_le_of_submodule_lem (τ : complexAnalyticDef_90 g) (z : MatrixLinearNs774 g) (w : ℂ) : complexAnalyticDef_90 (g + 1) := mvpolyPolySuppDef_10 (of fun i j =>
  Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i)
def complexAnalyticDef_34 (I : Type) [Fintype I] : List (CoreArithmeticNs2252 I) := Finset.univ.toList.map fun l x => (√(1 + x l * x l))⁻¹
def matrix_linear_eq_lem_120 (o : Option (complexAnalyticDef_106 r)) (j : Fin r) : ℂ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def IsFinrankHasSumSumExistsPred (T : ArtinGaloisNs1088 (g + r)) : ArtinGaloisNs1088 r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)
def MatrixLinearNs2108 (T : ArtinGaloisNs1088 (g + r)) : Prop := T.IsSymm ∧ IsMatrixAbsExistsPred14 (tau_2 T) ∧ (∀ i j, |(T i j).re| ≤ (g + 2) ^ 2) ∧
  ∃ α : Matrix (Fin g) (Fin r) ℝ, (∀ i j, |α i j| ≤ 3 / 2) ∧ (submoduleDef_176 T).map im = (tau_2 T).map im * α

def CoreArithmeticNs3114 : Prop := ∀ g M, MatrixLinearNs1324 g M → ∀ (c : MatrixLinearNs1568 g M) i j k l,
  CoreArithmeticNs226 (complexAnalyticDef_138 M) 100 fun v => sumDef_210 M c (fun u => mvpolyPolySumDef_62 i u * mvpolyPolySumDef_62 j u * mvpolyPolySumDef_62 k u * mvpolyPolySumDef_62 l u) v / MatrixLinearNs2180 M v
def IsDerivInjCardExistsPred : Prop := (∀ g (v : complexAnalyticDef_90 g), IsMatrixAbsExistsPred14 (sym v) → v ∈ ConvexMeasureNs1340 g) ∧ ∀ g M b, CoreArithmeticNs1418.CoreArithmeticNs3170 g M b →
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (L : List (CoreArithmeticNs2252 Λ)) (T : (Λ → ℝ) → complexAnalyticDef_90 g),
    Fintype.card Λ = 2 * Fintype.card (complexAnalyticDef_106 g) ∧ CardStruct90 L 10 (E 3 b) ∧ (∀ f ∈ L, CoreArithmeticNs3798 f) ∧
    (∀ t, T t ∈ ConvexMeasureNs1340 g ∧ Function.Injective (fderiv ℝ T t)) ∧ (∀ v, IsMatrixAbsExistsPred14 (sym v) → v ∈ Set.range T) ∧
    (∀ p, CoreArithmeticNs2090 L (E 3 b) fun t => T t p) ∧ ∀ a, CoreArithmeticNs2090 L (E 4 b) fun t => mvpolyPolyDef_182 M a (T t, 0)
def PolynomialRingsMapsNs : Prop := ∀ g r, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (Y : (I → ℝ) → ArtinGaloisNs1088 (g + r)),
  Fintype.card I ≤ 2 * (g + r) ^ 2 ∧ IsMatrixLinearMemPred44 4 (complexAnalyticDef_34 I) ∧ Function.Injective Y ∧
  (∀ i j, CoreArithmeticNs2090 (complexAnalyticDef_34 I) (3 * g + 9) fun x => Y x i j) ∧ (∀ x, MatrixLinearNs2108 (Y x)) ∧
  ∀ b, absDef_436 3 (g + 8) ≤ b → ∀ T, MatrixLinearExpansionNs b T → T ∈ Set.range Y
def CoreArithmeticNs2176 : Prop := ∀ g (τ : complexAnalyticDef_90 g) (z : MatrixLinearNs774 g) (w : ℂ) (α : Fin g → ℝ),
  (sym (mvpoly_poly_le_of_submodule_lem τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (mvpoly_poly_le_of_submodule_lem τ z w) i.castSucc (Fin.last g) = z i ∧
    sym (mvpoly_poly_le_of_submodule_lem τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (mvpoly_poly_le_of_submodule_lem τ z w) i.castSucc j.castSucc = sym τ i j) ∧
  (IsMatrixAbsExistsPred14 (sym τ) → (∀ i, |(z i).re| ≤ 3 / 4) → |w.re| ≤ 3 / 4 → (∀ i, (g + 1) * |α i| ≤ 3 / 4) →
    (fun i => (z i).im) = (sym τ).map im *ᵥ α → 2 * ∑ i, ∑ j, |polynomialRingsDef_766 τ i j| + 1 ≤ w.im → IsMatrixAbsExistsPred14 (sym (mvpoly_poly_le_of_submodule_lem τ z w)))
def CoreArithmeticNs780 : Prop := ∀ g Λ (a b : Fin g → ℝ) F (p : complexAnalyticDef_90 g × MatrixLinearNs774 g), 0 < Λ → ConvexMeasureDynNs F → p.1 ∈ ArtinGaloisNs2080 g →
  AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × MatrixLinearNs774 g => matrix_linear_le_lem_2338 Λ a b (fun u => F u * complexAnalyticDef_58 p.2 u) p.1) p ∧
  ∀ ξ, fderiv ℂ (fun p : complexAnalyticDef_90 g × MatrixLinearNs774 g => matrix_linear_le_lem_2338 Λ a b (fun u => F u * complexAnalyticDef_58 p.2 u) p.1) p ξ =
    matrix_linear_le_lem_2338 Λ a b (fun u => (Real.pi * I * (u ⬝ᵥ sym ξ.1 *ᵥ u) + u ⬝ᵥ ξ.2) * F u * complexAnalyticDef_58 p.2 u) p.1
def PolynomialRingsNs300 : Prop := ∀ g M, MatrixLinearNs1324 g M → ∀ v ∈ ConvexMeasureNs1340 g, ∀ (z : MatrixLinearNs774 g) (α : Fin g → ℝ), (∀ j, |α j| ≤ 3) →
  (fun i => (z i).im) = (sym v).map im *ᵥ α → CoreArithmeticNs1748 M 0 0 (complexAnalyticDef_58 ((2 * Real.pi * I) • z)) v ≠ 0
def CoreArithmeticNs1244 : Prop := ∀ g r M (T : ArtinGaloisNs1088 (g + r)) (k : tensorLiouvilleDef_74 g r M), T.IsSymm → OptimalSubvarieties.co M T k =
  ex (matrix_linear_eq_lem_120 k.1 ⬝ᵥ IsFinrankHasSumSumExistsPred T *ᵥ matrix_linear_eq_lem_120 k.1 / 2) * sumDef_210 M k.2 (complexAnalyticDef_58 ((2 * Real.pi * I) • submoduleDef_176 T *ᵥ matrix_linear_eq_lem_120 k.1)) (mvpolyPolySuppDef_10 (tau_2 T))
def ComplexAnalyticNs182 : Prop := ∀ g M, MatrixLinearNs1324 g M → ∃ (ν : Type) (_ : Fintype ν) (den : ν → complexAnalyticDef_90 g × MatrixLinearNs774 g → ℂ),
  Fintype.card ν ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2 ∧ (∀ a, MatrixLinearNs342 M (log_sum_prod_exists_lem M) (g + 1) (den a) ∧ ∀ p ∈ absDef_316 g M, den a p ≠ 0) ∧
  ∀ a, AnalyticOnNhd ℂ (Sum.elim (log_sum_prod_exists_lem M) (fun a p => (den a p)⁻¹) a) (absDef_316 g M) ∧ ∀ ξ,
    MatrixLinearNs342 M (Sum.elim (log_sum_prod_exists_lem M) fun a p => (den a p)⁻¹) M fun p => fderiv ℂ (Sum.elim (log_sum_prod_exists_lem M) (fun a p => (den a p)⁻¹) a) p ξ
def CoreArithmeticNs2106 : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (ι : Type) (c : ι → ℂ) (ℓ : ι → V →L[ℂ] ℂ)
  (j : ι → ℕ) (v : V) (s ρ : ℝ), 0 < s → 0 < ρ → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + s * ‖ℓ n‖) * ρ ^ j n) →
  ContDiffAt ℂ 1 (fun p : V × ℂ => ∑' n, c n * exp (ℓ n p.1) * p.2 ^ j n) (v, 0)
def CoreArithmeticNs1770 : Prop := ∀ g M (K : ℕ), MatrixLinearNs1324 (g + 1) M → 2 * K < M → ∀ a : CoreArithmeticNs2062 g M,
  ∃ (Φ : complexAnalyticDef_90 (g + 1) × ℝ → ℂ) (c : CoreArithmeticNs2062 (g + 1) M → ℂ), ∀ τ z w,
    (τ ∈ ConvexMeasureNs1340 g → (∃ l : ℝ, mvpoly_poly_le_of_submodule_lem τ z (w + l * I) ∈ ArtinGaloisNs2080 (g + 1)) → ContDiffAt ℝ 1 Φ (mvpoly_poly_le_of_submodule_lem τ z w, 0) ∧
      Φ (mvpoly_poly_le_of_submodule_lem τ z w, 0) = ex (K ^ 2 * w / 2) * mvpolyPolyDef_182 M a (τ, (2 * Real.pi * I * K) • z)) ∧
    ∀ l : ℝ, mvpoly_poly_le_of_submodule_lem τ z (w + l * I) ∈ ArtinGaloisNs2080 (g + 1) → Φ (mvpoly_poly_le_of_submodule_lem τ z w, Real.exp (-(Real.pi * l))) =
      Real.exp (Real.pi * l * K ^ 2) * ∑ d, c d * mvpolyPolyDef_182 M d (mvpoly_poly_le_of_submodule_lem τ z (w + l * I), 0)
def CombinatoricsGraphNs804 : Prop := ∀ (I Λ N B ν : Type) [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Fintype N] [Fintype B]
  [Fintype ν] (L : List (CoreArithmeticNs2252 Λ)) (L' : List (CoreArithmeticNs2252 I)) (c b : ℕ) (T : (Λ → ℝ) → B → ℂ) (Y : ℝ → N → (I → ℝ) → B → ℂ)
  (f : ℝ → ν → (B → ℂ) → ℂ) (φ : N × ν → polynomialRingsDef_1176 I) (Φ : N × ν → (I → ℝ) × ℝ → ℂ), 16 ≤ b → CardStruct90 L c b → (∀ u ∈ L, CoreArithmeticNs3798 u) →
  Fintype.card I ≤ b → Fintype.card N ≤ b → Fintype.card Λ ≤ b → Fintype.card Λ = 2 * Fintype.card B →
  (∀ j, CoreArithmeticNs2090 L b fun t => T t j) → (∀ t, Function.Injective (fderiv ℝ T t)) → (∀ q k j, CoreArithmeticNs2090 (complexAnalyticDef_34 I) b fun x => Y q k x j) →
  (∀ q a, (CoreArithmeticNs2090 L b fun t => f q a (T t)) ∧ ∀ t, DifferentiableAt ℝ (f q a) (T t)) → (∀ a, IsPolynomialRingsEqPred1404 (φ a)) →
  (∀ a x, ContDiffAt ℝ 1 (Φ a) (x, 0) ∧ Φ a (x, 0) = φ a x) →
  (∀ x₀, ∀ᶠ p in 𝓝 ((x₀, 0) : (I → ℝ) × ℝ), 0 < p.2 → ∀ k, Y p.2 k p.1 ∈ Set.range T ∧
    ∀ a, Φ (k, a) p = f p.2 a (Y p.2 k p.1)) → Ext (complexAnalyticDef_34 I) φ L' → CardStruct90 L' (c + 3) b
def ContInjCardStruct2 (g r M b b' : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (CoreArithmeticNs2252 I)) (K : MatrixLinearNs2726.ArtinGaloisNs950 14)
  (Y : (I → ℝ) → ArtinGaloisNs1088 (g + r)) (s : polynomialRingsDef_1176 I), Fintype.card I ≤ b' ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b' ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (MatrixLinearNs2726.pull e))) ∧ Continuous Y ∧ Function.Injective Y ∧ (∀ t, Y t ∈ absDef_574 g r ∧ s t ≠ 0) ∧
  (∀ p, MatrixLinearExpansionNs b p → p ∈ Set.range Y) ∧ (∀ i j, CoreArithmeticNs2090 L b' fun t => Y t i j) ∧ ∀ k, CoreArithmeticNs2090 L b' fun t => s t * OptimalSubvarieties.co M (Y t) k
def CoreArithmeticNs1060 : Prop := ∀ g r M b R, CoreArithmeticNs1418.CoreArithmeticNs3170 (g + 1) M b → b ≤ R → g + r ≤ R → ContInjCardStruct2 g r M R (E 8 R)
def IsComplexAnalyticEqPred38 : Prop := IsDerivInjCardExistsPred → PolynomialRingsMapsNs → CoreArithmeticNs2176 → PolynomialRingsNs300 → CoreArithmeticNs1244 → ComplexAnalyticNs182 → CoreArithmeticNs1770 → CombinatoricsGraphNs804 → CoreArithmeticNs1060
def IsMatrixLinearEqPred1772 : Prop := (∀ g M, ConvexMeasureSitesNs 5 g M → CoreArithmeticNs1418.CoreArithmeticNs3170 g M (E 20 M)) → CoreArithmeticNs1244 → CoreArithmeticNs780 → CoreArithmeticNs1060 → IsMvpolyPolyTotDegEqZeroPred

end ArtinGaloisNs298.C
