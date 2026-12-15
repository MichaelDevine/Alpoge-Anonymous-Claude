import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1036MvpolyPolyTot
import Proofs.MatrixLinear.MatrixLinearNs1036DerivCoeffNat

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1036
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric MvPolynomial OptimalSubvarieties.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open ArtinGaloisNs298 (IsAbsLePred72 IsMvpolyPolyTotDegEqZeroPred ConvexMeasureSitesNs CombinatoricsGraphNs938)
open CoreArithmeticNs1418 (E)
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436

def IsSubmoduleAbsExistsPred8 (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → ConvexMeasureNs1540 𝔥 T → MatrixLinearNs466 𝔥 N →
  ∃ h : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → AbelianHeightsNs14 (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    core_arithmetic_le_lem 𝔥 = Submodule.span ℂ (Set.range fun k => toC (combinatoricsGraphDef_32 (h k)))

def MatrixLinearNs770 (a b R : ℕ) : ℕ := CoreArithmeticNs1418.absDef_436 (a + 40) (b + a + E 9 R)
theorem mvpoly_poly_prop_lem_134 (cn : IsMvpolyPolyTotDegEqZeroPred) {M R : ℕ} (core_arithmetic_le_lem_4034 : ConvexMeasureSitesNs 6 g M) (scheme_eq_lem_284 : CombinatoricsGraphNs938 g r M R) (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
    (S : Finset (ArtinGaloisNs1088 (g + r))) (v : ArtinGaloisNs1088 (g + r) → ι → ℤ) (f : β → MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ)
    (Q : L → MvPolynomial (ι ⊕ EuclideanPlaneR2 (g + r)) ℂ) : 0 < e → 1 ≤ Y → (∀ k, CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ δ (f k)) →
    (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, ArtinGaloisNs298.MatrixLinearExpansionNs R p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (matrix_linear_eq_lem_166 p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    MatrixLinearNs770 (Fintype.card ι) (δ + e) R * Y ^ (1 / (e : ℝ)) < S.card →
    ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → ArtinGaloisNs1088 (g + r)) (d : ℂ → ι → ℂ), IsTensorLiouvilleMemPred8 T ∧ ComplexAnalyticNs154 d ∧ T 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ IsMvpolyPolyMatrixExistsPred142 1 d ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (matrix_linear_eq_lem_166 (T t))) (Q l) = 0 :=
  cn g M core_arithmetic_le_lem_4034 r R scheme_eq_lem_284 δ e ι L β Y S v f Q
attribute [local irreducible] MatrixLinearNs770

theorem matrix_linear_prop_of_mvpoly_poly_lem_66 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (cn : IsMvpolyPolyTotDegEqZeroPred) {M R₀ δ m e : ℕ} (core_arithmetic_le_lem_4034 : ConvexMeasureSitesNs 6 g M) (scheme_eq_lem_284 : CombinatoricsGraphNs938 g r M R₀) {𝔲 : Sub r}
    {D : TensorLiouvilleNs16 g r M 𝔲} (ha : D.WittSubspaceNs1056) {W : Set (ArtinGaloisNs1088 (g + r))} {β : Type} {f : β → MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ}
    (f1 : ∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) (f2 : ∀ T ∈ absDef_574 g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ W) {g₁ r₁ : ℕ}
    {c : ℝ} (ms : IsSubmoduleAbsExistsPred8 (g₁ + g) (r₁ + r) c m) (e0 : 0 < e) {μ μ' : ℕ} (hδ : (μ + μ' + 1) * 3 ≤ δ) {s : ArtinGaloisNs1088 (g₁ + r₁)}
    (hs : IsSubmoduleMatrixAbsLePred c s) {k N : ℕ} {Y : ℝ} (core_arithmetic_le_lem_1694 : ((N + 2) ^ m : ℕ) ≤ Y) {S : Finset (ArtinGaloisNs1088 (g + r))}
    (hS : ∀ p ∈ S, (IsAbsLePred72 p ∧ IsSubmoduleMatrixAbsLePred c p) ∧ p ∈ W ∧ D.matrixLinearDef_510 (D.coreArithmeticDef_62 p) = k ∧ ∃ 𝔥, ConvexMeasureNs1540 𝔥 (zmodDef_96 s p) ∧ MatrixLinearNs466 𝔥 N ∧
      finrankSubmoduleDef_2 (core_arithmetic_le_lem 𝔥) (zmodDef_96 s p) = μ ∧ finrankSubmoduleDef_8 (core_arithmetic_le_lem 𝔥) (zmodDef_96 s p) = μ' ∧ ∀ T ∈ absDef_574 g r, ConvexMeasureNs1540 𝔥 (zmodDef_96 s T) → T ∈ D.coreArithmeticDef_62 p)
    (hC : MatrixLinearNs770 (Fintype.card (derivCoeffNatDegDef (g₁ + g + (r₁ + r)))) (δ + e) R₀ * Y ^ (1 / (e : ℝ)) < S.card) :
    ∃ T : ℂ → ArtinGaloisNs1088 (g + r), T 0 ∈ S ∧ IsTensorLiouvilleMemPred8 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ W) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
      ∀ 𝔩, ArtinGaloisNs1668 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ submoduleAbsDef 𝔩 (T 0)) → IsMvpolyPolyMatrixExistsPred142 (1 + finrankDef_12 (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 (T 0)) (T 0)) (artinGaloisDef_934 T) := by
  classical
  obtain ⟨L, R, derivDef_48, hR⟩ := MvpolyPolyDerivStruct (g₁ + g + (r₁ + r)) μ μ' (artinGaloisDef_1040 (g₁ + g + (r₁ + r)) × artinGaloisDef_1040 (g₁ + g + (r₁ + r)))
  have rk := (l.val_fld_678 (g₁ + g) (r₁ + r)).1
  have red := fun p hp => ((l.val_fld_366 g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1.2
  choose! 𝔥 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 using fun p hp => (hS p hp).2.2.2
  choose! H mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  have dt : ∀ p ∈ S, matrix_linear_eq_lem_14106 (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = core_arithmetic_le_lem (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (polynomial_rings_eq_lem_4406 p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (matrix_linear_eq_lem_166 (zmodDef_96 s p))) (R i) = 0) →
      ConvexMeasureNs1540 (𝔥 p') (zmodDef_96 s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', polynomial_rings_le_lem_1128 p' hp']; exact (hR' p' hp' _).1.1 h)
  choose q dq hq using fun x => show ∃ q : MvPolynomial (derivCoeffNatDegDef (g₁ + g + (r₁ + r)) ⊕ EuclideanPlaneR2 (g + r)) ℂ, q.totalDegree ≤ 1 ∧
      ∀ d T, eval (Sum.elim d (matrix_linear_eq_lem_166 T)) q = Sum.elim d (matrix_linear_eq_lem_166 (zmodDef_96 s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), (totalDegree_X _).le, fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (convex_measure_eq_lem_4402 g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [zmodDef_96, matrix_linear_eq_lem_166]⟩, ⟨0, by simp [zmodDef_96, matrix_linear_eq_lem_166]⟩, ⟨0, by simp [zmodDef_96, matrix_linear_eq_lem_166]⟩,
      ⟨X (.inr (i, j)), by simp [zmodDef_96, matrix_linear_eq_lem_166]⟩]
  have ev : ∀ d T i, eval (Sum.elim d (matrix_linear_eq_lem_166 T)) (bind₁ q (R i)) = eval (Sum.elim d (matrix_linear_eq_lem_166 (zmodDef_96 s T))) (R i) := fun d T i => by
    simp only [matrix_linear_eq_lem_13820, hq]
  obtain ⟨_, hp, p', hp', U, d, c1, c2, rfl, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1058⟩ := mvpoly_poly_prop_lem_134 cn core_arithmetic_le_lem_4034 scheme_eq_lem_284 δ e (derivCoeffNatDegDef (g₁ + g + (r₁ + r))) L β Y S
    (fun p x => H p x.1 x.2.1 x.2.2) f (fun i => bind₁ q (R i)) e0
    (le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (Nat.succ_pos _))) core_arithmetic_le_lem_1694) (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun i => (mvpoly_poly_tot_deg_le_lem_230 (derivDef_48 i) dq).trans ((mul_one _).trans_le hδ))
    (fun p hp => ⟨⟨(hS p hp).1.1.1, p, (hS p hp).1.1, fun i j => by simp⟩, (f2 p (hS p hp).1.1.1).2 (hS p hp).2.1,
      fun i => (ev _ _ i).trans ((hR' p hp _).1.2 ⟨(a3 p hp).le, (polynomial_rings_le_lem_1128 p hp).le⟩ i),
      fun x => le_trans (by exact_mod_cast mvpoly_poly_eq_lem_1986 p hp x.1 x.2.1 x.2.2) core_arithmetic_le_lem_1694⟩) hC
  clear hC cn scheme_eq_lem_284 core_arithmetic_le_lem_4034 core_arithmetic_le_lem_1694 mvpoly_poly_eq_lem_1986 ms dq derivDef_48 hδ
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have matrix_linear_eq_lem_12148 := fun t ht i => (ev _ _ i).symm.trans ((matrix_linear_prop_lem_1058 t ht).2 i)
  refine ⟨U, hp, c1, fun t ht => (f2 _ (c1.2 t ht)).1 (matrix_linear_prop_lem_1058 t ht).1, polynomial_rings_prop_lem_1164, fun 𝔩 e1 e2 =>
    finrank_prop_of_submodule_lem_4 G c2 c1.1 combinatoricsGraphDef_290 (U := submodule_abs_mem_lem_20 (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 (U 0)) (U 0)) fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← combinatoricsGraphDef_634]; exact matrix_linear_eq_lem_12148 0 z0 i
  obtain ⟨𝔨, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := (l.val_fld_366 g₁ r₁ g r).2.2.1 _ _ _ g1
  have artin_galois_eq_lem_1364 := TensorLiouvilleNs16.finrank_eq_lem_24 l ha (hS _ hp).1.1.1
  have artin_galois_eq_lem_4184 := TensorLiouvilleNs16.finrank_eq_lem_24 l ha (hS _ hp').1.1.1
  rw [(hS _ hp).2.2.1] at artin_galois_eq_lem_1364
  rw [(hS _ hp').2.2.1] at artin_galois_eq_lem_4184
  rw [((l.val_fld_546 g r _ _ e1).2.2.2.1 _ ((((l.val_fld_3830 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.matrix_linear_prop_lem_2132 l)).2.2.1]
  refine ⟨artin_galois_mem_lem_614 l h e1 e2, matrix_linear_le_lem_1776 G l D g2 (hS _ hp').1.1.1 (fun T hT => polynomial_rings_le_lem_1056 p' hp' T hT.1 (coreArithmeticDef_2204.le hT)) (artin_galois_eq_lem_4184.symm.trans artin_galois_eq_lem_1364)
    ((artin_galois_eq_lem_10278 Δ).2 (submodule_le_lem_62 _ _ ?_))⟩
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((linear_recurrence_eq_lem_486 _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (zmodDef_96 0 Δ) (fun i => by
      rw [← combinatoricsGraphDef_634]
      exact matrix_linear_eq_lem_12812 h s (R i) fun t ht => matrix_linear_eq_lem_12148 t ht i) _ g1.2.2 linear_recurrence_eq_lem_500
  rwa [linear_recurrence_eq_lem_320, Submodule.smul_mem_iff _ (by simp)] at this

end OptimalSubvarieties.MatrixLinearNs1036
