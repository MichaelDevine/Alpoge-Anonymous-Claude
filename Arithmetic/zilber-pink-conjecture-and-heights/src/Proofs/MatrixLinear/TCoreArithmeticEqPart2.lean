import Proofs.MatrixLinear.TMatrixLinearEqPart5
import Proofs.CoreArithmetic.MixedShimuraSchemesCurvesNs872
import Proofs.ArtinGalois.MixedShimuraArtinGaloisEqPart2
import Proofs.MatrixLinear.CWittSubspace50

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix Complex PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 OptimalSubvarieties.LT.CoreArithmeticNs2556 CoreArithmeticNs3622
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088)
open OptimalSubvarieties (zmodDef_96 absDef_574 subsetEqualIndicator submoduleMatrixSubmoduleDef IsMatrixCoeffMatrixEqZeroPred)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r}

def core_arithmetic_eq_lem_20322 (𝔲 : OptimalSubvarieties.Sub r) : OptimalSubvarieties.Sub (r + r) := (𝔲.prod 𝔲).map (matrixLinearDef_962 ℚ finSumFinEquiv).toLinearMap
theorem matrix_linear_iff_lem_210 (IsMatrixSumEqPred2 : ∀ S ∈ 𝔲, S.IsSymm) : ∀ S ∈ core_arithmetic_eq_lem_20322 𝔲, S.IsSymm := by
  rintro _ ⟨S, ⟨u, v⟩, rfl⟩
  exact (IsSymm.fromBlocks (IsMatrixSumEqPred2 _ u) transpose_zero (IsMatrixSumEqPred2 _ v)).submatrix _
theorem matrix_linear_iff_lem_1082 {S : ArtinGaloisNs1088 (r + r)} : S ∈ submoduleMatrixSubmoduleDef ℂ (core_arithmetic_eq_lem_20322 𝔲) ↔ ∃ P ∈ submoduleMatrixSubmoduleDef ℂ 𝔲, ∃ Q ∈ submoduleMatrixSubmoduleDef ℂ 𝔲, S = matrixLinearDef_962 ℂ finSumFinEquiv (P, Q) := ⟨fun h => by
  obtain ⟨P, u, rfl⟩ := (Submodule.span_le (p := ((submoduleMatrixSubmoduleDef ℂ 𝔲).prod (submoduleMatrixSubmoduleDef ℂ 𝔲)).map (matrixLinearDef_962 ℂ finSumFinEquiv).toLinearMap)).2 (by
    rintro _ ⟨_, ⟨S, ⟨u, v⟩, rfl⟩, rfl⟩
    exact ⟨(_, _), ⟨Submodule.subset_span ⟨_, u, rfl⟩, Submodule.subset_span ⟨_, v, rfl⟩⟩, (matrix_linear_eq_lem_6560 S _ Rat.cast_zero).symm⟩) h
  exact ⟨_, u.1, _, u.2, rfl⟩, by
  rintro ⟨P, u, Q, v, rfl⟩
  exact OptimalSubvarieties.ConvexMeasureNs386.supp_iff_lem_4.2 fun f => ⟨(_, _), ⟨OptimalSubvarieties.ConvexMeasureNs386.supp_iff_lem_4.1 u f, OptimalSubvarieties.ConvexMeasureNs386.supp_iff_lem_4.1 v f⟩, (matrix_linear_eq_lem_6560 (P, Q) _ f.map_zero).symm⟩⟩
theorem matrix_linear_eq_lem_1208 (P Q : ArtinGaloisNs1088 r) : IsMatrixCoeffMatrixEqZeroPred (g + g) (matrixLinearDef_962 ℂ finSumFinEquiv (P, Q)) = zmodDef_96 (IsMatrixCoeffMatrixEqZeroPred g P) (IsMatrixCoeffMatrixEqZeroPred g Q) := by
  ext a b
  obtain ⟨a, rfl⟩ := (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r).surjective a
  obtain ⟨b, rfl⟩ := (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r).surjective b
  rw [zmodDef_96, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, core_arithmetic_eq_lem_9416, core_arithmetic_eq_lem_18648, core_arithmetic_eq_lem_25412, core_arithmetic_eq_lem_12984, IsMatrixCoeffMatrixEqZeroPred, core_arithmetic_eq_lem_25068, reindex_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply]
section
variable (l : OptimalSubvarieties.coreArithmeticDef_1042) (IsMatrixSumEqPred2 : ∀ S ∈ 𝔲, S.IsSymm) {T T' : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r)
include l IsMatrixSumEqPred2 h
theorem matrix_linear_iff_lem_798 (h' : T' ∈ absDef_574 g r) {Y} : Y ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator (g + g) (core_arithmetic_eq_lem_20322 𝔲)) (zmodDef_96 T T') ↔
    ∃ Z ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T, ∃ Z' ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T', Y = zmodDef_96 Z Z' := by
  rw [OptimalSubvarieties.C.abs_exists_lem_138 l (matrix_linear_iff_lem_210 IsMatrixSumEqPred2) ((matrix_linear_iff_lem_672 _ _).2 ⟨h, h'⟩), OptimalSubvarieties.C.abs_exists_lem_138 l IsMatrixSumEqPred2 h, OptimalSubvarieties.C.abs_exists_lem_138 l IsMatrixSumEqPred2 h']
  constructor
  · rintro ⟨S, s, rfl⟩
    obtain ⟨P, u, Q, v, rfl⟩ := matrix_linear_iff_lem_1082.1 s
    exact ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, by rw [matrix_linear_eq_lem_1208, core_arithmetic_eq_lem_14372]⟩
  · rintro ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, rfl⟩
    exact ⟨_, matrix_linear_iff_lem_1082.2 ⟨P, u, Q, v, rfl⟩, by rw [matrix_linear_eq_lem_1208, core_arithmetic_eq_lem_14372]⟩
theorem matrix_linear_eq_lem_468 {𝔨 : MatrixLinearNs2372.Lie (g + r)} (s : OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T ⊆ OptimalSubvarieties.submoduleAbsDef 𝔨 T) : subsetEqualIndicator g 𝔲 ≤ 𝔨 := fun A a => by
  obtain ⟨S, u, rfl⟩ := ((l.val_fld_388 g r).2.2.1 𝔲 A).1 a
  obtain ⟨m, w⟩ := s ((OptimalSubvarieties.C.abs_exists_lem_138 l IsMatrixSumEqPred2 h).ge ⟨_, Submodule.subset_span ⟨S, u, rfl⟩, rfl⟩)
  obtain ⟨-, b, -, c⟩ := (l.val_fld_1226 g r).1 T h
  obtain ⟨-, c1, c2, matrix_linear_eq_lem_12938, -⟩ := (l.val_fld_1226 g r).2.1 (OptimalSubvarieties.tau_2 T) h.2 (OptimalSubvarieties.polynomial_rings_eq_lem_2610 T) _ (b.add ((IsMatrixSumEqPred2 S u).map (Rat.cast : ℚ → ℂ)))
  rw [← c] at c1 c2 matrix_linear_eq_lem_12938
  have e : OptimalSubvarieties.matrixLinearDef_1292 (T + IsMatrixCoeffMatrixEqZeroPred g (S.map Rat.cast)) = OptimalSubvarieties.matrixLinearDef_1292 T + (2 * I) • OptimalSubvarieties.toC (OptimalSubvarieties.linearRecurrenceDef 0 0 0 S) := by
    rw [(l.val_fld_5166 g r _ m).2.2.1, (l.val_fld_5166 g r _ h).2.2.1, c1, c2, matrix_linear_eq_lem_12938, show OptimalSubvarieties.toC _ = _ from OptimalSubvarieties.MatrixLinearNs826.matrix_linear_eq_lem_10452 (Rat.castHom ℂ) _ _ _ _,
      ((l.val_fld_388 g r).1 ℂ _ _ _ _ _ _ _ _ _).1, map_zero, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), mul_zero, smul_zero,
      smul_zero, add_zero, add_zero, add_zero, smul_add, add_sub_right_comm]
    rfl
  rw [e, add_sub_cancel_left, Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)] at w
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  convert OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.1 w f using 1
  exact Matrix.ext fun i j => (LinearMap.congr_fun hf _).symm
end

variable {B : CoreArithmeticNs3622 g} {B₂ : CoreArithmeticNs3622 (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
abbrev combinatoricsGraphDef_306 (p z : B.P r) : B₂.P (r + r) := (zmodDef_96 p.1 z.1, card_abs_prod_le_lem e p.2 z.2)
variable {e} (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct132) (combinatorics_graph_eq_lem_5482 : MatrixLinearStruct24 e) {p z : B.P r} {l : B₂.L (r + r)}
include combinatorics_graph_eq_lem_5482
theorem combinatorics_graph_mem_lem_270 : combinatoricsGraphDef_306 e p z ∈ B₂.X (r + r) ↔ p ∈ B.X r ∧ z ∈ B.X r := (and_congr (matrix_linear_iff_lem_672 _ _) (combinatorics_graph_eq_lem_5482.2.1 _ _)).trans and_and_and_comm
theorem matrix_linear_mem_lem_1238 (h : ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e p z)) : p ∈ B.X r ∧ z ∈ B.X r := (combinatorics_graph_mem_lem_270 combinatorics_graph_eq_lem_5482).1 ⟨h.1.1, (matrix_linear_mem_lem_328 B₂ h.1.1).1 h.2.1⟩
include a
theorem core_arithmetic_eq_lem_9458 {E₂ : PolynomialRingsNs280} {e₂} (p₂ : MatrixLinearStruct24 (E := E₂) e₂) (s : B₂.E.Sub l.2) : ∃ G, ∀ p z, ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e p z) ↔ CoreArithmeticNs6 B B e₂ l.1 G p z := by
  obtain ⟨b, -, m⟩ := MatrixLinearNs812.matrix_linear_exists_lem_520 B.sum_prod_eq_lem_184
  obtain ⟨b₂, -, m₂⟩ := MatrixLinearNs812.matrix_linear_exists_lem_520 B₂.sum_prod_eq_lem_184
  obtain ⟨Λ, h⟩ := matrix_linear_exists_lem_1076 combinatorics_graph_eq_lem_5482 p₂ m m m₂
  refine ⟨l.2.comap (Λ.map Int.cast).mulVecLin, fun p z => and_congr_right fun u => ?_⟩
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (matrix_linear_iff_lem_672 _ _).1 u.1
  refine and_congr ((matrix_linear_mem_lem_328 B₂ u.1).trans ((combinatorics_graph_eq_lem_5482.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (matrix_linear_mem_lem_328 B m1) (matrix_linear_mem_lem_328 B log_sum_prod_exists_lem))).symm))
    (and_congr (iff_of_true s fun v c w d => Submodule.mem_comap.2 (by rw [mulVecLin_apply, h.matrix_linear_le_of_matrix_lem_2]; exact s _ c _ d)) ?_)
  rw [h.IsMatrixLinearLePred a.l m1 log_sum_prod_exists_lem, ← matrix_iff_lem_74]
  exact submodule_matrix_iff_lem_6.symm
theorem matrix_linear_exists_lem_746 (lv : F.CanonicalHeights) (m : p ∈ B.X r) {γ} (u : OptimalSubvarieties.MatrixLinearNs1276 γ) {δ} (v : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3) :
    ∃ γ', OptimalSubvarieties.MatrixLinearNs1276 γ' ∧ ∃ δ' ∈ B₂.D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ w ∈ B.X r, combinatoricsGraphDef_306 e p (matrix_linear_eq_lem_120 γ δ w) = matrix_linear_eq_lem_120 γ' δ' (combinatoricsGraphDef_306 e p w) := by
  obtain ⟨γ', i, -, j⟩ := (a.l.val_fld_366 g r g r).2.1 1 γ (fun _ => one_mulVec _) u
  refine ⟨γ', i, _, (core_arithmetic_iff_lem_34 combinatorics_graph_eq_lem_5482 lv dvd_rfl _).2 ⟨1, one_mem _, δ, v, rfl⟩, fun w k => Prod.ext ?_ ?_⟩
  · exact ((j _ m.1 _ k.1).trans (congrArg (zmodDef_96 · _) (OptimalSubvarieties.core_arithmetic_eq_lem_248 _))).symm
  · exact ((core_arithmetic_iff_lem_100 1 δ p.2 w.2).trans (congrArg (tendstoDef_18 e · (arithmeticAction δ w.2)) (WittSubspaceNs26.core_arithmetic_eq_lem_248 p.2))).symm
variable (IsMatrixSumEqPred2 : ∀ S ∈ 𝔲, S.IsSymm)
include y IsMatrixSumEqPred2
omit combinatorics_graph_eq_lem_5482 y in
theorem matrix_linear_mem_lem_1134 {𝔥} (u : subsetEqualIndicator (g + g) (core_arithmetic_eq_lem_20322 𝔲) ≤ 𝔥) (T T' : ArtinGaloisNs1088 (g + r)) (h : OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 T T')) :
    ∀ Z ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T, ∀ Z' ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T', OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 Z Z') := fun Z c Z' d => h.artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 u _
  ((matrix_linear_iff_lem_798 a.l IsMatrixSumEqPred2 ((matrix_linear_iff_lem_672 _ _).1 h.1).1 ((matrix_linear_iff_lem_672 _ _).1 h.1).2).2 ⟨Z, c, Z', d, rfl⟩))
theorem convex_measure_eq_lem_120 (h : ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e p z)) (u : subsetEqualIndicator (g + g) (core_arithmetic_eq_lem_20322 𝔲) ≤ l.1) : ∃ k, ArtinGaloisNs1668 k z ∧ subsetEqualIndicator g 𝔲 ≤ k.1 ∧ submoduleAbsDef k z = {w | ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e p w)} := by
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  obtain ⟨G, q⟩ := core_arithmetic_eq_lem_9458 a combinatorics_graph_eq_lem_5482 p₂ h.2.2.1
  obtain ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := (a.l.val_fld_366 g r g r).2.2.1 _ _ _ h.1
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := ((q p z).1 h).2
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (p₂.2.1 _ _).1 t1
  have c : ∀ w, w ∈ matrixLinearDef_666 (G.comap (coreArithmeticDef_2656 ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)) ↔ tendstoDef_18 e₂ 0 w ∈ matrixLinearDef_666 G := fun w =>
    matrix_linear_iff_lem_1258.trans (Iff.trans (forall_congr' fun φ => by
      rw [show φ ∘ tendstoDef_18 e₂ 0 w = tendstoDef_18 e₂ 0 (φ ∘ w) from (core_arithmetic_eq_lem_16482 0 w φ).trans (congrArg (tendstoDef_18 e₂ · _) (funext fun _ => φ.map_zero))]; rfl) matrix_linear_iff_lem_1258.symm)
  refine ⟨(𝔨, G.comap (coreArithmeticDef_2656 ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)), ⟨linear_recurrence_eq_lem_486, log_sum_prod_exists_lem, fun v i w j => ?_, fun w j => (c _).2 ?_⟩,
    matrix_linear_eq_lem_468 a.l IsMatrixSumEqPred2 linear_recurrence_eq_lem_486.1 fun T t => linear_recurrence_eq_lem_500.ge (matrix_linear_mem_lem_1134 a IsMatrixSumEqPred2 u _ _ h.1 _ (OptimalSubvarieties.matrix_linear_mem_lem_1500 _ (matrix_linear_mem_lem_1238 combinatorics_graph_eq_lem_5482 h).1.1) T t), Set.ext fun w => Iff.trans
      (and_congr (linear_recurrence_eq_lem_500 ▸ Iff.rfl) (and_congr ((p₂.2.1 _ _).trans (and_iff_right m1)).symm (((c _).trans ?_).trans (and_iff_right t2).symm)))
      (q p w).symm⟩
  · have := t2 (tendstoDef_18 e₂ 0 v) i (tendstoDef_18 e₂ 0 w) j
    rwa [core_arithmetic_eq_lem_24304 p₂, mulVec_zero] at this
  · have : ad E₂.L ℝ (tendstoDef_18 e₂ _ _) *ᵥ tendstoDef_18 e₂ 0 _ ∈ matrixLinearDef_666 G := matrix_linear_iff_lem_510 t2 (tendstoDef_18 e₂ _ _) matrix_linear_le_lem_2088 _ ((c _).1 (submodule_iff_lem_144 j))
    rwa [core_arithmetic_eq_lem_24304 p₂, mulVec_zero] at this
  · rw [show tendstoDef_18 e₂ 0 (B.IsMatrixLinearLePred w - B.IsMatrixLinearLePred z) = tendstoDef_18 e₂ (B.IsMatrixLinearLePred p) (B.IsMatrixLinearLePred w) - tendstoDef_18 e₂ (B.IsMatrixLinearLePred p) (B.IsMatrixLinearLePred z) by rw [core_arithmetic_eq_lem_4378, sub_self]]
    exact (matrixLinearDef_666 G).sub_mem_iff_left matrix_linear_le_lem_2088
theorem abs_iff_lem_194 (absDef_436 : MeasurableExpNormStruct) {S} : SchemesCurvesNs872 M 𝔲 p S ↔ ∃ l z, ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e p z) ∧ subsetEqualIndicator (g + g) (core_arithmetic_eq_lem_20322 𝔲) ≤ l.1 ∧ S = abelian_heights_le_lem_94 M {w | ConvexMeasureNs1540 l (combinatoricsGraphDef_306 e p w)} := by
  constructor
  · rintro ⟨E₂, e₂, 𝔥, G, p₂, n, s, rfl⟩
    obtain ⟨_, _, -, _, -, z, t, -⟩ := n
    obtain ⟨-, _, absDef_436⟩ := absDef_436 g r B B B₂ e E₂ e₂ combinatorics_graph_eq_lem_5482 p₂
    obtain ⟨U, -, absDef_436⟩ := absDef_436 G
    refine ⟨(𝔥, U), z, (absDef_436 _ _ _).2 t, matrix_linear_eq_lem_468 a.l (matrix_linear_iff_lem_210 IsMatrixSumEqPred2) t.1.1 fun Y c => ?_, congrArg _ (Set.ext fun w => (absDef_436 _ _ _).symm)⟩
    obtain ⟨Z, b, Z', d, rfl⟩ := (matrix_linear_iff_lem_798 a.l IsMatrixSumEqPred2 ((matrix_linear_iff_lem_672 _ _).1 t.1.1).1 ((matrix_linear_iff_lem_672 _ _).1 t.1.1).2).1 c
    exact t.1.artin_galois_iff_lem_678.2 (s _ _ t.1 Z b Z' d)
  · rintro ⟨l, z, h, u, rfl⟩
    obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
    obtain ⟨G, q⟩ := core_arithmetic_eq_lem_9458 a combinatorics_graph_eq_lem_5482 p₂ h.2.2.1
    exact ⟨E₂, e₂, l.1, G, p₂, ⟨z, artin_galois_mem_lem_1248 h⟩, matrix_linear_mem_lem_1134 a IsMatrixSumEqPred2 u, congrArg _ (Set.ext (q p))⟩
end MixedShimura.T
