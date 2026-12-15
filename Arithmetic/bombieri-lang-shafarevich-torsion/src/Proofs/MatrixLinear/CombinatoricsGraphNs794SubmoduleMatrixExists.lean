module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIndep
public import Proofs.MatrixLinear.PlacedTensorLiouvilleModuleSubmoduleMatrixMatrix
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLe
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
open ConvexMeasureNs2026 CoreArithmeticNs170 ConvexMeasureNs826
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem submodule_matrix_exists_lem_6 {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (arithmeticAction W t) ⊤ := by
  classical
  let B : Submodule K (μ → K) :=
    { carrier := {b | ∀ w : W, (fun i => b i • w) ∈ T}
      add_mem' := fun ha hb w => by simp only [Pi.add_apply, add_smul]; exact T.add_mem (ha w) (hb w)
      zero_mem' := fun w => by simp only [Pi.zero_apply, zero_smul]; exact T.zero_mem
      smul_mem' := fun c _ hb w => by simp only [Pi.smul_apply, smul_assoc]; exact T.smul_mem c (hb w) }
  obtain ⟨g, hg⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let e := (Module.finBasis K B).equivFun
  let t := LinearMap.toMatrix' (B.subtype ∘ₗ e.symm.toLinearMap)
  let s := LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have left : ∀ b : B, g b = b := fun b => LinearMap.congr_fun hg b
  have fix : ∀ b ∈ B, (t * s).mulVec b = b := fun b hb => by
    simp [t, s, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, left ⟨b, hb⟩]
  refine ⟨_, t, s, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun c => by simp [left])
  · refine ⟨arithmeticAction W s x, trivial, funext fun i => ?_⟩
    rw [core_arithmetic_eq_lem_6568, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have := congrFun (fix (fun i => φ (x i)) fun w => hT (φ.smulRight w) x hx) i
    simpa [matrix_sum_iff_lem_12, sub_eq_zero, Matrix.mulVec, dotProduct] using this
  · rintro _ ⟨y, -, rfl⟩
    rw [show arithmeticAction W t y = ∑ ρ, fun i => t i ρ • y ρ from funext fun i => by simp [matrix_sum_iff_lem_12, Finset.sum_apply]]
    exact T.sum_mem fun ρ _ => (e.symm (Pi.single ρ 1)).2 (y ρ)

theorem matrix_linear_iff_lem_1110 {M : CoreArithmeticNs170.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.convexMeasureDef_624 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr Sub.matrix_linear_iff_lem_6 (Sub.matrix_linear_iff_of_matrix_lem.trans ?_)
  rw [matrix_linear_eq_of_matrix_lem_370 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact Sub.matrix_linear_iff_lem_6

variable {M : ConvexMeasureNs826.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def matrixMatrixDef_290 (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem matrix_linear_eq_of_matrix_lem_1374 (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => arithmeticAction M.W (matrixMatrixDef_290 ι t) z ((i, q.1), q.2)) = arithmeticAction M.W t fun j => z (i, j) := by
  classical
  funext q
  simp [matrix_sum_iff_lem_12, matrixMatrixDef_290, Fintype.sum_prod_type, Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem polynomial_rings_mem_lem_578 {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  rw [show (fun i => ∑ j, c j • z i j) = ∑ j, c j • fun i => z i j from funext fun i => by simp [Finset.sum_apply]]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (hz j)

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

theorem matrix_linear_eq_lem_5716 (h : s * t = 1) (A : M.Sub ι) {T : (M.toCoreArithmeticNs170.power_2 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((matrixLinearDef_772 κ A).convexMeasureDef_624 T) = (Sub.coreArithmeticDef_34 fun _ : ρ => A).map (matrixMatrixDef_290 ι t) := by
  have row : ∀ y : μ → κ → M.W, y ∈ T.1 ↔ ∃ z, arithmeticAction M.W t z = fun q => y q.1 q.2 := fun y => by
    rw [← flat.symm_apply_apply T, matrix_linear_iff_lem_734, hT]
    exact ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, trivial, e⟩⟩
  refine Sub.ext fun x => matrix_linear_iff_lem_1040.trans (matrix_linear_iff_lem_1110.trans ⟨fun ⟨col, polynomial_rings_eq_lem_4394⟩ => ?_, ?_⟩)
  · refine ⟨fun q => arithmeticAction M.W s (fun m => x ((q.1, m.1), m.2)) q.2, Sub.matrix_linear_iff_lem_6.2 fun j => ?_, funext fun q => ?_⟩
    · exact polynomial_rings_mem_lem_578 (s j) fun m => matrix_iff_lem_38.1 (col m.1) m.2
    · obtain ⟨z, hz⟩ := (row _).1 (polynomial_rings_eq_lem_4394 q.1.1)
      refine (congrFun (matrix_linear_eq_of_matrix_lem_1374 t _ q.1.1) (q.1.2, q.2)).trans ?_
      change arithmeticAction M.W t (arithmeticAction M.W s fun m => x ((q.1.1, m.1), m.2)) _ = _
      rw [← hz, core_arithmetic_eq_lem_6568 s, h, core_arithmetic_eq_lem_248, hz]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun m => matrix_iff_lem_38.2 fun k => ?_, fun i => (row _).2 ⟨_, (matrix_linear_eq_of_matrix_lem_1374 t z i).symm⟩⟩
    rw [show (fun i => arithmeticAction M.W (matrixMatrixDef_290 ι t) z ((i, m), k)) = fun i => ∑ j, t (m, k) j • z (i, j) from
      funext fun i => congrFun (matrix_linear_eq_of_matrix_lem_1374 t z i) (m, k)]
    exact polynomial_rings_mem_lem_578 _ (Sub.matrix_linear_iff_lem_6.1 hz)

theorem matrix_linear_prop_lem_1654 (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) (Sub.coreArithmeticDef_34 fun _ : ρ => A) = Fintype.card ρ * matrixLinearDef_900 A := by
  simp [card_sum_eq_lem_26]

theorem matrix_linear_eq_of_matrix_inj_lem_2 (t : Matrix μ ι K) (h : ∀ x, arithmeticAction M.W t x = 0 → x = 0) (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) (A.map t) = matrixLinearDef_900 A := by
  have ker : A ⊓ Sub.tensorLiouvilleDef_10 t ⊥ = ⊥ := bot_unique fun x hx => h x hx.2
  rw [convex_measure_eq_of_matrix_lem_64 t A, ker, convex_measure_eq_zero_lem_754, add_zero]

theorem matrix_linear_prop_lem_1390 (h : s * t = 1) (A : M.Sub ι) {T : (M.toCoreArithmeticNs170.power_2 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    matrixLinearDef_900 (M := M) (flat ((matrixLinearDef_772 κ A).convexMeasureDef_624 T)) = Fintype.card ρ * matrixLinearDef_900 A := by
  rw [matrix_linear_eq_lem_5716 h A hT, matrix_linear_eq_of_matrix_inj_lem_2, matrix_linear_prop_lem_1654]
  refine fun z hz => funext fun q => ?_
  have e : arithmeticAction M.W t (fun j => z (q.1, j)) = 0 := by rw [← matrix_linear_eq_of_matrix_lem_1374, hz]; rfl
  have := congrArg (arithmeticAction M.W s) e
  rw [core_arithmetic_eq_lem_6568, h, core_arithmetic_eq_lem_248, map_zero] at this
  exact congrFun this q.2

theorem card_eq_lem_568 (h : s * t = 1) : matrixLinearDef_900 (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.mass_2 := by
  rw [matrix_linear_eq_of_matrix_inj_lem_2, card_eq_lem_38]
  intro x hx
  rw [← core_arithmetic_eq_lem_248 (R := K) x, ← h, core_arithmetic_eq_lem_24950, hx, map_zero]

def CombinatoricsGraphNs350 (M : ConvexMeasureNs826.{0} K) : ConvexMeasureNs826.{0} K := (M.power_2 (Fin 2)).mvpolyPolyDegDef (1 / 2) (by norm_num)

theorem matrix_linear_eq_lem_12844 (A : (M.toCoreArithmeticNs170.power_2 (Fin 2)).Sub ι) : matrixLinearDef_900 (M := CombinatoricsGraphNs350 M) A = matrixLinearDef_900 (M := M) (flat A) / 2 := by
  refine (convex_measure_prop_lem_1324 (M.power_2 (Fin 2)) _ _ A).trans ?_
  rw [matrix_linear_eq_lem_1536]
  push_cast
  ring

def zmodDef_404 (M : ConvexMeasureNs826.{0} K) : M.toCoreArithmeticNs170.Hom (CombinatoricsGraphNs350 M).toCoreArithmeticNs170 := matrixLinearDef_104 M.toCoreArithmeticNs170 (Fin 2)

theorem matrix_linear_mem_lem_192 (A : M.Sub ι) : matrixLinearDef_900 (M := CombinatoricsGraphNs350 M) ((zmodDef_404 M).app ι A) = matrixLinearDef_900 A := by
  refine (matrix_linear_eq_lem_12844 (matrixLinearDef_772 (Fin 2) A)).trans ?_
  rw [matrix_linear_iff_lem_786, matrix_linear_prop_lem_1654]
  simp

theorem matrix_linear_prop_lem_1442 (hM : M.mass_2 = 1) {𝒰 : Set ((CombinatoricsGraphNs350 M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.CoreArithmeticNs50 (f.compLeft (Fin 2))) :
    Indep (Set.range ((zmodDef_404 M).app Unit)) 𝒰 := by
  intro ι μ _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := convex_measure_exists_lem_426 (𝒱 := Set.univ) (zmodDef_404 M) (fun U hU => hU.imp fun _ e => ⟨trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := submodule_matrix_exists_lem_6 (flat (M := M.toCoreArithmeticNs170) (κ := Fin 2) T).1
    fun f x hx => hT.schemes_curves_eq_lem_248 (h f) _ hx
  have e' : flat (M := M.toCoreArithmeticNs170) (κ := Fin 2) T = Sub.map t ⊤ := Subtype.ext e
  rw [matrix_linear_mem_lem_192, matrix_linear_eq_lem_12844 T, e', card_eq_lem_568 hst, hM]
  refine (matrix_linear_eq_lem_12844 ((matrixLinearDef_772 (Fin 2) A).convexMeasureDef_624 T)).trans ?_
  rw [matrix_linear_prop_lem_1390 hst A e']
  ring
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
