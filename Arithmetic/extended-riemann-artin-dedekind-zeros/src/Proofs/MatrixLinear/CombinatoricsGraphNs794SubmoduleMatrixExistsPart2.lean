module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIndepPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleModuleSubmoduleMatrixMatrixPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2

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
  let L : W → (μ → K) →ₗ[K] (μ → W) := fun w => LinearMap.pi fun i => (LinearMap.proj i).smulRight w
  let B := ⨅ w, T.comap (L w)
  let b := Module.finBasis K B
  let t : Matrix μ (Fin (Module.finrank K B)) K := Matrix.of fun i j => (b j : μ → K) i
  have inj : LinearMap.ker (Matrix.toLin' t) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun v v' e => b.equivFun.symm.injective (Subtype.ext (funext fun i => ?_))
    simpa [Matrix.mulVec, dotProduct, mul_comm, t] using congrFun e i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  refine ⟨_, t, LinearMap.toMatrix' g, by
    rw [← LinearMap.toMatrix'_toLin' t, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id], ?_⟩
  have hU : ∀ c ∈ B, ∀ w : W, (fun i => c i • w) ∈ Submodule.map (arithmeticAction W t) ⊤ := fun c hc w => by
    refine ⟨fun j => b.repr ⟨c, hc⟩ j • w, trivial, funext fun i => ?_⟩
    have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp [matrix_sum_iff_lem_12, ← h, Finset.sum_smul, smul_smul, t, mul_comm]
  refine le_antisymm (fun x hx => ?_) ?_
  · let E := Submodule.span K (Set.range x)
    have : Module.Finite K E := FiniteDimensional.span_of_finite K (Set.finite_range x)
    let e := Module.finBasis K E
    choose φ hφ using fun k => LinearMap.exists_extend (e.coord k)
    have hx' : x = ∑ k, fun i => φ k (x i) • (e k : W) := funext fun i => by
      have h := congrArg Subtype.val (e.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      conv_lhs => rw [← h]
      simp [Finset.sum_apply, ← e.coord_apply, ← LinearMap.congr_fun (hφ _)]
    exact hx' ▸ Submodule.sum_mem _ fun k _ => hU _ ((Submodule.mem_iInf _).2 fun w => hT ((φ k).smulRight w) x hx) _
  · rintro _ ⟨y, -, rfl⟩
    convert T.sum_mem (t := Finset.univ) fun j _ => (Submodule.mem_iInf _).1 (b j).2 (y j)
    funext i
    simp [matrix_sum_iff_lem_12, t, L, Finset.sum_apply]

theorem matrix_linear_iff_lem_1110 {M : CoreArithmeticNs170.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.convexMeasureDef_624 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  show x ∈ (Sub.coreArithmeticDef_34 fun _ => S).1 ∧ x ∈ (Sub.tensorLiouvilleDef_10 _ (Sub.coreArithmeticDef_34 fun _ => T)).1 ↔ _
  refine and_congr Sub.matrix_linear_iff_lem_6 (Sub.matrix_linear_iff_of_matrix_lem.trans (Sub.matrix_linear_iff_lem_6.trans (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_)))))
  change ∑ q : ι × μ, _ = _
  rw [Finset.sum_eq_single (i, k) (fun q _ h => by simp [Prod.ext_iff] at h ⊢; tauto) (by simp)]
  simp

variable {M : ConvexMeasureNs826.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def matrixMatrixDef_290 (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem matrix_linear_eq_of_matrix_lem_1374 (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => arithmeticAction M.W (matrixMatrixDef_290 ι t) z ((i, q.1), q.2)) = arithmeticAction M.W t fun j => z (i, j) := by
  funext q
  simp only [matrix_sum_iff_lem_12, matrixMatrixDef_290, Fintype.sum_prod_type, ite_smul, zero_smul]
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

omit [Fintype ι] in
theorem polynomial_rings_mem_lem_578 {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  convert A.1.sum_mem (t := Finset.univ) fun j _ => A.1.smul_mem (c j) (hz j)
  simp [Finset.sum_apply]

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

private theorem core_arithmetic_eq_lem_21100 {W : Type} [AddCommGroup W] [Module K W] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] {a : Matrix α β K} {c : Matrix β α K} (h : c * a = 1) (x : β → W) (hx : arithmeticAction W a x = 0) :
    x = 0 := by
  rw [← core_arithmetic_eq_lem_248 (R := K) x, ← h, ← core_arithmetic_eq_lem_6568, hx, map_zero]

theorem matrix_linear_eq_lem_5716 (h : s * t = 1) (A : M.Sub ι) {T : (M.toCoreArithmeticNs170.power_2 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((matrixLinearDef_772 κ A).convexMeasureDef_624 T) = (Sub.coreArithmeticDef_34 fun _ : ρ => A).map (matrixMatrixDef_290 ι t) := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨hc, hr⟩ := matrix_linear_iff_lem_1110.1 (matrix_linear_iff_lem_1040.1 hy)
    choose z _ hz using fun i =>
      Sub.polynomial_rings_iff_lem_6.1 (hT ▸ (matrix_linear_iff_lem_1040.2 (hr i) : (fun q : μ × κ => y ((i, q.1), q.2)) ∈ (flat T).1))
    refine ⟨fun p => z p.1 p.2, Sub.matrix_linear_iff_lem_6.2 fun j => ?_, funext fun p => ?_⟩
    · convert polynomial_rings_mem_lem_578 (A := A) (s j) (z := fun i q => y ((i, q.1), q.2)) fun q => matrix_iff_lem_38.1 (hc q.1) q.2
      rw [← core_arithmetic_eq_lem_248 (R := K) (z _), ← h, ← core_arithmetic_eq_lem_6568, hz]; rfl
    · exact congrFun ((matrix_linear_eq_of_matrix_lem_1374 t (fun p => z p.1 p.2) p.1.1).trans (hz p.1.1)) (p.1.2, p.2)
  · rintro ⟨z, hz, rfl⟩
    refine matrix_linear_iff_lem_1040.2 (matrix_linear_iff_lem_1110.2 ⟨fun m => matrix_iff_lem_38.2 fun k => ?_, fun i => ?_⟩)
    · convert polynomial_rings_mem_lem_578 (t (m, k)) fun j => Sub.matrix_linear_iff_lem_6.1 hz j using 1
      exact funext fun i => congrFun (matrix_linear_eq_of_matrix_lem_1374 t z i) (m, k)
    · have : (fun q : μ × κ => arithmeticAction M.W (matrixMatrixDef_290 ι t) z ((i, q.1), q.2)) ∈ (flat T).1 := by
        rw [hT]; exact ⟨_, trivial, (matrix_linear_eq_of_matrix_lem_1374 t z i).symm⟩
      exact matrix_linear_iff_lem_1040.1 this

theorem matrix_linear_prop_lem_1654 (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) (Sub.coreArithmeticDef_34 fun _ : ρ => A) = Fintype.card ρ * matrixLinearDef_900 A := by
  simp [card_sum_eq_lem_26]

theorem matrix_linear_eq_of_matrix_inj_lem_2 (t : Matrix μ ι K) (h : ∀ x, arithmeticAction M.W t x = 0 → x = 0) (A : M.Sub ι) :
    matrixLinearDef_900 (M := M) (A.map t) = matrixLinearDef_900 A := by
  have e : Sub.tensorLiouvilleDef_10 t (⊥ : M.Sub μ) = ⊥ := Sub.ext fun x => by
    simpa [Sub.submodule_iff_lem_2, Sub.matrix_linear_iff_of_matrix_lem] using ⟨h x, fun hx => hx ▸ map_zero _⟩
  rw [convex_measure_eq_of_matrix_lem_64 t A, e, inf_bot_eq, convex_measure_eq_zero_lem_754, add_zero]

theorem matrix_linear_prop_lem_1390 (h : s * t = 1) (A : M.Sub ι) {T : (M.toCoreArithmeticNs170.power_2 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    matrixLinearDef_900 (M := M) (flat ((matrixLinearDef_772 κ A).convexMeasureDef_624 T)) = Fintype.card ρ * matrixLinearDef_900 A := by
  rw [matrix_linear_eq_lem_5716 h A hT, matrix_linear_eq_of_matrix_inj_lem_2 _ (fun z hz => funext fun p => congrFun (core_arithmetic_eq_lem_21100 h _
    ((matrix_linear_eq_of_matrix_lem_1374 t z p.1).symm.trans (funext fun q => congrFun hz _))) p.2), matrix_linear_prop_lem_1654]

theorem card_eq_lem_568 (h : s * t = 1) : matrixLinearDef_900 (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.mass_2 := by
  rw [matrix_linear_eq_of_matrix_inj_lem_2 t (core_arithmetic_eq_lem_21100 h) ⊤, card_eq_lem_38]

def CombinatoricsGraphNs350 (M : ConvexMeasureNs826.{0} K) : ConvexMeasureNs826.{0} K := (M.power_2 (Fin 2)).mvpolyPolyDegDef (1 / 2) (by norm_num)

theorem matrix_linear_eq_lem_12844 (A : (M.toCoreArithmeticNs170.power_2 (Fin 2)).Sub ι) : matrixLinearDef_900 (M := CombinatoricsGraphNs350 M) A = matrixLinearDef_900 (M := M) (flat A) / 2 :=
  (convex_measure_prop_lem_1324 (M.power_2 (Fin 2)) (1 / 2) _ A).trans (by rw [matrix_linear_eq_lem_1536]; push_cast; ring)

def zmodDef_404 (M : ConvexMeasureNs826.{0} K) : M.toCoreArithmeticNs170.Hom (CombinatoricsGraphNs350 M).toCoreArithmeticNs170 := matrixLinearDef_104 M.toCoreArithmeticNs170 (Fin 2)

theorem matrix_linear_mem_lem_192 (A : M.Sub ι) : matrixLinearDef_900 (M := CombinatoricsGraphNs350 M) ((zmodDef_404 M).app ι A) = matrixLinearDef_900 A := by
  refine (matrix_linear_eq_lem_12844 (M := M) ((zmodDef_404 M).app ι A)).trans ?_
  show matrixLinearDef_900 (flat (matrixLinearDef_772 (Fin 2) A)) / 2 = _
  simp [matrix_linear_iff_lem_786, matrix_linear_prop_lem_1654]

theorem matrix_linear_prop_lem_1442 (hM : M.mass_2 = 1) {𝒰 : Set ((CombinatoricsGraphNs350 M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.CoreArithmeticNs50 (f.compLeft (Fin 2))) :
    Indep (Set.range ((zmodDef_404 M).app Unit)) 𝒰 := by
  intro ι' μ' _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := convex_measure_exists_lem_426 (zmodDef_404 M) (𝒱 := Set.univ) (𝒰 := Set.range ((zmodDef_404 M).app Unit))
    (fun U hU => let ⟨V, e⟩ := hU; ⟨V, trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := submodule_matrix_exists_lem_6 (flat T).1 fun f x hx =>
    ConvexMeasureNs104.schemes_curves_eq_lem_248 (h f) hT (fun m k => x (m, k)) hx
  have hT' : flat T = Sub.map t ⊤ := Subtype.ext e
  rw [matrix_linear_mem_lem_192, matrix_linear_eq_lem_12844 (M := M) T, matrix_linear_eq_lem_12844 (M := M) (((zmodDef_404 M).app ι' A).convexMeasureDef_624 T)]
  change matrixLinearDef_900 (flat ((matrixLinearDef_772 (Fin 2) A).convexMeasureDef_624 T)) / 2 = _
  rw [matrix_linear_prop_lem_1390 hst A hT', hT', card_eq_lem_568 hst, hM]; ring
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
