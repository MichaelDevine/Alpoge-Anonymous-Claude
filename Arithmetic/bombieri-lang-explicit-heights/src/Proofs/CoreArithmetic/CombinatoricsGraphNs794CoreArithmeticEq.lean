module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512
public import Proofs.MatrixLinear.CombinatoricsGraphNs794SubmoduleMatrixExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs794SumExistsPred70

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
open CoreArithmeticNs3666 ConvexMeasureNs2026 CoreArithmeticNs170 ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_eq_lem_15414 {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    matrixLinearDef_900 (S ⊓ T) = matrixLinearDef_900 S * matrixLinearDef_900 T := by
  have inj : ∀ x, arithmeticAction M.W (IsCoreArithmeticExistsPred526 K fun _ : Unit × Unit => ()) x = 0 → x = 0 := fun x hx =>
    funext fun _ => congrFun ((matrix_linear_eq_lem_7196 _ x).symm.trans hx) ((), ())
  rw [← h S T (.gen hS) (.gen hT), ← matrix_linear_eq_of_matrix_inj_lem_2 _ inj]
  refine congrArg _ (Sub.ext fun x => Sub.matrix_linear_iff_lem_948.trans (Iff.trans ⟨?_, fun hx => ?_⟩ matrix_linear_iff_lem_1110.symm))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ => hy.1, fun _ => hy.2⟩
  · exact ⟨fun _ => x ((), ()), ⟨hx.1 (), hx.2 ()⟩, rfl⟩

theorem convex_measure_iff_lem_88 (U : M.Sub Unit) : ConvexMeasureNs836 (FilteredRingGrading.propIndicator U : M.F) 1 := by
  refine ⟨fun a => ?_, FilteredRingGrading.convex_measure_le_lem_3596 U (by norm_num), FilteredRingGrading.convex_measure_eq_lem_5914 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, h₀, h₁]

theorem core_arithmetic_eq_lem_13192 (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    arithmeticAction M.W (matrixDef_770 (IsConvexMeasureExistsPred2 v) 2) (arithmeticAction M.W (matrixDef_736 (matrixDef_26 v) 2) y) = fun _ => c • y 0 := by
  refine ⟨v.elim (-1) fun _ => 1, by cases v <;> simp, fun y => funext fun _ => ?_⟩
  rw [core_arithmetic_eq_lem_6568, polynomial_rings_eq_of_matrix_lem_176]
  cases v <;> simp [matrix_sum_iff_lem_12, matrixDef_770, matrixDef_26, IsConvexMeasureExistsPred2]

theorem core_arithmetic_le_lem_4848 {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (matrixDef_770 (IsConvexMeasureExistsPred2 v) 2) ≤ U) :
    X ≤ (sum_eq_of_has_deriv_lem fun j : Fin 2 => (FilteredRingGrading.propIndicator U).step ((1 : ℕ) - j)).map (matrixDef_736 (matrixDef_26 v) 2) := by
  intro x hx
  obtain ⟨c, hc, ev⟩ := core_arithmetic_eq_lem_13192 (M := M) v
  have unit := (det_ne_zero_of_matrix_lem_50 (g := matrixDef_26 v) (by simp [det_ne_zero_lem_108]) 2).isUnit
  have e : arithmeticAction M.W (matrixDef_736 (matrixDef_26 v) 2) (arithmeticAction M.W (matrixDef_736 (matrixDef_26 v) 2)⁻¹ x) = x := by
    rw [core_arithmetic_eq_lem_6568, Matrix.mul_nonsing_inv _ unit, core_arithmetic_eq_lem_248]
  refine ⟨_, (matrix_linear_iff_lem_502 _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), e⟩
  · have := U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩)
    rw [← e, ev] at this
    simpa [FilteredRingGrading.convex_measure_eq_lem_3612, Pi.smul_def, hc] using this
  · simp [FilteredRingGrading.convex_measure_le_lem_3596]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem card_le_lem_634 (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (matrixDef_770 (IsConvexMeasureExistsPred2 v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (matrixDef_770 (IsConvexMeasureExistsPred2 s) 2) ≤ (convexMeasureDef_844 p N (fun v => FilteredRingGrading.propIndicator (Λ v)) s).step (N.card - 1) := by
  set D := cardDef_34 N (fun v => FilteredRingGrading.propIndicator (Λ v)) 1
  have idx : D.IsArtinGaloisLtPred2 (N.card - 1) = 2 := by
    have : D.PolynomialRingsNs1248 = N.card := by simp [D, Data2.PolynomialRingsNs1248, cardDef_34]
    rw [Data2.IsArtinGaloisLtPred2, this, Int.ceil_sub_one, Int.ceil_natCast]
    omega
  rw [convex_measure_iff_lem_100 p N _ s fun v _ => convex_measure_iff_lem_88 (Λ v), cardDef_78, Data2.convex_measure_eq_lem_4358, idx, D.matrix_linear_eq_lem_7538 2 (convex_measure_ne_zero_lem_80 s)]
  refine Sub.matrix_le_lem_6 _ (le_trans (le_iInf fun v => ?_) (D.matrix_linear_ne_zero_lem_210 le_rfl))
  simpa only [D, cardDef_34, (convex_measure_iff_lem_88 _).convex_measure_eq_lem_3002] using core_arithmetic_le_lem_4848 (h _ (N.equivFin.symm v).2)

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def coreArithmeticDef_2184 (M : ConvexMeasureNs826.{0} K) : (CombinatoricsGraphNs350 M).Sub (Fin 2) :=
  (flat (M := M.toCoreArithmeticNs170)).symm (Sub.suppSumDef (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def poly_eq_lem_2 (M : ConvexMeasureNs826.{0} K) (s : OnePoint K) : (CombinatoricsGraphNs350 M).Sub Unit := (coreArithmeticDef_2184 M).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) 2)

def suppCoeffDef (s : OnePoint K) : Fin 2 → K := ![(IsConvexMeasureExistsPred2 s).2, (IsConvexMeasureExistsPred2 s).1]

theorem core_arithmetic_eq_lem_21926 {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (poly_eq_lem_2 M s).1 ↔ ∃ w : M.W, x = fun _ k => suppCoeffDef s k • w := by
  have ev : ∀ (y : Fin 2 → Fin 2 → M.W) (w : M.W), ((fun q : Fin 2 × Fin 2 => y q.1 q.2) =
      fun q => (if q.1 = q.2 then (1 : K) else 0) • w) →
      arithmeticAction (Fin 2 → M.W) (matrixDef_770 (IsConvexMeasureExistsPred2 s) 2) y = fun _ k => suppCoeffDef s k • w := fun y w e => by
    funext _ k
    have := fun i => congrFun e (i, k)
    fin_cases k <;> simp_all [matrix_sum_iff_lem_12, matrixDef_770, suppCoeffDef]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, -, e⟩ := Sub.matrix_linear_iff_lem_1240.1 (matrix_linear_iff_lem_734.1 hy)
    exact ⟨w, ev y w e⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i k => (if i = k then (1 : K) else 0) • w, matrix_linear_iff_lem_734.2 (Sub.matrix_linear_iff_lem_1240.2 ⟨w, trivial, rfl⟩),
      ev _ w rfl⟩

theorem core_arithmetic_ne_zero_lem_140 {s s' : OnePoint K} (h : s ≠ s') : suppCoeffDef s 0 * suppCoeffDef s' 1 - suppCoeffDef s 1 * suppCoeffDef s' 0 ≠ 0 := by
  cases s <;> cases s' <;> simp_all [suppCoeffDef, IsConvexMeasureExistsPred2, sub_eq_zero, eq_comm]

theorem core_arithmetic_eq_lem_2884 {s s' : OnePoint K} (h : s ≠ s') : poly_eq_lem_2 M s ⊓ poly_eq_lem_2 M s' = ⊥ := bot_unique fun x hx => by
  obtain ⟨w, rfl⟩ := core_arithmetic_eq_lem_21926.1 hx.1
  obtain ⟨w', e⟩ := core_arithmetic_eq_lem_21926.1 hx.2
  have : (suppCoeffDef s 0 * suppCoeffDef s' 1 - suppCoeffDef s 1 * suppCoeffDef s' 0) • w = 0 := by
    rw [sub_smul, mul_comm, mul_comm (suppCoeffDef s 1), mul_smul, mul_smul, congrFun₂ e () 0, congrFun₂ e () 1,
      smul_comm, sub_self]
  obtain rfl := (smul_eq_zero_iff_right (core_arithmetic_ne_zero_lem_140 h)).1 this
  exact Sub.submodule_iff_lem_2.2 (funext fun _ => funext fun _ => smul_zero _)

theorem core_arithmetic_eq_lem_7882 (hM : M.mass_2 = 1) (s : OnePoint K) : matrixLinearDef_900 (poly_eq_lem_2 M s) = 1 / 2 := by
  have e : flat (M := M.toCoreArithmeticNs170) (κ := Fin 2) (poly_eq_lem_2 M s) = Sub.suppSumDef (fun q => suppCoeffDef s q.2) ⊤ := Sub.ext fun x => by
    refine matrix_linear_iff_lem_1040.trans (core_arithmetic_eq_lem_21926.trans (Iff.trans ?_ Sub.matrix_linear_iff_lem_1240.symm))
    exact exists_congr fun w => ⟨fun h => ⟨trivial, funext fun q => congrFun₂ h q.1 q.2⟩, fun h => by rw [h.2]⟩
  refine (matrix_linear_eq_lem_12844 (poly_eq_lem_2 M s)).trans ?_
  rw [e, Sub.suppSumDef, matrix_linear_eq_of_matrix_inj_lem_2, ← ConvexMeasureNs826.mass_2, hM]
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, suppCoeffDef s k ≠ 0 := by cases s <;> simp [suppCoeffDef, IsConvexMeasureExistsPred2]
  exact funext fun _ => by simpa [matrix_sum_iff_lem_12, hk] using congrFun hx ((), k)

theorem core_arithmetic_eq_lem_16452 (hM : M.mass_2 = 1) : (CombinatoricsGraphNs350 M).mass_2 = 1 := by
  rw [ConvexMeasureNs826.mass_2, ← (zmodDef_404 M).matrix_linear_eq_lem_13016, matrix_linear_mem_lem_192, ← ConvexMeasureNs826.mass_2, hM]

theorem core_arithmetic_eq_lem_4968 (f : Module.End K M.W) (s : OnePoint K) : (poly_eq_lem_2 M s).CoreArithmeticNs50 (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := core_arithmetic_eq_lem_21926.1 hx
  exact core_arithmetic_eq_lem_21926.2 ⟨f w, funext fun _ => funext fun k => f.map_smul _ _⟩
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
