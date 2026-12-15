module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticSumPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs68
variable {B Z W V A Z' W' : Type} {X X' : V → Type}

theorem core_arithmetic_ne_zero_lem_650 {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.tensorPower n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

theorem core_arithmetic_ne_zero_lem_108 {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z' W' V X'} (hS : S ≠ 0) (hT : T ≠ 0) : S.tensorKronecker T ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hS
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 hT
  obtain ⟨w', hw'⟩ := Function.ne_iff.1 hz'
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hw'
  exact fun h => mul_ne_zero hx hx'
    (congrFun₃ h (fun b => (z b, z' b)) (fun b => (w b, w' b)) fun v => (x v, x' v))

variable [Fintype B] [DecidableEq B] [Fintype Z]

theorem core_arithmetic_exists_lem_322 {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) :
    ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ T.abelian_heights_le_lem u θ ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  refine ⟨fun b _ => w b, fun b z' => if z' = z b then 1 else 0, fun b z' => ?_, fun h => hw ?_⟩
  · by_cases e : z' = z b <;> simp [e]
  · funext x
    simpa [ConvexMeasureNs1988.abelian_heights_le_lem, Fintype.prod_boole, ← funext_iff] using congrFun h x

def IsMvpolyPolyEqPred34 (X : V → Type) (Z W A : Type) (n : ℕ) : ∀ p, (Fin n → matrix_linear_mem_lem_2650 X (fun _ : A => Z × W) p) →
    matrix_linear_mem_lem_2650 (fun v => Fin n → X v) (fun _ : A => (Fin n → Z) × (Fin n → W)) p
  | .inl _, x => x
  | .inr _, x => (fun i => (x i).1, fun i => (x i).2)

variable [Fintype W]

theorem core_arithmetic_eq_lem_6540 (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (n : ℕ) (x : ∀ p, Fin n → matrix_linear_mem_lem_2650 X (fun _ : A => Z × W) p) :
    tensorPower n (T.coreArithmeticDef_24 node) x = (T.tensorPower n).coreArithmeticDef_24 node fun p => IsMvpolyPolyEqPred34 X Z W A n p (x p) := by
  classical
  simp only [tensorPower, ConvexMeasureNs1988.coreArithmeticDef_24]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_, fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem core_arithmetic_le_lem_1144 (F : Flat) (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (n : ℕ) (y : V ⊕ A → EuclideanPlaneR2) :
    n * F.val (core_arithmetic_eq_lem_4396 (T.coreArithmeticDef_24 node) y) ≤ F.val (core_arithmetic_eq_lem_4396 ((T.tensorPower n).coreArithmeticDef_24 node) y) :=
  F.pow (T.coreArithmeticDef_24 node) y n ▸ F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (IsMvpolyPolyEqPred34 X Z W A n) (core_arithmetic_eq_lem_6540 T node n)) y

section artin_galois_prop_lem_828
variable {D : ConvexMeasureNs2180 B} {ε γ₀ : ℝ}

omit [Fintype B] [DecidableEq B] in
theorem core_arithmetic_eq_lem_532 (D : ConvexMeasureNs2180 B) (b : B) : (D.mvpoly_poly_val_exists_lem b).Finite := (Set.toFinite _).image _

omit [Fintype B] [DecidableEq B] in
theorem core_arithmetic_eq_lem_8538 (D : ConvexMeasureNs2180 B) (t : D.J → ℝ) (b : B) : (D.IsAbsSumLePred12 t b).Finite :=
  ((Set.toFinite _).image _).union ((Set.toFinite _).image _)

omit [Fintype B] in
theorem core_arithmetic_eq_lem_11468 (hD : D.CoreArithmeticNs3170 ε γ₀) (b : B) : (D.mvpoly_poly_val_exists_lem b).Nonempty :=
  let ⟨a, ha⟩ := hD.combinatorics_graph_eq_lem_462 b
  ⟨_, a, ha, rfl⟩

omit [Fintype B] in
theorem core_arithmetic_eq_lem_14528 (hD : D.CoreArithmeticNs3170 ε γ₀) (hγ : 0 < γ₀) (t : D.J → ℝ) (b : B) : (D.IsAbsSumLePred12 t b).Nonempty := by
  obtain ⟨a, ha⟩ := hD.combinatorics_graph_eq_lem_462 b
  rcases hc : D.val_fld_1856 a with _ | i
  · exact ⟨_, .inl ⟨a, ⟨ha, hc⟩, rfl⟩⟩
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.prop_fld_390 i)).ne'
  refine ⟨_, .inr ⟨j, ?_, rfl⟩⟩
  exact (hD.prop_fld_188 _ _ (hD.prop_fld_1060 j)).trans <| (mem_filter.1 hj).2 ▸ (hD.prop_fld_188 a i hc).symm.trans ha

omit [Fintype B] in
theorem core_arithmetic_subset_lem_54 (hD : D.CoreArithmeticNs3170 ε γ₀) {t : D.J → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (b : B) :
    D.IsAbsSumLePred12 t b ⊆ convexHull ℝ (D.mvpoly_poly_val_exists_lem b) := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl, rfl⟩)
  · exact subset_convexHull ℝ _ ⟨a, ha.1, rfl⟩
  · have hk : D.pos (D.convexMeasureDef_372 j) ∈ D.mvpoly_poly_val_exists_lem (D.convexMeasureDef_774 j) := ⟨_, rfl, rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.abs_mem_lem_370 j) (ht j)

omit [Fintype B] [DecidableEq B] in
theorem core_arithmetic_subset_lem_46 {R : Set EuclideanPlaneR2} {K S : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred R K) (hfin : ∀ b, (S b).Finite)
    (coeff_ne_zero_of_val_lem : ∀ b, (S b).Nonempty) (hS : ∀ b, S b ⊆ K b) :
    IsCompactConvexSubsetPred R (fun b => convexHull ℝ (S b)) ∧ ∀ b, convexHull ℝ (S b) ⊆ K b :=
  have hsub := fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(coeff_ne_zero_of_val_lem b).convexHull, (hfin b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩, hsub⟩

omit [Fintype B] [DecidableEq V] in
theorem core_arithmetic_le_lem_4712 (hD : D.CoreArithmeticNs3170 ε γ₀) {y : V → EuclideanPlaneR2} (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ tensorLiouvilleDef_92 y) :
    Flat.PolynomialRingsNs1990 (D.coreArithmeticDef_1124 y) ≤ Flat.PolynomialRingsNs1990 y := by
  refine convex_measure_le_lem_1976 _ _ ?_
  rintro (v | a | j | j)
  · exact (tensorLiouvilleDef_54 y v).2
  · exact hR _ ⟨a, rfl, rfl⟩
  · exact hR _ ⟨D.convexMeasureDef_372 j, rfl, rfl⟩
  · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.abs_mem_lem_370 j)

end artin_galois_prop_lem_828

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs68
