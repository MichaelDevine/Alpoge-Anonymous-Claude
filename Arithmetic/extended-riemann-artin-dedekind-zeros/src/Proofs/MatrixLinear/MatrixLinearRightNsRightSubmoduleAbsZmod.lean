module

public import Proofs.MatrixLinear.MatrixLinearNs1650PolyPrimeZmodPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14Part2

@[expose] public section

open Filter
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearRightNs
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem submodule_abs_zmod_eq_lem {k : ℕ →₀ ℤ} {a : ℕ} {u : IsSubmoduleIffPred42 p m} (hu : ∀ l, k l ≠ k a → u l = 0) :
    MatrixLinearNs614 (convexMeasureDef_476 a u) k k :=
  MatrixLinearNs1650.submodule_abs_zmod_eq_lem (supp_iff_lem_14.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact Finsupp.erase_same
    · rw [Finsupp.erase_ne h]
      exact hu l hl)

omit [Fact p.Prime] in
theorem submodule_eq_zero_lem_52 (v : IsSubmoduleIffPred42 p m) : MatrixLinearNs1468 (coreArithmeticDef_62 v) := .inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem submodule_eq_lem_302 (g : MatrixLinearNs806 p m) (v : IsSubmoduleIffPred42 p m) : matrix_linear_eq_lem_120 g (coreArithmeticDef_62 v) = coreArithmeticDef_62 (g.1 v) := MatrixLinearNs1650.submodule_eq_lem_302 g v

omit [Fact p.Prime] in
theorem matrix_linear_eq_of_zmod_lem_114 {a : ℕ} {v : IsSubmoduleIffPred42 p m} (core_arithmetic_eq_lem_15176 : v a = 0) : WittSubspaceNs908 (Finsupp.single a 1) (coreArithmeticDef_62 v) :=
  matrix_linear_eq_lem_6092 (c := 0) <| (Submodule.span_singleton_le_iff_mem _ _).2 <| supp_iff_lem_14.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact core_arithmetic_eq_lem_15176
    · simp [Finsupp.single_apply, h.symm] at hl

theorem matrix_linear_prop_lem_2584 {L : Type*} [CoreArithmeticExtendNs4 L] {q : ℕ} {x y : ℕ → ι → FilteredRingGrading L} (P : ι → Prop)
    (h : CoreArithmeticNs1194 q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : CoreArithmeticNs1194 q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : CoreArithmeticNs1194 q x y :=
  CoreArithmeticNs1194.convex_measure_prop_lem_1706 P fun j => by
    by_cases hj : j
    · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, cast i.2.symm hj⟩
    · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hp => hj (cast i.2 hp)⟩

theorem matrix_linear_eq_lem_13638 {L : Type*} [CoreArithmeticExtendNs4 L] {q : ℕ} {x x' : ℕ → ι → FilteredRingGrading L}
    {T S U : ℕ → ι → ConvexMeasureLatticeNs L} {E : ConvexMeasureLatticeNs L}
    (A : CoreArithmeticNs1194 q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : CoreArithmeticNs1194 q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i)
    (hU : ∀ D i, Commute E (U D i)) :
    CoreArithmeticNs1194 q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i :=
  (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by simp only [mul_smul, hS]).trans <|
    (A.symm.smul fun D i => (T D i)⁻¹ * E).trans <|
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]).trans <|
    (B.smul fun D i => (T D i)⁻¹).trans <|
    CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [mul_smul, inv_smul_smul]

theorem matrix_linear_eq_lem_5220 {a : ℕ} {v : ι → IsSubmoduleIffPred42 p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    ConvexMeasureCellNs4 (X.matrixLinearDef_216 a) p fun _ i => X.ζ (coreArithmeticDef_62 (v i)) := by
  have := fin.to_subtype
  refine ConvexMeasureCellNs4.convex_measure_prop_lem_1706 (fun i => (⟨v i, i, rfl⟩ : Set.range v)) fun j => ?_
  obtain ⟨_, i₀, rfl⟩ := j
  have e : ∀ i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}, v i.1 = v i₀ :=
    fun i => congrArg Subtype.val i.2
  simp only [e]
  exact (X.matrix_linear_ne_zero_lem_622 (h i₀)).lin_indep_exists_lem _

theorem matrix_linear_eq_lem_1520 {N : ConvexMeasureCellNs8 Ω} {y : Ω.F} (h : N.WittSubspacePointsNs4 y) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    convexMeasureDef_274 (N.tor p D t) • y = y :=
  convex_measure_eq_lem_7458 fun c => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (h c) _

theorem matrix_linear_prop_lem_386 {g : MatrixLinearNs806 p m} {k : ℕ →₀ ℤ} (h : MatrixLinearNs614 g k k) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    Commute (X.a g) (convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D t)) := by
  show _ * _ = _ * _
  rw [X.matrix_linear_eq_lem_6324, X.sum_mem_lem_1464 h]

theorem matrix_linear_eq_lem_192 {a : ℕ} (ha : a ≠ 0) (t : ι → (AlgClosureLoc6 p)ˣ) {s : ℕ → ι → (TensorLiouvilleTellNs Ω)ˣ} {v : ι → IsSubmoduleIffPred42 p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.matrixLinearDef_216 0).ConvexMeasureCellNs6 (s D i).1) (polynomialRingsDef_692 : ∀ D i, (X.matrixLinearDef_216 a).ConvexMeasureCellNs6 (s D i).1)
    (artinGaloisDef_678 : ∀ D i, Commute (X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a))) (convexMeasureDef_274 (s D i))) :
    CoreArithmeticNs1194 p (fun D i => (convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (t i))⁻¹ * X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a)) *
            convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (t i))) • convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + v i)))
      fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (t i) * s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + (convexMeasureDef_40 a + v i))) := by
  have core_arithmetic_le_lem_5908 : ∀ f : IsSubmoduleIffPred42 p m → IsSubmoduleIffPred42 p m, (Set.range fun i => f (v i)).Finite := fun f =>
    (fin.image f).subset (Set.range_subset_iff.2 fun i => ⟨v i, ⟨i, rfl⟩, rfl⟩)
  have e0 : ∀ i, (convexMeasureDef_40 0 + v i : IsSubmoduleIffPred42 p m) 0 = 1 := fun i => by simp [v0]
  have matrix_linear_eq_lem_13958 : ∀ i, (convexMeasureDef_40 0 + v i : IsSubmoduleIffPred42 p m) a = 0 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have h_step_hyp_14926 : ∀ i, (convexMeasureDef_40 0 + (convexMeasureDef_40 a + v i) : IsSubmoduleIffPred42 p m) 0 = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, v0]
  have ea' : ∀ i, (convexMeasureDef_40 0 + (convexMeasureDef_40 a + v i) : IsSubmoduleIffPred42 p m) a = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have matrixLinearDef_800 : ∀ D i, (X.matrixLinearDef_216 a).WittSubspacePointsNs4 (convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + v i))) := fun D i =>
    (polynomialRingsDef_692 D i).polynomial_rings_prop_lem_2038 (X.sum_mem_lem_1840 (submodule_eq_zero_lem_52 _) (matrix_linear_eq_of_zmod_lem_114 (matrix_linear_eq_lem_13958 i)))
  have x0 : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p fun D i => convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + v i)) :=
    (matrix_linear_eq_lem_5220 X (core_arithmetic_le_lem_5908 (convexMeasureDef_40 0 + ·)) e0).tensor_liouville_prop_lem_2 s0
  have sumDef_200 : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p fun D i => convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + (convexMeasureDef_40 a + v i))) :=
    (matrix_linear_eq_lem_5220 X (core_arithmetic_le_lem_5908 fun w => convexMeasureDef_40 0 + (convexMeasureDef_40 a + w)) h_step_hyp_14926).tensor_liouville_prop_lem_2 s0
  have wittSubspaceDef_750 : ConvexMeasureCellNs4 (X.matrixLinearDef_216 a) p fun D i => convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + (convexMeasureDef_40 a + v i))) :=
    (matrix_linear_eq_lem_5220 X (core_arithmetic_le_lem_5908 fun w => convexMeasureDef_40 0 + (convexMeasureDef_40 a + w)) ea').tensor_liouville_prop_lem_2 polynomialRingsDef_692
  have A := MatrixLinearNs850.matrix_linear_eq_lem_13180 (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) x0
    (ConvexMeasureCellNs4.convex_measure_le_lem_2492 matrixLinearDef_800) t
  have B := MatrixLinearNs850.matrix_linear_eq_lem_13180 (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) sumDef_200 wittSubspaceDef_750 t
  simp only [map_mul] at A B
  have hE : ∀ D i, X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a)) • convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + v i)) =
      convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + (convexMeasureDef_40 a + v i))) := fun D i => by
    rw [← mul_smul, (artinGaloisDef_678 D i).eq, mul_smul, X.matrix_linear_eq_lem_3236 _ (submodule_eq_zero_lem_52 _), submodule_eq_lem_302, matrix_linear_eq_lem_12624, e0 i,
      one_smul, Finsupp.erase_single_ne ha.symm, add_assoc, add_comm (v i)]
  have hU : ∀ D i, Commute (X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a)))
      (convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D (t i))) :=
    fun D i => matrix_linear_prop_lem_386 X (submodule_abs_zmod_eq_lem fun l hl => by
      rcases eq_or_ne l a with rfl | h
      · exact (hl (by simp [Finsupp.single_apply, ha, ha.symm])).elim
      · simp [Finsupp.single_apply, h.symm]) D (t i)
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [map_inv]).trans <|
    (matrix_linear_eq_lem_13638 (T := fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (t i)))
      (S := fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (t i))) A B
      (fun D i => matrix_linear_eq_lem_1520 (matrixLinearDef_800 D i) D (t i)) hE hU).trans <|
    CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [map_mul, mul_smul]

section Right
open Classical in
def IsMatrixMatrixExistsPred12 (𝔞 : List (ℕ × (ι → AlgClosureLoc6 p))) (D : ℕ) (i : ι) : (TensorLiouvilleTellNs Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.matrixLinearDef_216 l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def suppCoeffDef (m : ℕ) (𝔞 : List (ℕ × (ι → AlgClosureLoc6 p))) (i : ι) : IsSubmoduleIffPred42 p m :=
  (𝔞.map fun l => if l.2 i = 0 then 0 else convexMeasureDef_40 l.1).sum
def rhs (𝔞 : List (ℕ × (ι → AlgClosureLoc6 p))) (D : ℕ) (i : ι) : Ω.F :=
  convexMeasureDef_274 (IsMatrixMatrixExistsPred12 X 𝔞 D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + suppCoeffDef m 𝔞 i))

variable {𝔞 h_step_hyp_23402 : List (ℕ × (ι → AlgClosureLoc6 p))} {l : ℕ × (ι → AlgClosureLoc6 p)} {i : ι}
theorem matrix_linear_ne_zero_lem_62 (h : l.2 i = 0) (D : ℕ) : IsMatrixMatrixExistsPred12 X (l :: 𝔞) D i = IsMatrixMatrixExistsPred12 X 𝔞 D i := by
  simp [IsMatrixMatrixExistsPred12, h]
theorem matrix_linear_eq_lem_13296 (h : l.2 i ≠ 0) (D : ℕ) :
    IsMatrixMatrixExistsPred12 X (l :: 𝔞) D i = (X.matrixLinearDef_216 l.1).tor p D (Units.mk0 _ h) * IsMatrixMatrixExistsPred12 X 𝔞 D i := by
  simp [IsMatrixMatrixExistsPred12, h]
theorem matrix_linear_ne_zero_lem_74 (h : l.2 i = 0) : suppCoeffDef m (l :: 𝔞) i = suppCoeffDef m 𝔞 i := by
  simp [suppCoeffDef, h]
theorem matrix_linear_eq_lem_900 (h : l.2 i ≠ 0) : suppCoeffDef m (l :: 𝔞) i = convexMeasureDef_40 l.1 + suppCoeffDef m 𝔞 i := by
  simp [suppCoeffDef, h]

theorem abs_eq_zero_lem_62 (𝔞 : List (ℕ × (ι → AlgClosureLoc6 p))) : (Set.range (suppCoeffDef m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (Set.range_subset_iff.2 fun i => by simp [suppCoeffDef])
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (convexMeasureDef_40 l.1 + ·))).subset (Set.range_subset_iff.2 fun i => ?_)
    by_cases h : l.2 i = 0
    · exact .inl ⟨i, (matrix_linear_ne_zero_lem_74 h).symm⟩
    · exact .inr ⟨_, ⟨i, rfl⟩, (matrix_linear_eq_lem_900 h).symm⟩

theorem coeff_eq_lem_636 {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : suppCoeffDef m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => simp [suppCoeffDef]
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rw [matrix_linear_ne_zero_lem_74 hl, ih]
    · rw [matrix_linear_eq_lem_900 hl, Finsupp.add_apply, ih, add_zero]
      simp [Finsupp.single_apply, h l (by simp)]

theorem matrix_linear_prop_lem_188 {P : (TensorLiouvilleTellNs Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u'))
    {D : ℕ} (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.matrixLinearDef_216 l.1).tor p D t)) (i : ι) : P (IsMatrixMatrixExistsPred12 X 𝔞 D i) := by
  unfold IsMatrixMatrixExistsPred12
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem matrix_linear_eq_lem_11044 (a D : ℕ) (i : ι) : (X.matrixLinearDef_216 a).ConvexMeasureCellNs6 (IsMatrixMatrixExistsPred12 X 𝔞 D i).1 :=
  matrix_linear_prop_lem_188 X (P := fun u => (X.matrixLinearDef_216 a).ConvexMeasureCellNs6 u.1) (fun _ => Commute.one_right _)
    (fun _ _ h h' => h.mul h') (fun l _ t => X.matrix_linear_eq_lem_7750 _ _ _) i

theorem matrix_linear_prop_lem_172 {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a))) (convexMeasureDef_274 (IsMatrixMatrixExistsPred12 X 𝔞 D i)) :=
  matrix_linear_prop_lem_188 X (P := fun u => Commute (X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a))) (convexMeasureDef_274 u))
    (by rw [map_one]; exact Commute.one_right _)
    (fun _ _ h h' => by rw [map_mul]; exact h.mul_right h')
    (fun l hl t => matrix_linear_prop_lem_386 X (k := Finsupp.single l.1 1) (submodule_abs_zmod_eq_lem fun l' hl' => by
      rcases eq_or_ne l' a with rfl | h
      · exact (hl' (by simp [Finsupp.single_apply, h0 l hl, ha l hl])).elim
      · simp [Finsupp.single_apply, h.symm]) D t) i

theorem matrix_linear_eq_lem_6914 (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p (rhs X 𝔞) :=
  (matrix_linear_eq_lem_5220 X (v := fun i => convexMeasureDef_40 0 + suppCoeffDef m 𝔞 i)
    (((abs_eq_zero_lem_62 𝔞).image (convexMeasureDef_40 0 + ·)).subset
      (Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [coeff_eq_lem_636 h0]).tensor_liouville_prop_lem_2 fun D i => matrix_linear_eq_lem_11044 X 0 D i

theorem matrix_linear_eq_lem_2956 (h : 𝔞.Perm h_step_hyp_23402) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X h_step_hyp_23402 D i := by
  have core_arithmetic_eq_lem_15176 : suppCoeffDef m 𝔞 i = suppCoeffDef m h_step_hyp_23402 i := by
    unfold suppCoeffDef
    exact (h.map _).sum_eq
  have ht : IsMatrixMatrixExistsPred12 X 𝔞 D i = IsMatrixMatrixExistsPred12 X h_step_hyp_23402 D i := by
    unfold IsMatrixMatrixExistsPred12
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs <;> first | exact .one_left _ | exact .one_right _ |
      exact Commute.units_val_iff.1 (X.matrix_linear_eq_lem_7750 _ _ _ _)
  unfold rhs
  rw [core_arithmetic_eq_lem_15176, ht]

theorem matrix_linear_eq_lem_1242 (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    CoreArithmeticNs1194 p (fun D i => X.artinGaloisDef_1432 0 (convexMeasureDef_40 l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h_deriv_hyp_28 : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine matrix_linear_prop_lem_2584 (fun i => l.2 i = 0) (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_) ?_
  · rw [i.2, X.convex_measure_eq_lem_7370, one_smul, rhs, rhs, matrix_linear_ne_zero_lem_62 X i.2, matrix_linear_ne_zero_lem_74 i.2]
  · have S := matrix_linear_eq_lem_192 X (h0 l (by simp)) (fun i : {i // ¬ l.2 i = 0} => Units.mk0 _ i.2)
      (s := fun D i => IsMatrixMatrixExistsPred12 X 𝔞 D i.1) (v := fun i => suppCoeffDef m 𝔞 i.1)
      ((abs_eq_zero_lem_62 𝔞).subset (Set.range_subset_iff.2 fun i => ⟨i.1, rfl⟩))
      (fun i => coeff_eq_lem_636 h_deriv_hyp_28 i.1) (fun i => coeff_eq_lem_636 ha i.1) (fun D i => matrix_linear_eq_lem_11044 X 0 D i.1)
      (fun D i => matrix_linear_eq_lem_11044 X l.1 D i.1) (fun D i => matrix_linear_prop_lem_172 X h_deriv_hyp_28 ha D i.1)
    refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans (S.trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_))
    · rw [MatrixLinearNs850.artinGaloisDef_1432, dite_eq_right i.2]
      rfl
    · rw [rhs, matrix_linear_eq_lem_13296 X i.2, matrix_linear_eq_lem_900 i.2]
end Right

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearRightNs
