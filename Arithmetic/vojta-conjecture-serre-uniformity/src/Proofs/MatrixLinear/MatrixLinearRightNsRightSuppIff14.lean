module

public import Proofs.MatrixLinear.MatrixLinearNs1650PolyPrimeZmod

@[expose] public section

open Filter
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearRightNs
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem supp_iff_lem_14 {k : ℕ →₀ ℤ} {c : ℤ} {v : IsSubmoduleIffPred42 p m} : v ∈ suppAbsDef p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

omit [Fact p.Prime] in
theorem matrix_linear_mem_lem_2032 {k : ℕ →₀ ℤ} {a : ℕ} {u : IsSubmoduleIffPred42 p m} (hu : ∀ l, k l ≠ k a → u l = 0) {c : ℤ} {v : IsSubmoduleIffPred42 p m}
    (core_arithmetic_eq_lem_15176 : v ∈ suppAbsDef p m k c) : zmodDef_188 a u v ∈ suppAbsDef p m k c := by
  rw [supp_iff_lem_14] at core_arithmetic_eq_lem_15176 ⊢
  intro l hl
  rw [matrix_linear_eq_lem_13614, Finsupp.add_apply, Finsupp.smul_apply, core_arithmetic_eq_lem_15176 l hl, zero_add]
  by_cases ha : k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, _root_.smul_zero]
  · rw [core_arithmetic_eq_lem_15176 a ha, _root_.zero_smul]

omit [Fact p.Prime] in
theorem submodule_abs_zmod_eq_lem {k : ℕ →₀ ℤ} {a : ℕ} {u : IsSubmoduleIffPred42 p m} (hu : ∀ l, k l ≠ k a → u l = 0) : MatrixLinearNs614 (convexMeasureDef_476 a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v core_arithmetic_eq_lem_15176 => matrix_linear_mem_lem_2032 hu core_arithmetic_eq_lem_15176) fun v core_arithmetic_eq_lem_15176 => ?_
  refine ⟨zmodDef_188 a (-u) v, matrix_linear_mem_lem_2032 (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) core_arithmetic_eq_lem_15176, ?_⟩
  have := matrix_linear_eq_lem_6832 a (-u) v
  rwa [neg_neg] at this

omit [Fact p.Prime] in
theorem submodule_eq_zero_lem_52 (v : IsSubmoduleIffPred42 p m) : MatrixLinearNs1468 (coreArithmeticDef_62 v) := Or.inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem submodule_eq_lem_302 (g : MatrixLinearNs806 p m) (v : IsSubmoduleIffPred42 p m) : matrix_linear_eq_lem_120 g (coreArithmeticDef_62 v) = coreArithmeticDef_62 (g.1 v) := by
  rw [matrix_linear_eq_lem_120, Submodule.map_span, Set.image_singleton]; rfl

omit [Fact p.Prime] in
theorem matrix_linear_eq_of_zmod_lem_114 {a : ℕ} {v : IsSubmoduleIffPred42 p m} (core_arithmetic_eq_lem_15176 : v a = 0) : WittSubspaceNs908 (Finsupp.single a 1) (coreArithmeticDef_62 v) := by
  have h : coreArithmeticDef_62 v ≤ suppAbsDef p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, supp_iff_lem_14]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem matrix_linear_prop_lem_2584 {L : Type*} [CoreArithmeticExtendNs4 L] {q : ℕ} {x y : ℕ → ι → FilteredRingGrading L} (P : ι → Prop)
    (h : CoreArithmeticNs1194 q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : CoreArithmeticNs1194 q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : CoreArithmeticNs1194 q x y := by
  refine CoreArithmeticNs1194.convex_measure_prop_lem_1706 P fun j => ?_
  by_cases hj : j
  · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩

theorem matrix_linear_eq_lem_13638 {L : Type*} [CoreArithmeticExtendNs4 L] {q : ℕ} {x x' : ℕ → ι → FilteredRingGrading L} {T S U : ℕ → ι → ConvexMeasureLatticeNs L} {E : ConvexMeasureLatticeNs L}
    (A : CoreArithmeticNs1194 q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : CoreArithmeticNs1194 q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i) (hU : ∀ D i, Commute E (U D i)) :
    CoreArithmeticNs1194 q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i := by
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹ * E).trans
    ((CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans ((B.smul fun D i => (T D i)⁻¹).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]

theorem matrix_linear_eq_lem_5220 {a : ℕ} {v : ι → IsSubmoduleIffPred42 p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    ConvexMeasureCellNs4 (X.matrixLinearDef_216 a) p fun _ i => X.ζ (coreArithmeticDef_62 (v i)) := by
  have := fin.to_subtype
  refine ConvexMeasureCellNs4.convex_measure_prop_lem_1706 (fun i => (⟨v i, i, rfl⟩ : Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e : (fun (_ : ℕ) (i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.ζ (coreArithmeticDef_62 (v i))) =
      fun _ _ => X.ζ (coreArithmeticDef_62 (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (X.matrix_linear_ne_zero_lem_622 (h i₀)).lin_indep_exists_lem _

theorem matrix_linear_eq_lem_1520 {N : ConvexMeasureCellNs8 Ω} {y : Ω.F} (h : N.WittSubspacePointsNs4 y) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) : convexMeasureDef_274 (N.tor p D t) • y = y :=
  convex_measure_eq_lem_7458 fun a => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (h a) _

theorem matrix_linear_prop_lem_386 {g : MatrixLinearNs806 p m} {k : ℕ →₀ ℤ} (h : MatrixLinearNs614 g k k) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    Commute (X.a g) (convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D t)) := by
  rw [commute_iff_eq, X.matrix_linear_eq_lem_6324, X.sum_mem_lem_1464 h]

theorem matrix_linear_eq_lem_192 {a : ℕ} (ha : a ≠ 0) (t : ι → (AlgClosureLoc6 p)ˣ) {s : ℕ → ι → (TensorLiouvilleTellNs Ω)ˣ} {v : ι → IsSubmoduleIffPred42 p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.matrixLinearDef_216 0).ConvexMeasureCellNs6 (s D i).1) (polynomialRingsDef_692 : ∀ D i, (X.matrixLinearDef_216 a).ConvexMeasureCellNs6 (s D i).1)
    (artinGaloisDef_678 : ∀ D i, Commute (X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a))) (convexMeasureDef_274 (s D i))) :
    CoreArithmeticNs1194 p (fun D i => (convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (t i))⁻¹ * X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a)) * convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (t i))) •
            convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + v i)))
      fun D i => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (t i) * s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + (convexMeasureDef_40 a + v i))) := by
  have artinGaloisDef_144 : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p fun D i => convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + v i)) :=
    (matrix_linear_eq_lem_5220 X (v := fun i => convexMeasureDef_40 0 + v i)
      ((fin.image (convexMeasureDef_40 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [v0]).tensor_liouville_prop_lem_2 s0
  have matrixDef_514 : ∀ D i, (X.matrixLinearDef_216 a).WittSubspacePointsNs4 (convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + v i))) := fun D i =>
    (polynomialRingsDef_692 D i).polynomial_rings_prop_lem_2038 (X.sum_mem_lem_1840 (submodule_eq_zero_lem_52 _) (matrix_linear_eq_of_zmod_lem_114 (by simp [va, ha])))
  have core_arithmetic_le_lem_5908 : (Set.range fun i => convexMeasureDef_40 0 + (convexMeasureDef_40 a + v i)).Finite :=
    (fin.image fun w => convexMeasureDef_40 0 + (convexMeasureDef_40 a + w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have MatrixLinearNs1222 := (matrix_linear_eq_lem_5220 X (a := 0) core_arithmetic_le_lem_5908 fun i => by simp [v0, ha]).tensor_liouville_prop_lem_2 s0
  have PolynomialRingsNs2238 := (matrix_linear_eq_lem_5220 X (a := a) core_arithmetic_le_lem_5908 fun i => by simp [va, ha]).tensor_liouville_prop_lem_2 polynomialRingsDef_692
  have hE : ∀ D i, X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a)) • convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + v i)) =
      convexMeasureDef_274 (s D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + (convexMeasureDef_40 a + v i))) := fun D i => by
    rw [← mul_smul, (artinGaloisDef_678 D i).eq, mul_smul, X.matrix_linear_eq_lem_3236 _ (submodule_eq_zero_lem_52 _), submodule_eq_lem_302, matrix_linear_eq_lem_12624]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [v0, add_assoc, add_comm (v i)]
  have hT : ∀ D r, Commute (X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a)))
      (convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D r)) := by
    refine matrix_linear_prop_lem_386 X (submodule_abs_zmod_eq_lem fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  have A := MatrixLinearNs850.matrix_linear_eq_lem_13180 artinGaloisDef_144 (ConvexMeasureCellNs4.convex_measure_le_lem_2492 matrixDef_514) t
  have B := MatrixLinearNs850.matrix_linear_eq_lem_13180 MatrixLinearNs1222 PolynomialRingsNs2238 t
  simp only [map_mul, map_inv] at A B ⊢
  exact (matrix_linear_eq_lem_13638 A B (fun D i => matrix_linear_eq_lem_1520 (matrixDef_514 D i) D (t i)) hE fun D i => hT D (t i)).trans
    (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => (mul_smul _ _ _).symm)

section Right
open Classical in
def IsMatrixMatrixExistsPred12 (𝔞 : List (ℕ × (ι → AlgClosureLoc6 p))) (D : ℕ) (i : ι) : (TensorLiouvilleTellNs Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.matrixLinearDef_216 l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def suppCoeffDef (m : ℕ) (𝔞 : List (ℕ × (ι → AlgClosureLoc6 p))) (i : ι) : IsSubmoduleIffPred42 p m := (𝔞.map fun l => if l.2 i = 0 then 0 else convexMeasureDef_40 l.1).sum
def rhs (𝔞 : List (ℕ × (ι → AlgClosureLoc6 p))) (D : ℕ) (i : ι) : Ω.F := convexMeasureDef_274 (IsMatrixMatrixExistsPred12 X 𝔞 D i) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + suppCoeffDef m 𝔞 i))

variable {𝔞 h_step_hyp_23402 : List (ℕ × (ι → AlgClosureLoc6 p))} {l : ℕ × (ι → AlgClosureLoc6 p)} {i : ι}
theorem matrix_linear_ne_zero_lem_62 (h : l.2 i = 0) (D : ℕ) : IsMatrixMatrixExistsPred12 X (l :: 𝔞) D i = IsMatrixMatrixExistsPred12 X 𝔞 D i := by simp [IsMatrixMatrixExistsPred12, h]
theorem matrix_linear_eq_lem_13296 (h : l.2 i ≠ 0) (D : ℕ) :
    IsMatrixMatrixExistsPred12 X (l :: 𝔞) D i = (X.matrixLinearDef_216 l.1).tor p D (Units.mk0 _ h) * IsMatrixMatrixExistsPred12 X 𝔞 D i := by simp [IsMatrixMatrixExistsPred12, h]
theorem matrix_linear_ne_zero_lem_74 (h : l.2 i = 0) : suppCoeffDef m (l :: 𝔞) i = suppCoeffDef m 𝔞 i := by simp [suppCoeffDef, h]
theorem matrix_linear_eq_lem_900 (h : l.2 i ≠ 0) : suppCoeffDef m (l :: 𝔞) i = convexMeasureDef_40 l.1 + suppCoeffDef m 𝔞 i := by simp [suppCoeffDef, h]

theorem abs_eq_zero_lem_62 (𝔞 : List (ℕ × (ι → AlgClosureLoc6 p))) : (Set.range (suppCoeffDef m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (convexMeasureDef_40 l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : l.2 i = 0
    · exact Or.inl ⟨i, (matrix_linear_ne_zero_lem_74 h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (matrix_linear_eq_lem_900 h).symm⟩

theorem coeff_eq_lem_636 {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : suppCoeffDef m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rwa [matrix_linear_ne_zero_lem_74 hl]
    · rw [matrix_linear_eq_lem_900 hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]

theorem matrix_linear_prop_lem_188 {P : (TensorLiouvilleTellNs Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u')) {D : ℕ}
    (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.matrixLinearDef_216 l.1).tor p D t)) (i : ι) : P (IsMatrixMatrixExistsPred12 X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem matrix_linear_eq_lem_11044 (a D : ℕ) (i : ι) : (X.matrixLinearDef_216 a).ConvexMeasureCellNs6 (IsMatrixMatrixExistsPred12 X 𝔞 D i).1 :=
  matrix_linear_prop_lem_188 X (P := fun u => (X.matrixLinearDef_216 a).ConvexMeasureCellNs6 u.1) (fun _ => Commute.one_right _) (fun _ _ => ConvexMeasureCellNs8.ConvexMeasureCellNs6.mul)
    (fun _ _ _ => X.matrix_linear_eq_lem_7750 _ _ _) i

theorem matrix_linear_prop_lem_172 {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a))) (convexMeasureDef_274 (IsMatrixMatrixExistsPred12 X 𝔞 D i)) := by
  refine matrix_linear_prop_lem_188 X (P := fun u => Commute (X.a (convexMeasureDef_476 0 (convexMeasureDef_40 a))) (convexMeasureDef_274 u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine matrix_linear_prop_lem_386 X (submodule_abs_zmod_eq_lem fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])

theorem matrix_linear_eq_lem_6914 (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p (rhs X 𝔞) :=
  (matrix_linear_eq_lem_5220 X (v := fun i => convexMeasureDef_40 0 + suppCoeffDef m 𝔞 i)
    (((abs_eq_zero_lem_62 𝔞).image (convexMeasureDef_40 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [coeff_eq_lem_636 h0]).tensor_liouville_prop_lem_2 fun D i => matrix_linear_eq_lem_11044 X 0 D i

theorem matrix_linear_eq_lem_2956 (h : 𝔞.Perm h_step_hyp_23402) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X h_step_hyp_23402 D i := by
  have core_arithmetic_eq_lem_15176 : suppCoeffDef m 𝔞 i = suppCoeffDef m h_step_hyp_23402 i := (h.map _).sum_eq
  have ht : IsMatrixMatrixExistsPred12 X 𝔞 D i = IsMatrixMatrixExistsPred12 X h_step_hyp_23402 D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.matrix_linear_eq_lem_7750 _ _ _ _)
  rw [rhs, rhs, core_arithmetic_eq_lem_15176, ht]

theorem matrix_linear_eq_lem_1242 (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    CoreArithmeticNs1194 p (fun D i => X.artinGaloisDef_1432 0 (convexMeasureDef_40 l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h_deriv_hyp_28 : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine matrix_linear_prop_lem_2584 (fun i => l.2 i = 0) (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_) ?_
  · rw [rhs, rhs, matrix_linear_ne_zero_lem_62 X i.2, matrix_linear_ne_zero_lem_74 i.2, i.2, X.convex_measure_eq_lem_7370, one_smul]
  · have S := matrix_linear_eq_lem_192 X (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => IsMatrixMatrixExistsPred12 X 𝔞 D i) (v := fun i => suppCoeffDef m 𝔞 i)
      ((abs_eq_zero_lem_62 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => coeff_eq_lem_636 h_deriv_hyp_28 _)
      (fun i => coeff_eq_lem_636 ha _) (fun D i => matrix_linear_eq_lem_11044 X _ D _) (fun D i => matrix_linear_eq_lem_11044 X _ D _)
      fun D i => matrix_linear_prop_lem_172 X h_deriv_hyp_28 ha D _
    refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans (S.trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_))
    · rw [MatrixLinearNs850.artinGaloisDef_1432, dite_eq_right i.2, rhs]
    · rw [rhs, matrix_linear_eq_lem_13296 X i.2, matrix_linear_eq_lem_900 i.2]
end Right

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearRightNs
