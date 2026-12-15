import Proofs.WittSubspace.AllDegreesFormLinIndepEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleModuleSubmoduleMatrixMatrix

section

open scoped ENNReal
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville CoreArithmeticNs170

section h_step_hyp_35978
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem matrix_eq_lem_444 (t : Matrix κ ι R) : matrixMatrixDef_176 n t = submoduleMatrixMatrixDef_6 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixMatrixDef_176, submoduleMatrixMatrixDef_6, h]
  · simp [matrixMatrixDef_176, submoduleMatrixMatrixDef_6, h, Ne.symm h]

omit [Fintype n] in
theorem matrix_eq_lem_1964 (t : Matrix κ ι R) :
    submoduleMatrixMatrixDef_6 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [submoduleMatrixMatrixDef_6, Matrix.kroneckerMap_apply]
  · simp [submoduleMatrixMatrixDef_6, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem core_arithmetic_eq_of_matrix_lem_730 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    submoduleMatrixMatrixDef_6 n (s * t) = submoduleMatrixMatrixDef_6 n s * submoduleMatrixMatrixDef_6 n t := by
  rw [matrix_eq_lem_1964, matrix_eq_lem_1964, matrix_eq_lem_1964, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]

omit [Fintype n] in
theorem matrix_eq_lem_2950 [DecidableEq ι] : submoduleMatrixMatrixDef_6 n (1 : Matrix ι ι R) = 1 := by
  rw [matrix_eq_lem_1964, Matrix.one_kronecker_one]

theorem core_arithmetic_eq_of_matrix_lem_414 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R}
    (h : s * t = 1) :
    submoduleMatrixMatrixDef_6 n s * submoduleMatrixMatrixDef_6 n t = 1 := by
  rw [← core_arithmetic_eq_of_matrix_lem_730, h, matrix_eq_lem_2950]
end h_step_hyp_35978

section Flat
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι]
  [Fintype κ]

def coreArithmeticDef_2718 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.power_2 n).Sub Unit :=
  flat.symm (U.pow (Unit × n))

theorem abs_lt_lem_390 (U : M.Sub Unit) : flat ((coreArithmeticDef_2718 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => matrix_linear_iff_lem_1040.trans <|
      (Sub.submodule_iff_lem_6 (M := M.power_2 n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (matrix_linear_iff_lem_734 (B := U.pow (Unit × n))).trans Sub.submodule_iff_lem_6).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩
      Sub.submodule_iff_lem_6.symm

theorem core_arithmetic_eq_lem_1484 (A : (M.power_2 n).Sub ι) (B : (M.power_2 n).Sub κ) :
    flat (A.convex_measure_eq_lem_4092 B) = ((flat A).convex_measure_eq_lem_4092 (flat B)).tensorLiouvilleDef_10
        (IsCoreArithmeticExistsPred526 R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => matrix_linear_iff_lem_1040.trans <|
      (Sub.matrix_linear_iff_lem_678 (M := M.power_2 n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.matrix_linear_iff_lem_450.trans Sub.matrix_linear_iff_lem_678)

omit [Fintype ι] in
theorem convex_measure_mem_lem_58 [DecidableEq ι] (e : κ ≃ ι) : IsCoreArithmeticExistsPred526 R e.symm * IsCoreArithmeticExistsPred526 R e = 1 := by
  rw [matrix_eq_lem_2946, e.self_comp_symm, matrix_eq_lem_1206]
end Flat

end Arithmetic2.AllDegreesForm

end

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville CoreArithmeticNs170

section CoreArithmeticNs3364
variable {n : Type} [Fintype n] [Nonempty n]

theorem card_ne_zero_lem_52 : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]

omit [Nonempty n] in
theorem card_iff_lem_28 : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _

omit [Nonempty n] in
theorem card_iff_lem {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]

theorem card_iff_lem_6 {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, card_ne_zero_lem_52 (n := n)]

theorem tendsto_card_iff_lem (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel card_ne_zero_lem_52 card_iff_lem_28

theorem tendsto_card_iff_lem_2 {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [tendsto_card_iff_lem] using ENNReal.Tendsto.const_mul h
        (Or.inr (card_iff_lem_28 (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (card_ne_zero_lem_52 (n := n)))
end CoreArithmeticNs3364

section CoreArithmeticNs3872
variable (N : CoreArithmeticNs3872.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]

def cardDef_14 {ι : Type} [Fintype ι] (A B : (N.toCoreArithmeticNs170.power_2 n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n

omit [Nonempty n] in
theorem core_arithmetic_prop_lem_1808 : ConvexMeasureStruct74 (N.toCoreArithmeticNs170.power_2 n) (cardDef_14 N n) where
  convex_measure_eq_zero_lem_766 h := by rw [cardDef_14, N.convex_measure_eq_zero_lem_766 (flat.monotone h), ENNReal.zero_div]
  prop_fld_2318 A B := by rw [cardDef_14, cardDef_14, OrderIso.map_inf, N.prop_fld_2318]
  rel_add h h' := by
    rw [cardDef_14, cardDef_14, cardDef_14, N.rel_add (flat.monotone h) (flat.monotone h'),
        ENNReal.add_div]
  rel_map t A B := by rw [cardDef_14, cardDef_14, OrderIso.map_sup, matrix_linear_eq_of_matrix_lem_1364, matrix_linear_eq_of_matrix_lem_894, N.rel_map]

def CoreArithmeticNs3872.power_2 : CoreArithmeticNs3872.{0} ℤ where
  toCoreArithmeticNs3730 := CoreArithmeticNs3730.convexMeasureDef_16 (N.toCoreArithmeticNs170.power_2 n) (cardDef_14 N n) (core_arithmetic_prop_lem_1808 N n)
  strict h := flat.le_iff_le.1 (N.strict (card_iff_lem.1 h))
  complete :=
    { up := fun A mono fin => by
        have core_arithmetic_le_lem_5908 : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (card_iff_lem_6 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) core_arithmetic_le_lem_5908
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_card_iff_lem_2.2 hB
      down := fun A anti fin => by
        have core_arithmetic_le_lem_5908 : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (card_iff_lem_6 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k))
            (flat.monotone.comp_antitone anti) core_arithmetic_le_lem_5908
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_card_iff_lem_2.2 hB }

end CoreArithmeticNs3872

section Equiv
variable (N : ConvexMeasureNs1682.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ConvexMeasureNs1682.core_arithmetic_mem_lem_580 (e : κ ≃ ι) {X : N.toCoreArithmeticNs170.Sub κ} (hX : X ∈ N.L κ) :
    X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (convex_measure_mem_lem_58 e)).2 X hX

theorem ConvexMeasureNs1682.core_arithmetic_eq_lem_22946 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, ConvexMeasureNs1682.core_arithmetic_mem_lem_580 N e X.2⟩).1 =
        (N.shift s κ X).1.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ e) := by
  classical
  exact (N.matrix_fld s _ _ (convex_measure_mem_lem_58 e) X).2

theorem ConvexMeasureNs1682.core_arithmetic_eq_lem_17674 (s : ℝ) {X Y : N.toCoreArithmeticNs170.Sub ι} (h : X = Y) (hX : X ∈ N.L ι)
    (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv

section ConvexMeasureNs1682
variable (N : ConvexMeasureNs1682.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

def coreArithmeticDef_140 (ι : Type) [Fintype ι] : Sublattice ((N.toCoreArithmeticNs170.power_2 n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_iff_lem_506 {ι : Type} [Fintype ι] {A : (N.toCoreArithmeticNs170.power_2 n).Sub ι} :
    A ∈ coreArithmeticDef_140 N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl

def coreArithmeticDef_2788 (ι : Type) [Fintype ι] : coreArithmeticDef_140 N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le

def coreArithmeticDef_2236 (s : ℝ) (ι : Type) [Fintype ι] : coreArithmeticDef_140 N n ι ≃o coreArithmeticDef_140 N n ι :=
  (coreArithmeticDef_2788 N n ι).trans ((N.shift s (ι × n)).trans (coreArithmeticDef_2788 N n ι).symm)

variable {N n}

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_12574 (s : ℝ) {ι : Type} [Fintype ι] (A : coreArithmeticDef_140 N n ι) :
    flat (coreArithmeticDef_2236 N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_10474 (s : ℝ) {ι : Type} [Fintype ι] (A : coreArithmeticDef_140 N n ι) :
    coreArithmeticDef_2788 N n ι (coreArithmeticDef_2236 N n s ι A) = N.shift s (ι × n) (coreArithmeticDef_2788 N n ι A) :=
  (coreArithmeticDef_2788 N n ι).apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_lem_1228 (ι : Type) [Fintype ι] : flat ((coreArithmeticDef_2718 n N.o).pow ι) = N.o.pow (ι × n) :=
  abs_lt_lem_390 N.o

variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_ne_lem_16 (ι : Type) [Fintype ι] : (coreArithmeticDef_2718 n N.o).pow ι ∈ coreArithmeticDef_140 N n ι := by
  rw [core_arithmetic_iff_lem_506, core_arithmetic_mem_lem_1228]
  exact N.matrix_mem_lem_52 _

omit [DecidableEq n] in
theorem core_arithmetic_ne_lem_48 (A : (N.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_140 N n ι) :
    cardDef_14 N.toCoreArithmeticNs3872 n A ((coreArithmeticDef_2718 n N.o).pow ι) ≠ ∞ ∧
        cardDef_14 N.toCoreArithmeticNs3872 n ((coreArithmeticDef_2718 n N.o).pow ι) A ≠ ∞ := by
  rw [cardDef_14, cardDef_14, core_arithmetic_mem_lem_1228, card_iff_lem_6, card_iff_lem_6]
  exact N.fin _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_of_matrix_lem_44 (t : Matrix κ ι ℤ) (A : (N.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_140 N n ι)
    (B : (N.toCoreArithmeticNs170.power_2 n).Sub κ) (hB : B ∈ coreArithmeticDef_140 N n κ) : A ⊓ B.tensorLiouvilleDef_10 t ∈ coreArithmeticDef_140 N n ι := by
  rw [core_arithmetic_iff_lem_506, OrderIso.map_inf, matrix_linear_eq_of_matrix_lem_894]
  exact N.core_arithmetic_prop_of_matrix_lem_134 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_of_matrix_lem_14 (t : Matrix κ ι ℤ) (A : (N.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_140 N n ι)
    (B : (N.toCoreArithmeticNs170.power_2 n).Sub κ) (hB : B ∈ coreArithmeticDef_140 N n κ) : A.map t ⊔ B ∈ coreArithmeticDef_140 N n κ := by
  rw [core_arithmetic_iff_lem_506, OrderIso.map_sup, matrix_linear_eq_of_matrix_lem_1364]
  exact N.matrix_mem_fld _ _ hA _ hB

omit [Nonempty n] in
theorem core_arithmetic_mem_of_matrix_lem_66 [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ coreArithmeticDef_140 N n ι, A.map t ∈ coreArithmeticDef_140 N n κ) ∧ ∀ A ∈ coreArithmeticDef_140 N n ι,
        A.tensorLiouvilleDef_10 s ∈ coreArithmeticDef_140 N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [core_arithmetic_iff_lem_506, matrix_linear_eq_of_matrix_lem_1364]
    exact (N.map_mem' _ _ (core_arithmetic_eq_of_matrix_lem_414 h)).1 _ hA
  · rw [core_arithmetic_iff_lem_506, matrix_linear_eq_of_matrix_lem_894]
    exact (N.map_mem' _ _ (core_arithmetic_eq_of_matrix_lem_414 h)).2 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_mem_lem_440 (A : (N.toCoreArithmeticNs170.power_2 n).Sub ι) (hA : A ∈ coreArithmeticDef_140 N n ι)
    (B : (N.toCoreArithmeticNs170.power_2 n).Sub κ)
    (hB : B ∈ coreArithmeticDef_140 N n κ) : A.convex_measure_eq_lem_4092 B ∈ coreArithmeticDef_140 N n (ι ⊕ κ) := by
  rw [core_arithmetic_iff_lem_506, core_arithmetic_eq_lem_1484]
  exact ConvexMeasureNs1682.core_arithmetic_mem_lem_580 N _ (N.prop_fld_1266 _ hA _ hB)

omit [DecidableEq n] in
theorem core_arithmetic_mem_of_tendsto_lem_6 (A : ℕ → (N.toCoreArithmeticNs170.power_2 n).Sub ι) (B : (N.toCoreArithmeticNs170.power_2 n).Sub ι)
    (hA : ∀ k, A k ∈ coreArithmeticDef_140 N n ι)
    (hB : Tendsto (fun k => cardDef_14 N.toCoreArithmeticNs3872 n (A k) B + cardDef_14 N.toCoreArithmeticNs3872 n B (A k)) atTop (𝓝 0)) :
    B ∈ coreArithmeticDef_140 N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendsto_card_iff_lem_2 (n := n)).1 ?_)
  simpa only [cardDef_14, ENNReal.add_div] using hB

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_9262 (s t : ℝ) (ι : Type) [Fintype ι] (A : coreArithmeticDef_140 N n ι) :
    coreArithmeticDef_2236 N n (s + t) ι A = coreArithmeticDef_2236 N n s ι (coreArithmeticDef_2236 N n t ι A) :=
  (coreArithmeticDef_2788 N n ι).injective <| by rw [core_arithmetic_eq_lem_10474, core_arithmetic_eq_lem_10474, core_arithmetic_eq_lem_10474,
                                                   N.shift_add]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_14752 (s : ℝ) (ι : Type) [Fintype ι] (A B : coreArithmeticDef_140 N n ι) :
    cardDef_14 N.toCoreArithmeticNs3872 n (coreArithmeticDef_2236 N n s ι A).1 (coreArithmeticDef_2236 N n s ι B).1 =
        cardDef_14 N.toCoreArithmeticNs3872 n A.1 B.1 := by
  rw [cardDef_14, cardDef_14, core_arithmetic_eq_lem_12574, core_arithmetic_eq_lem_12574, N.prop_fld_192]

omit [DecidableEq n] in
theorem card_le_lem_890 (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (coreArithmeticDef_2718 n N.o).pow ι ≤ (coreArithmeticDef_2236 N n s ι ⟨_, core_arithmetic_ne_lem_16 N n ι⟩).1 ∧
      cardDef_14 N.toCoreArithmeticNs3872 n (coreArithmeticDef_2236 N n s ι ⟨_, core_arithmetic_ne_lem_16 N n ι⟩).1 ((coreArithmeticDef_2718 n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((coreArithmeticDef_2718 n N.o).pow ι), core_arithmetic_ne_lem_16 N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.matrix_mem_lem_52 (ι × n)⟩).1 :=
          ConvexMeasureNs1682.core_arithmetic_eq_lem_17674 N s (core_arithmetic_mem_lem_1228 ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [core_arithmetic_eq_lem_12574, e, core_arithmetic_mem_lem_1228]
    exact (N.prop_fld_1018 s (ι × n) hs).1
  · rw [cardDef_14, core_arithmetic_eq_lem_12574, e, core_arithmetic_mem_lem_1228, (N.prop_fld_1018 s (ι × n) hs).2, Fintype.card_prod,
        Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right card_ne_zero_lem_52 card_iff_lem_28]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_of_matrix_lem_218 (s : ℝ) (t : Matrix κ ι ℤ) (A : coreArithmeticDef_140 N n ι) (B : coreArithmeticDef_140 N n κ) :
    (coreArithmeticDef_2236 N n s κ ⟨_, core_arithmetic_mem_of_matrix_lem_14 N n t A.1 A.2 B.1 B.2⟩).1 =
      (coreArithmeticDef_2236 N n s ι A).1.map t ⊔ (coreArithmeticDef_2236 N n s κ B).1 := flat.injective <| by
  rw [core_arithmetic_eq_lem_12574]
  refine (ConvexMeasureNs1682.core_arithmetic_eq_lem_17674 N s (by rw [OrderIso.map_sup, matrix_linear_eq_of_matrix_lem_1364]) _
    (N.matrix_mem_fld (submoduleMatrixMatrixDef_6 n t) _ A.2 _ B.2)).trans
    ((N.linear_recurrence_eq_lem_956 s (submoduleMatrixMatrixDef_6 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, matrix_linear_eq_of_matrix_lem_1364, core_arithmetic_eq_lem_12574, core_arithmetic_eq_lem_12574]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_of_matrix_lem_212 (s : ℝ) (t : Matrix κ ι ℤ) (A : coreArithmeticDef_140 N n ι) (B : coreArithmeticDef_140 N n κ) :
    (coreArithmeticDef_2236 N n s ι ⟨_, core_arithmetic_mem_of_matrix_lem_44 N n t A.1 A.2 B.1 B.2⟩).1 =
      (coreArithmeticDef_2236 N n s ι A).1 ⊓ (coreArithmeticDef_2236 N n s κ B).1.tensorLiouvilleDef_10 t := flat.injective <| by
  rw [core_arithmetic_eq_lem_12574]
  refine (ConvexMeasureNs1682.core_arithmetic_eq_lem_17674 N s (by rw [OrderIso.map_inf, matrix_linear_eq_of_matrix_lem_894]) _
    (N.core_arithmetic_prop_of_matrix_lem_134 (submoduleMatrixMatrixDef_6 n t) _ A.2 _ B.2)).trans
    ((N.matrix_fld_4 s (submoduleMatrixMatrixDef_6 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, matrix_linear_eq_of_matrix_lem_894, core_arithmetic_eq_lem_12574, core_arithmetic_eq_lem_12574]

omit [Nonempty n] in
theorem core_arithmetic_eq_of_matrix_lem_226 (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ)
    (h : t * s = 1)
    (A : coreArithmeticDef_140 N n ι) :
    (coreArithmeticDef_2236 N n r κ ⟨_, (core_arithmetic_mem_of_matrix_lem_66 N n t s h).1 A.1 A.2⟩).1 =
        (coreArithmeticDef_2236 N n r ι A).1.map t ∧
      (coreArithmeticDef_2236 N n r κ ⟨_, (core_arithmetic_mem_of_matrix_lem_66 N n t s h).2 A.1 A.2⟩).1 =
          (coreArithmeticDef_2236 N n r ι A).1.tensorLiouvilleDef_10 s := by
  have h' := core_arithmetic_eq_of_matrix_lem_414 (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [core_arithmetic_eq_lem_12574]
    refine (ConvexMeasureNs1682.core_arithmetic_eq_lem_17674 N r (matrix_linear_eq_of_matrix_lem_1364 t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.matrix_fld r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [matrix_linear_eq_of_matrix_lem_1364, core_arithmetic_eq_lem_12574]
  · rw [core_arithmetic_eq_lem_12574]
    refine (ConvexMeasureNs1682.core_arithmetic_eq_lem_17674 N r (matrix_linear_eq_of_matrix_lem_894 s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.matrix_fld r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [matrix_linear_eq_of_matrix_lem_894, core_arithmetic_eq_lem_12574]

omit [DecidableEq n] [Nonempty n] in
theorem core_arithmetic_eq_lem_8014 (r : ℝ) (A : coreArithmeticDef_140 N n ι) (B : coreArithmeticDef_140 N n κ) :
    (coreArithmeticDef_2236 N n r (ι ⊕ κ) ⟨_, core_arithmetic_mem_lem_440 N n A.1 A.2 B.1 B.2⟩).1 =
      (coreArithmeticDef_2236 N n r ι A).1.convex_measure_eq_lem_4092 (coreArithmeticDef_2236 N n r κ B).1 := flat.injective <| by
  rw [core_arithmetic_eq_lem_12574]
  refine (ConvexMeasureNs1682.core_arithmetic_eq_lem_17674 N r (core_arithmetic_eq_lem_1484 A.1 B.1) _
    (ConvexMeasureNs1682.core_arithmetic_mem_lem_580 N _ (N.prop_fld_1266 (flat A.1) A.2 (flat B.1) B.2))).trans
    ((ConvexMeasureNs1682.core_arithmetic_eq_lem_22946 N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.prop_fld_1266 (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.prop_fld_314 r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, core_arithmetic_eq_lem_1484, core_arithmetic_eq_lem_12574, core_arithmetic_eq_lem_12574]

def ConvexMeasureNs1682.power_2 : ConvexMeasureNs1682.{0} ℤ where
  toCoreArithmeticNs3872 := CoreArithmeticNs3872.power_2 N.toCoreArithmeticNs3872 n
  o := coreArithmeticDef_2718 n N.o
  L := coreArithmeticDef_140 N n
  matrix_mem_lem_52 := core_arithmetic_ne_lem_16 N n
  fin := core_arithmetic_ne_lem_48 N n
  core_arithmetic_prop_of_matrix_lem_134 := core_arithmetic_mem_of_matrix_lem_44 N n
  matrix_mem_fld := core_arithmetic_mem_of_matrix_lem_14 N n
  map_mem' := core_arithmetic_mem_of_matrix_lem_66 N n
  prop_fld_1266 := core_arithmetic_mem_lem_440 N n
  closed := core_arithmetic_mem_of_tendsto_lem_6 N n
  shift := coreArithmeticDef_2236 N n
  shift_add := core_arithmetic_eq_lem_9262 N n
  prop_fld_192 := core_arithmetic_eq_lem_14752 N n
  prop_fld_1018 := card_le_lem_890 N n
  linear_recurrence_eq_lem_956 := fun s {_ _} [_] [_] t A B => core_arithmetic_eq_of_matrix_lem_218 N n s t A B
  matrix_fld_4 := fun s {_ _} [_] [_] t A B => core_arithmetic_eq_of_matrix_lem_212 N n s t A B
  matrix_fld := fun r {_ _} [_] [_] [_] t s h A => core_arithmetic_eq_of_matrix_lem_226 N n r t s h A
  prop_fld_314 := fun r {_ _} [_] [_] A B => core_arithmetic_eq_lem_8014 N n r A B

end ConvexMeasureNs1682

end Arithmetic2.AllDegreesForm

end

end
