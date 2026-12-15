module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594Part2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsLe318Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
open CoreArithmeticNs170.Sub Closed2 CoreArithmeticNs3282
universe u

structure ConvexMeasureNs1244 (M : ConvexMeasureNs826.{0} ℚ) (T : Closed2) where
  IsPolynomialRingsExistsPred102 : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 S) ∧ T.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 S) = ConvexMeasureNs826.matrixLinearDef_900 S
  convex_measure_eq_lem_4092 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    IsPolynomialRingsExistsPred102 (S.convex_measure_eq_lem_4092 S' : M.Sub (ι ⊕ κ)) = (IsPolynomialRingsExistsPred102 S).convex_measure_eq_lem_4092 (IsPolynomialRingsExistsPred102 S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    IsPolynomialRingsExistsPred102 (S ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t)) = IsPolynomialRingsExistsPred102 S ⊓ (IsPolynomialRingsExistsPred102 S').tensorLiouvilleDef_10 t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (IsPolynomialRingsExistsPred102 S).map t ≤ IsPolynomialRingsExistsPred102 (S.map (matrixMatrixDef_262 ℚ t))

private theorem matrix_linear_eq_of_matrix_lem_596 {ι κ : Type} [Fintype ι] [Fintype κ] {M : ConvexMeasureNs826.{0} ℚ} {c : ℚ} (hc : IsUnit c)
    (t : Matrix κ ι ℚ) (A : M.Sub ι) (B : M.Sub κ) : A.map (c • t) = A.map t ∧ B.tensorLiouvilleDef_10 (c • t) = B.tensorLiouvilleDef_10 t :=
  ⟨Subtype.ext (by simp [matrix_eq_zero_lem_30, Submodule.map_smul, hc.ne_zero]),
    Subtype.ext (by simp [matrix_eq_zero_lem_30, Submodule.comap_smul, hc.ne_zero])⟩

theorem convex_measure_eq_of_matrix_lem_46 (M : ConvexMeasureNs826.{0} ℚ) (hm : M.mass_2 = 1) (T : Closed2) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.ConvexMeasureNs26 (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.artinGaloisDef_56 (T.IsAbsExistsPred10 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => V (a i))) = ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => U (a i))) :
    ∃ b : ConvexMeasureNs1244 M T, ∀ a, b.IsPolynomialRingsExistsPred102 (U a) = V a := by
  obtain ⟨f, hU, hrk, hinf, mvpoly_poly_coeff_eq_lem_106⟩ := MatrixStruct76 gen pure (top.imp fun _ h => h.1) rk
  have hi : ∀ {ι : Type} [Fintype ι] (S S' : M.Sub ι), (f ι (S ⊓ S')).1 = (f ι S).1 ⊓ (f ι S').1 :=
    fun S S' => congrArg Subtype.val (hinf _ S S')
  have mono : ∀ {ι : Type} [Fintype ι] {S S' : M.Sub ι}, S ≤ S' → (f ι S).1 ≤ (f ι
      S').1 := fun h => by
    rw [← inf_eq_left.2 h, hi]; exact inf_le_right
  have hs : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      T.IsAbsExistsPred10 ((f ι S).1.map t) = (f κ (S.map (matrixMatrixDef_262 ℚ t))).1 := fun t S => by rw [mvpoly_poly_coeff_eq_lem_106]; rfl
  have hle : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (matrixMatrixDef_262 ℚ t))).1 := fun t S => hs t S ▸
    (tendsto_le_lem_8 (T.matrix_mem_fld_2 t _ (f _ S).2.1) (core_arithmetic_le_of_matrix_lem_12 t (f _ S).2.2.1)).2.1
  have h_step_hyp_19468 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
      S.map (matrixMatrixDef_262 ℚ t) ≤ S' → (f ι S).1 ≤ (f κ S').1.tensorLiouvilleDef_10 t := fun t S S' h =>
    matrix_iff_lem_18.1 ((hle t S).trans (mono h))
  refine ⟨⟨⟨fun S => (f _ S).1, fun _ _ h => mono h⟩, fun S => ⟨(f _ S).2, hrk _ S⟩, fun S S' => ?_,
    fun t S S' => ?_, fun t S => ?_⟩, hU⟩
  · have hp := (f _ S).2.convex_measure_eq_lem_4092 (f _ S').2
    show (f _ _).1 = ((f _ S).1).convex_measure_eq_lem_4092 (f _ S').1
    refine ConvexMeasureNs26.abs_le_lem_12 (f _ _).2 hp.1 ?_ (by rw [hp.2, hrk, hrk, hrk, ConvexMeasureNs826.convex_measure_eq_lem_204])
    rw [matrix_linear_eq_lem_10700 (f _ S).1]
    refine le_inf (h_step_hyp_19468 _ _ _ ?_) (h_step_hyp_19468 _ _ _ ?_) <;> rw [matrix_linear_eq_lem_5248, matrix_iff_lem_18, matrix_linear_eq_lem_10700]
    exacts [inf_le_left, inf_le_right]
  · have hX := (f _ S).2
    have hY := (f _ S').2
    show (f _ _).1 = (f _ S).1 ⊓ ((f _ S').1).tensorLiouvilleDef_10 t
    refine ConvexMeasureNs26.abs_le_lem_12 (f _ _).2 (hX.convex_measure_prop_of_matrix_lem_4 t hY) (le_inf (mono inf_le_left) (h_step_hyp_19468 _ _ _
        (matrix_iff_lem_18.2 inf_le_right))) ?_
    have e1 := core_arithmetic_eq_of_matrix_lem_718 (hX.convex_measure_prop_of_matrix_lem_4 t hY) t
    rw [inf_assoc, ← CoreArithmeticNs170.Sub.matrix_eq_lem_32, inf_bot_eq, submodule_matrix_eq_lem_14, convex_measure_eq_lem_5830 (T.matrix_mem_fld_2 t _ hX.1)
        (core_arithmetic_le_of_matrix_lem_12 t hX.2.1) hY.1 hY.2.1,
      matrix_le_lem_184 hY, hs, ← hi, hrk] at e1
    have e2 := core_arithmetic_eq_of_matrix_lem_718 hX t
    rw [hs, hrk, hrk] at e2
    have m1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) (S ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t))
    rw [submodule_matrix_eq_lem_14, inf_assoc, ← CoreArithmeticNs170.Sub.matrix_eq_lem_32, inf_bot_eq] at m1
    have log_sum_prod_exists_lem := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S
    rw [hrk]; linarith
  · exact hle t S

namespace ConvexMeasureNs1244
variable {M : ConvexMeasureNs826.{0} ℚ} {T : Closed2} (b : ConvexMeasureNs1244 M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem core_arithmetic_eq_lem_14748 (hm : M.mass_2 = 1) : b.IsPolynomialRingsExistsPred102 (⊤ : M.Sub ι) = T.o.pow ι :=
  ConvexMeasureNs26.abs_le_lem_12 (b.pure ⊤).1 card_eq_zero_lem_52.1 (b.pure ⊤).1.2.1 (by rw [(b.pure ⊤).2, ConvexMeasureNs826.card_eq_lem_38, hm,
      mul_one, card_eq_zero_lem_52.2])
theorem matrix_eq_lem_1346 : b.IsPolynomialRingsExistsPred102 (⊥ : M.Sub ι) = ⊥ :=
  (ConvexMeasureNs26.abs_le_lem_12 convex_measure_eq_zero_lem_876.1 (b.pure ⊥).1 bot_le (by rw [(b.pure ⊥).2, ConvexMeasureNs826.convex_measure_eq_zero_lem_754,
      convex_measure_eq_zero_lem_876.2])).symm
theorem matrix_eq_lem_1782 (S S' : M.Sub ι) : b.IsPolynomialRingsExistsPred102 (S ⊓ S') = b.IsPolynomialRingsExistsPred102 S ⊓ b.IsPolynomialRingsExistsPred102 S' := by
  classical
  simpa [matrix_inj_exists_lem_8] using b.comap (1 : Matrix ι ι ℤ) S S'
theorem convex_measure_eq_lem_2892 (S S' : M.Sub ι) : b.IsPolynomialRingsExistsPred102 (S ⊔ S') = T.IsAbsExistsPred10 (b.IsPolynomialRingsExistsPred102 S ⊔ b.IsPolynomialRingsExistsPred102 S') := by
  have hX := (b.pure S).1
  have hY := (b.pure S').1
  have hC := (T.C ι).sup_mem hX.1 hY.1
  have e := convex_measure_eq_lem_5210 hX.1 hX.2.1 hY.1 hY.2.1
  rw [matrix_le_lem_184 hX, matrix_le_lem_184 hY, matrix_le_lem_184 (hX.convex_measure_prop_lem_8 hY), ← b.matrix_eq_lem_1782, (b.pure (S ⊓ S')).2, (b.pure S).2,
      (b.pure S').2] at e
  refine (ConvexMeasureNs26.abs_le_lem_12 (tendsto_le_lem_8 hC (sup_le hX.2.1 hY.2.1)).1 (b.pure _).1
    (convex_measure_le_lem_1360 hC (b.pure _).1 (sup_le (b.IsPolynomialRingsExistsPred102.mono le_sup_left) (b.IsPolynomialRingsExistsPred102.mono le_sup_right))) ?_).symm
  rw [(b.pure _).2]; linarith [ConvexMeasureNs826.convex_measure_eq_lem_6674 S S']
theorem convex_measure_le_lem_4302 (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.IsPolynomialRingsExistsPred102 S) (T.coreArithmeticDef_804 φ (b.IsPolynomialRingsExistsPred102 S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  have h := (b.pure S).1.convex_measure_le_lem_4302 (b.pure S').1 hφ
  rw [← b.matrix_eq_lem_1782, (b.pure S).2, (b.pure (S ⊓ S')).2] at h
  refine h.trans_eq ?_
  rw [ConvexMeasureNs826.convex_measure_eq_lem_6992, ← ENNReal.ofReal_mul hφ]; rfl
private theorem convex_measure_eq_of_matrix_lem_88 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.IsPolynomialRingsExistsPred102 (S.map (matrixMatrixDef_262 ℚ t)) = T.IsAbsExistsPred10 ((b.IsPolynomialRingsExistsPred102 S).map t) := by
  have hX := (b.pure S).1
  have hC := T.matrix_mem_fld_2 t _ hX.1
  refine (ConvexMeasureNs26.abs_le_lem_12 (tendsto_le_lem_8 hC (core_arithmetic_le_of_matrix_lem_12 t hX.2.1)).1 (b.pure _).1 (convex_measure_le_lem_1360 hC (b.pure _).1
      (b.map t S)) ?_).symm
  have e := core_arithmetic_eq_of_matrix_lem_718 hX t
  have k := b.comap t S ⊥
  rw [b.matrix_eq_lem_1346] at k
  rw [← k, (b.pure S).2, (b.pure _).2] at e
  have m := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ t) S
  rw [(b.pure _).2]; linarith

section ConvexMeasureNs1594
variable {Γ : Type} [Group Γ] (a : CoreArithmeticNs170.ConvexMeasureNs1594 Γ M.toCoreArithmeticNs170) (a' : T.ConvexMeasureNs1594 Γ) (g : Γ)
private theorem convex_measure_eq_lem_6556 (hm : M.mass_2 = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.IsPolynomialRingsExistsPred102 U) = b.IsPolynomialRingsExistsPred102 ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) :
    a'.app g (b.IsPolynomialRingsExistsPred102 S) = b.IsPolynomialRingsExistsPred102 ((a.hom g).app ι S) := by
  have h_step_hyp_43666 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
      b.IsPolynomialRingsExistsPred102 (X.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t)) = T.o.pow ι ⊓ (b.IsPolynomialRingsExistsPred102 X).tensorLiouvilleDef_10 t := fun t X => by
    have := b.comap t ⊤ X; rwa [top_inf_eq, b.core_arithmetic_eq_lem_14748 hm] at this
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [b.matrix_eq_lem_1346, a'.IsWittSubspaceLePred2, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968, b.matrix_eq_lem_1346]
  | @inf ι _ A B _ _ h_step_hyp_39254 h_step_hyp_59888 =>
    rw [b.matrix_eq_lem_1782, a'.convex_measure_prop_lem_8 g (b.pure A).1.1 (b.pure B).1.1, h_step_hyp_39254, h_step_hyp_59888, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, b.matrix_eq_lem_1782]
  | @sup ι _ A B _ _ h_step_hyp_39254 h_step_hyp_59888 =>
    have hX := (b.pure A).1
    have hY := (b.pure B).1
    rw [b.convex_measure_eq_lem_2892, a'.IsAbsExistsPred10 g ((T.C ι).sup_mem hX.1 hY.1) (sup_le hX.2.1 hY.2.1), a'.sup g _
        hX.1 _ hY.1, h_step_hyp_39254, h_step_hyp_59888,
      CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716, b.convex_measure_eq_lem_2892]
  | @map ι κ _ _ t A _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_exists_lem_248 t
    have hX := (b.pure A).1
    rw [(a.hom g).core_arithmetic_eq_lem_4674, (matrix_linear_eq_of_matrix_lem_596 hc _ _ ⊥).1, (matrix_linear_eq_of_matrix_lem_596 hc _ _ ⊥).1, b.convex_measure_eq_of_matrix_lem_88, b.convex_measure_eq_of_matrix_lem_88,
      a'.IsAbsExistsPred10 g (T.matrix_mem_fld_2 _ _ hX.1) (core_arithmetic_le_of_matrix_lem_12 _ hX.2.1), a'.map g _ _ hX.1, ih]
  | @comap ι κ _ _ t B _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := matrix_exists_lem_248 t
    rw [(a.hom g).matrix_fld_26, (matrix_linear_eq_of_matrix_lem_596 hc _ ⊥ _).2, (matrix_linear_eq_of_matrix_lem_596 hc _ ⊥ _).2, h_step_hyp_43666, h_step_hyp_43666,
      a'.convex_measure_prop_of_matrix_lem_4 g _ _ convex_measure_le_lem_3976 _ (b.pure B).1.1, a'.o, ih]
end ConvexMeasureNs1594

theorem convex_measure_prop_lem_1384 (hm : M.mass_2 = 1) {Γ : Type} [Group Γ] (a : CoreArithmeticNs170.ConvexMeasureNs1594 Γ M.toCoreArithmeticNs170)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((a.hom g).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S) (a' : T.ConvexMeasureNs1594 Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.IsPolynomialRingsExistsPred102 U) = b.IsPolynomialRingsExistsPred102 ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.IsPolynomialRingsExistsPred102 S) = b.IsPolynomialRingsExistsPred102 ((a.hom g).app ι S) := by
  let P := fun F : M.Sub ι → T.Sub ι => (∀ S, F S ∈ T.C ι) ∧
    ∀ S S' (φ : ℕ), T.rel (F S) (T.coreArithmeticDef_804 φ (F S')) ≤ ENNReal.ofReal φ * M.rel S S'
  have key : ∀ F G, P F → P G → (∀ B, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι B → F B = G B) → ∀ S, F S ≤ G S := by
    rintro F G ⟨hF, lF⟩ ⟨hG, prop_fld_1360⟩ e S
    refine convex_measure_le_lem_3230 (hF S) (hG S) fun φ => T.strict (le_antisymm (ENNReal.le_of_forall_pos_le_add
        fun ε hε _ => ?_) bot_le)
    obtain ⟨δ, prop_fld_1244, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ φ * δ ≤ ε := ⟨ε / (φ + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [ε.coe_nonneg]⟩
    obtain ⟨B, hB, hd⟩ := (gen ι ▸ Set.mem_univ S : S ∈ M.ConvexMeasureGenNs 𝒰 ι) δ prop_fld_1244
    have w : T.rel (T.coreArithmeticDef_804 φ (G B)) (T.coreArithmeticDef_804 φ (G S)) ≤ T.rel (G B) (T.coreArithmeticDef_804 φ (G S)) := by
      simpa [Closed2.coreArithmeticDef_804, sup_assoc] using CoreArithmeticNs3730.convex_measure_le_lem_2880 _ (G B) (T.coreArithmeticDef_804 φ (G S)) (T.tensorPower φ
          (T.o.pow ι))
    calc T.rel (F S) (T.coreArithmeticDef_804 φ (G S)) ≤ T.rel (F S) (T.coreArithmeticDef_804 φ (G B)) + T.rel (T.coreArithmeticDef_804 φ (G B)) (T.coreArithmeticDef_804 φ
        (G S)) :=
          CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
      _ ≤ ENNReal.ofReal φ * M.rel S B + ENNReal.ofReal φ * M.rel B S :=
          add_le_add (e B hB ▸ lF S B φ) (w.trans (prop_fld_1360 B S φ))
      _ ≤ 0 + ε := by
          rw [← mul_add, ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs826.convex_measure_eq_lem_6992, ← ENNReal.ofReal_add
            (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _), ← ConvexMeasureNs2062.convex_measure_le_lem_906,
            ← ENNReal.ofReal_mul (by positivity), zero_add, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hd.le (by positivity)).trans hδ)
  have polynomial_rings_eq_lem_4284 : P fun S => a'.app g (b.IsPolynomialRingsExistsPred102 S) := ⟨fun S => a'.mem g _ (b.pure S).1.1, fun S S' φ => by
    dsimp only
    have hw := (T.C ι).sup_mem (b.pure S').1.1 (T.submodule_lt_lem_10 φ _ convex_measure_le_lem_3976)
    rw [Closed2.coreArithmeticDef_804, ← a'.convex_measure_mem_lem_80 g φ, ← a'.sup g _ (b.pure S').1.1 _ (T.submodule_lt_lem_10 _ _ convex_measure_le_lem_3976), a'.rel g
        _ (b.pure S).1.1 _ hw]
    exact b.convex_measure_le_lem_4302 S S' (Nat.cast_nonneg φ)⟩
  have mvpoly_poly_eq_lem_222 : P fun S => b.IsPolynomialRingsExistsPred102 ((a.hom g).app ι S) := ⟨fun S => (b.pure _).1.1, fun S S' φ =>
    (b.convex_measure_le_lem_4302 _ _ (Nat.cast_nonneg φ)).trans_eq (by rw [ConvexMeasureNs826.ConvexMeasureNs748.rel (ha g)])⟩
  have e := fun B (hB : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι B) => convex_measure_eq_lem_6556 b a a' g hm (h g) hB
  exact le_antisymm (key _ _ polynomial_rings_eq_lem_4284 mvpoly_poly_eq_lem_222 e S) (key _ _ mvpoly_poly_eq_lem_222 polynomial_rings_eq_lem_4284 (fun B hB => (e B hB).symm) S)
end ConvexMeasureNs1244

end PlacedTensorLiouville
