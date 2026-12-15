module
public import Proofs.ArtinGalois.ArtinGaloisNs1206AbsZmodPred2
public import Proofs.ConvexMeasure.MatrixLinearNs370FlatConvexMeasureFlatPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1098
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrixMatrixDef_250 {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) : Option (Option ι) → ℕ
  | none => q₀
  | some none => q₁
  | some (some z) => q z

instance h_step_hyp_19054 {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) [NeZero q₀] [NeZero q₁] [∀ z, NeZero (q z)]
    (i : Option (Option ι)) : NeZero (matrixMatrixDef_250 q₀ q₁ q i) := by
  rcases i with _ | _ | z <;> simp only [matrixMatrixDef_250] <;> infer_instance

def artinGaloisDef_1592 {ι : Type} (a₀ a₁ : ConvexMeasureNs884 L) (a : ι → ConvexMeasureNs884 L) : Option (Option ι) → ConvexMeasureNs884 L
  | none => a₀
  | some none => a₁
  | some (some z) => a z

def absDef_552 {D ι : Type} {q₀ q₁ : ℕ} {q : ι → ℕ} (X₀ : towerBound → convexMeasureDef_696 D q₀) (X₁ : towerBound → convexMeasureDef_696 D q₁)
    (X : ∀ z, towerBound → convexMeasureDef_696 D (q z)) : ∀ i, towerBound → convexMeasureDef_696 D (matrixMatrixDef_250 q₀ q₁ q i)
  | none => X₀
  | some none => X₁
  | some (some z) => X z

theorem artin_galois_prop_lem_3100 (E : SchemesCurvesNs564 L) {m q : ℕ} {a : ConvexMeasureNs884 L} (h : E.ArtinGaloisNs1154 m a q) :
    ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩

theorem artin_galois_eq_lem_10606 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a₀ a₁ : ConvexMeasureNs884 L)
    (a : ι → ConvexMeasureNs884 L) (q₀ q₁ : ℕ) [NeZero q₀] [NeZero q₁] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X₀ : towerBound → convexMeasureDef_696 E.w.D q₀) (X₁ : towerBound → convexMeasureDef_696 E.w.D q₁) (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z))
    (hF : ∀ i, E.ArtinGaloisNs1154 m (artinGaloisDef_1592 a₀ a₁ a i) (matrixMatrixDef_250 q₀ q₁ q i)) (hU : E.IsArtinGaloisPropPred54 (absDef_552 X₀ X₁ X)) :
    E.ℛ.matrix_linear_exists_lem_470 a₀ q₀ X₀ ⊞₂ E.ℛ.matrix_linear_exists_lem_470 a₁ q₁ X₁ ⊞₂ E.artinGaloisDef_332 a q X =
      E.artinGaloisDef_332 (artinGaloisDef_1592 a₀ a₁ a) (matrixMatrixDef_250 q₀ q₁ q) (absDef_552 X₀ X₁ X) := by
  classical
  have := E.w.artin_galois_eq_lem_1964
  set u : Option (Option ι) → E.w.W.M.F :=
    fun i => E.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_1592 a₀ a₁ a i) (matrixMatrixDef_250 q₀ q₁ q i) (absDef_552 X₀ X₁ X i) with hu
  obtain ⟨h_step_hyp_61630, h_step_hyp_26658⟩ := (convex_measure_iff_lem_316 (E := fun i => absDef_552 X₀ X₁ X i)).1 hU
  have hN : ∀ i, ConvexMeasureConeNs14 (u i) ∧ ConvexMeasureConeNs2 (absDef_552 X₀ X₁ X i) (u i) := fun i =>
    ⟨E.ℛ.coreArithmeticDef_824 _ (artin_galois_prop_lem_3100 E (hF i)) (hF i).2.2.2.2 (h_step_hyp_61630 i),
      E.ℛ.fix _ (artin_galois_prop_lem_3100 E (hF i)) (hF i).2.2.2.2 (h_step_hyp_61630 i)⟩
  let Z : Option (Option ι) → towerBound → (Σ i, convexMeasureDef_696 E.w.D (matrixMatrixDef_250 q₀ q₁ q i)) := fun i ω => ⟨i, absDef_552 X₀ X₁ X i ω⟩
  have hfix : ∀ i, ConvexMeasureConeNs2 (Z i) (u i) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have h_step_hyp_33310 : CombinatoricsGraphNs454 fun i : (Finset.univ : Finset (Option (Option ι))) => absDef_552 X₀ X₁ X i.1 := by
    refine ⟨fun i => h_step_hyp_26658.1 i.1, fun cc => ?_⟩
    have h1 := h_step_hyp_26658.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset (Option (Option ι))), absDef_552 X₀ X₁ X α.1 ω = cc α) =
        fun ω => ∀ i, absDef_552 X₀ X₁ X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => card_abs_prod_le_lem fun ω => absDef_552 X₀ X₁ X α.1 ω = cc α) _ (fun α => rfl)).symm
  have IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 fun i : (Finset.univ : Finset (Option (Option ι))) => Z i :=
    AnalyticZeroFree.core_arithmetic_eq_lem_23552 h_step_hyp_33310 (fun α x => (⟨α.1, x⟩ : Σ i, convexMeasureDef_696 E.w.D (matrixMatrixDef_250 q₀ q₁ q i)))
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : MatrixLinearNs2036.ConvexMeasureFlatNs2 Finset.univ u :=
    MatrixLinearNs2036.convex_measure_eq_lem_4064 IsConvexMeasureExistsPred82 (fun i _ => ⟨(hN i).1, hfix i⟩)
  have h_closed_hyp_32 : (Finset.univ.erase none).erase (some none) =
      (Finset.univ : Finset ι).map ⟨fun z => some (some z), fun x y h => by simpa using h⟩ := by
    ext i
    rcases i with _ | _ | z
    · simp
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq, not_true_eq_false,
        false_and, false_iff, not_exists]
      exact fun x h => Option.some_ne_none x (Option.some.inj h)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq]
      exact ⟨fun _ => ⟨z, rfl⟩, fun _ => ⟨by simp, by simp⟩⟩
  unfold SchemesCurvesNs564.artinGaloisDef_332
  change _ = core_arithmetic_prop_lem_1546 Finset.univ u
  rw [matrix_linear_exists_of_mvpoly_poly_lem_80.convex_measure_eq_lem_3348 (Finset.mem_univ none) (Finset.mem_univ (some none)) (by simp), h_closed_hyp_32,
    (matrix_linear_exists_of_mvpoly_poly_lem_80.mono (Finset.subset_univ _)).map]
  rfl

theorem card_le_of_matrix_lem_2 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] {κ : ℕ} (h : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 1) := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  simp only [Fintype.card_option]
  push_cast
  rw [pow_succ]
  nlinarith

theorem artin_galois_prop_lem_1920 (E : SchemesCurvesNs564 L) {m r e : ℕ} (h : E.SchemesCurvesNs40 m r (E.P ^ e)) (h' : E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4)) :
    E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 2) := by
  have h_le_hyp_814 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h2 : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_hyp_814 (by norm_num))
  have h4 : E.P ^ e * E.Υ ^ 4 ≤ E.P ^ e * E.Υ ^ 4 * E.Υ := Nat.le_mul_of_pos_right _ h_le_hyp_814
  refine ⟨le_trans h.1 (by exact_mod_cast h2), le_trans h.2.1 h2, Or.inl ?_⟩
  rcases h'.2.2 with h5 | h5
  · exact le_trans h3 (le_trans h4 h5)
  · exact h5 ▸ h3

theorem polynomial_rings_eq_lem_36 {N r P : ℕ} [NeZero N] (h : P ^ r ∣ N) (x : ZMod N) :
    ((x.val : ℕ) : ZMod (P ^ r)) = ZMod.castHom h (ZMod (P ^ r)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem artin_galois_prop_lem_640 (E : SchemesCurvesNs564 L) {ι : Type} {r e : ℕ} (core_arithmetic_eq_of_has_deriv_lem_2 : r ≤ e)
    (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (i : Option (Option ι)) (o : towerBound) :
    E.tensor_liouville_le_lem_2 r (absDef_552 (q := fun _ => E.P ^ e) (E.mvpoly_poly_deriv_exists_lem_52 X Y)
        (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
      E.tensor_liouville_le_lem_2 r (absDef_552 (q := fun _ => E.P ^ e) (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o := by
  rcases i with _ | _ | z
  · have core_arithmetic_eq_lem_3242 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2) _
    have has_deriv_eq_lem_62 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2) _
    funext j
    change E.tensor_liouville_le_lem_2 (q := E.P ^ e * E.Υ ^ 2) r (E.mvpoly_poly_deriv_exists_lem_52 X Y) o j =
      E.tensor_liouville_le_lem_2 (q := E.P ^ e * E.Υ ^ 4) r (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) o j
    rw [ArtinGaloisNs1206.zmod_eq_lem_760, ArtinGaloisNs1206.zmod_eq_lem_760]
    simp only [SchemesCurvesNs564.mvpoly_poly_deriv_exists_lem_52, SchemesCurvesNs564.zmodDef_134]
    rw [polynomial_rings_eq_lem_36 core_arithmetic_eq_lem_3242, polynomial_rings_eq_lem_36 has_deriv_eq_lem_62, map_add, map_add, map_natCast, map_natCast, ArtinGaloisNs1206.zmod_eq_lem_760,
      ← polynomial_rings_eq_lem_36 core_arithmetic_eq_lem_3242]
    push_cast
    rw [map_natCast, ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero, add_comm]
  · rfl
  · rfl

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1098

end
