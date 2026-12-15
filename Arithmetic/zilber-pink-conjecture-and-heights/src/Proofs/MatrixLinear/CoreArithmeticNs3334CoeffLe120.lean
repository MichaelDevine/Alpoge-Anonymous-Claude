module

public import Proofs.MatrixLinear.CoreArithmeticNs3334CoreArithmeticLePart2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEqPart2

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype κ] in
private theorem coeff_le_lem_120 {M : CoreArithmeticNs170.{0} ℚ} {X : M.Sub Unit} {x : μ → M.W} (hx : x ∈ (pow μ X).1)
    (p : Matrix κ μ ℚ) (k : κ) : (fun _ => arithmeticAction _ p x k) ∈ X.1 :=
  convex_measure_iff_lem.1 ((sum_le_of_matrix_lem_28 (Matrix.of fun (_ : Unit) m => p k m) X).trans (matrix_mem_lem_262 X).le)
    (polynomial_rings_iff_lem_6.2 ⟨x, hx, funext fun _ => by simp [matrix_sum_iff_lem_12]⟩)

private theorem matrix_linear_le_of_matrix_lem_90 {M : CoreArithmeticNs170.{0} ℚ} (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit)
    (X : M.Sub Unit) : pow μ X ≤ polynomial_rings_eq_lem_4394 p fun k => K k ⊔ X :=
  convex_measure_iff_lem.2 fun _ hx => core_arithmetic_iff_of_matrix_lem_14.2 fun k => convex_measure_iff_lem.1 le_sup_right (coeff_le_lem_120 hx p k)

section contNormDef
variable {M : CoreArithmeticNs3872.{0} ℚ} {A B : M.toCoreArithmeticNs170.Sub Unit} (W : CoreArithmeticNs106 M A B) (hBA : B ≤ A)
include hBA

theorem matrix_linear_eq_lem_7890 {S : M.toCoreArithmeticNs170.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    ConvexMeasureNs826.matrixLinearDef_900 (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [ConvexMeasureNs826.matrixLinearDef_900, ← W.prop_fld_1866 μ, W.convex_measure_eq_lem_5094 μ _ _ hB hA le_rfl (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hBA)]

theorem matrix_linear_eq_of_matrix_lem_484 (q : Matrix μ ι ℚ) {U : ι → M.toCoreArithmeticNs170.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (det_ne_zero_of_lin_indep_lem q U ⊔ pow μ B) = det_ne_zero_of_lin_indep_lem q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hV i : U i ⊔ B ≤ A := sup_le (hU i) hBA
  have hc (i : ι) : suppSumDef (fun m => q m i) (U i ⊔ B) ⊔ pow μ B ≤ pow μ A :=
    sup_le ((matrix_le_lem_28 _ _).trans (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 (hV i))) (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hBA)
  have key (s : Finset ι) :
      W.read μ ((s.sup fun i => suppSumDef (fun m => q m i) (U i ⊔ B)) ⊔ pow μ B) =
      s.sup fun i => suppSumDef (fun m => q m i) (W.read Unit (U i ⊔ B)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, bot_sup_eq]; exact W.prop_fld_1866 μ
    | insert j s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.prop_fld_2222 μ _ _ le_sup_right
        (hc j) le_sup_right (sup_le (Finset.sup_le fun i _ => le_sup_left.trans (hc i))
        (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hBA)), ih]
      exact congrArg (· ⊔ _) (W.matrix_le_fld_4 _ (U j ⊔ B) ((matrix_mem_lem_262 B).trans_le le_sup_right)
        ((hV j).trans_eq (matrix_mem_lem_262 A).symm))
  refine Eq.trans (congrArg _ (le_antisymm (sup_le_sup_right (matrix_linear_le_of_matrix_lem_88 fun i => ?_) _)
    (sup_le (matrix_linear_le_of_matrix_lem_88 fun i => ?_) le_sup_right))) (key univ)
  · exact (abs_le_lem_1920 _ le_sup_left).trans (core_arithmetic_le_of_matrix_lem_44 q (fun i => U i ⊔ B) i)
  · rw [matrix_le_lem_26]
    exact sup_le ((core_arithmetic_le_of_matrix_lem_44 q U i).trans le_sup_left) ((matrix_le_lem_28 _ _).trans le_sup_right)

theorem matrix_linear_eq_of_matrix_lem_872 (p : Matrix κ μ ℚ) {K : κ → M.toCoreArithmeticNs170.Sub Unit} (hB : ∀ k, B ≤ K k)
    (hA : ∀ k, K k ≤ A) : W.read μ (pow μ A ⊓ polynomial_rings_eq_lem_4394 p K) = polynomial_rings_eq_lem_4394 p fun k => W.read Unit (K k) := by
  classical
  have h_norm_hyp_136 := CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 (ι := μ) hBA
  have hr k : pow μ B ≤ (K k).tensorLiouvilleDef_10 fun _ m => p k m :=
    submodule_matrix_iff_lem_4.1 ((sum_le_of_matrix_lem_28 _ B).trans ((matrix_mem_lem_262 B).trans_le (hB k)))
  suffices ∀ s : Finset κ, W.read μ (pow μ A ⊓ s.inf fun k => (K k).tensorLiouvilleDef_10 fun _ m => p k m) =
      s.inf fun k => (W.read Unit (K k)).tensorLiouvilleDef_10 fun _ m => p k m from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, inf_top_eq]; exact W.prop_fld_1422 μ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.convex_measure_eq_lem_4902 μ _ _
      (le_inf h_norm_hyp_136 (hr j)) inf_le_left (le_inf h_norm_hyp_136 (Finset.le_inf fun k _ => hr k)) inf_le_left,
      ih, W.matrix_le_fld_6 (fun _ m => p j m) (K j) ((matrix_mem_lem_262 B).trans_le (hB j))
        ((hA j).trans_eq (matrix_mem_lem_262 A).symm)]
end contNormDef

def core_arithmetic_eq_of_matrix_lem_476 {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section h_step_hyp_50816
variable {C R : Type} {r : PolynomialRingsNs2058 C R} (ρ : CoreArithmeticNs1212 r) {c₀ : C} {r₀ : R}

theorem matrix_linear_eq_lem_982 (u : C) : r.MatrixStruct16 u u := fun _ _ _ _ => le_rfl
theorem matrix_eq_lem_2444 (τ : R) : r.CoreArithmeticNs898 τ τ := fun _ _ _ _ => le_rfl

theorem matrix_linear_eq_of_matrix_lem_948 [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rw [Matrix.one_mul] at h
  rw [← matrix_eq_lem_2984]
  exact h

theorem core_arithmetic_le_lem_2230 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem abs_le_lem_1646 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem matrix_le_lem_68 {u : C} (h : r.MatrixStruct16 u c₀) (c : ℝ) (k₀ : Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.tensor_liouville_le_lem_50 h c fun _ : Unit => k₀).trans (sup_le_sup_left (abs_le_lem_1646 ρ _ ()) _)

theorem matrix_linear_mem_of_matrix_lem (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ a)).1) : (fun _ => arithmeticAction _ p x k) ∈ (ρ.high a).1 :=
  coeff_le_lem_120 (convex_measure_iff_lem.1 (matrix_linear_le_of_matrix_lem_52 q (core_arithmetic_le_lem_2230 ρ a)) hx) p k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.MatrixStruct16 (a i) c₀) (hb : ∀ k, r.CoreArithmeticNs898 (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem matrix_linear_le_lem_1286 :
    det_ne_zero_of_lin_indep_lem q (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ polynomial_rings_eq_lem_4394 p (ρ.K ∘ core_arithmetic_eq_of_matrix_lem_476 0 b) :=
  convex_measure_iff_lem.2 fun _ hx => core_arithmetic_iff_of_matrix_lem_14.2 fun k => convex_measure_iff_lem.1 (ρ.tensor_liouville_le_lem_54 (hb k) 0 (core_arithmetic_eq_of_matrix_lem_476 0 a))
    ⟨coeff_le_lem_120 hx.2 p k, matrix_linear_mem_of_matrix_lem ρ _ q p k hx.1⟩

include hb in
theorem matrix_linear_eq_lem_8010 [DecidableEq μ] :
    r.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 a) (p * q) +
      ρ.M.rel (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 a) ⊓ polynomial_rings_eq_lem_4394 p (ρ.K ∘ core_arithmetic_eq_of_matrix_lem_476 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) q := by
  have h := ρ.M.rel_add (le_inf inf_le_left (matrix_linear_le_lem_1286 ρ (a := a) hb q p)) inf_le_left
  rw [ρ.M.prop_fld_2318, ρ.M.prop_fld_2318, matrix_linear_eq_of_matrix_lem_948 ρ, ρ.rel_eq,
    ρ.M.matrix_linear_le_lem_34 (B' := pow μ (ρ.K ⟨r₀, 0⟩)) (inf_congr_left
    (inf_le_inf_right _ inf_le_left) (inf_le_right.trans inf_le_right))] at h
  exact h.symm

include ha hb in
theorem matrix_linear_eq_lem_8742 :
    (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓
        polynomial_rings_eq_lem_4394 p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      det_ne_zero_of_lin_indep_lem q (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 a) ⊓ polynomial_rings_eq_lem_4394 p (ρ.K ∘ core_arithmetic_eq_of_matrix_lem_476 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  rw [sup_comm, sup_inf_assoc_of_le _ (matrix_linear_le_of_matrix_lem_90 p _ _), sup_comm]
  congr 1
  refine le_antisymm (le_inf inf_le_left (convex_measure_iff_lem.2 fun x hx => core_arithmetic_iff_of_matrix_lem_14.2 fun k => ?_))
    (le_inf inf_le_left (convex_measure_iff_lem.2 fun x hx => core_arithmetic_iff_of_matrix_lem_14.2 fun k => ?_))
  · let a' : Option ι → Tag C := fun o => o.elim ⟨c₀, 0⟩ (core_arithmetic_eq_of_matrix_lem_476 0 a)
    have hk := core_arithmetic_iff_of_matrix_lem_14.1 hx.2 k
    rw [matrix_linear_eq_lem_200] at hk
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hk
    have hz' : z ∈ (ρ.high a').1 := by
      rw [← add_sub_cancel_left u z, e]
      exact sub_mem (convex_measure_iff_lem.1 (Finset.sup_le fun i _ => core_arithmetic_le_lem_2230 ρ a' (some i) :
        ρ.high (core_arithmetic_eq_of_matrix_lem_476 0 a) ≤ _) (matrix_linear_mem_of_matrix_lem ρ _ q p k hx.1)) (convex_measure_iff_lem.1 (core_arithmetic_le_lem_2230 ρ a' none) hu.1)
    rw [← e]
    exact add_mem hu.2 (convex_measure_iff_lem.1 (ρ.tensor_liouville_le_lem_54 (hb k) 0 a') ⟨hz, hz'⟩)
  · let b' : Bool → Tag R := fun t => cond t ⟨b k, 0⟩ ⟨r₀, 0⟩
    have hy := convex_measure_iff_lem.1 (Finset.sup_le fun i _ => ρ.tensor_liouville_le_lem_50 (ha i) 0 b' :
      ρ.high (core_arithmetic_eq_of_matrix_lem_476 0 a) ≤ _) (matrix_linear_mem_of_matrix_lem ρ _ q p k hx.1)
    rw [matrix_linear_eq_lem_200] at hy
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hy
    rw [matrix_linear_eq_lem_200, ← e]
    refine Submodule.add_mem_sup ⟨hu, ?_⟩ (convex_measure_iff_lem.1 (abs_le_lem_1646 ρ b' false) hz)
    rw [← add_sub_cancel_right u z, e]
    exact sub_mem (core_arithmetic_iff_of_matrix_lem_14.1 hx.2 k) (convex_measure_iff_lem.1 (abs_le_lem_1646 ρ b' true) hz)

abbrev ConvexMeasureNs1968 (c₀ : C) (r₀ : R) := CoreArithmeticNs106 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : ConvexMeasureNs1968 ρ c₀ r₀)

def IsAbsExistsPred156 (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def card_eq_lem_12 (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem matrix_linear_eq_lem_2706 : IsAbsExistsPred156 W c₀ = ⊤ := by rw [IsAbsExistsPred156, ← W.prop_fld_1422 Unit, matrix_mem_lem_262]

theorem matrix_linear_eq_lem_248 : card_eq_lem_12 W r₀ = ⊥ := by
  rw [card_eq_lem_12, sup_eq_right.2 (inf_le_right (a := ρ.U ⟨c₀, 0⟩)), ← W.prop_fld_1866 Unit, matrix_mem_lem_262]

include ha hb in
theorem matrix_linear_prop_lem_568 :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q (fun i => IsAbsExistsPred156 W (a i)) ⊓ polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k)) =
      r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) q - r.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 a) (p * q) := by
  classical
  have hU i : (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := matrix_le_lem_68 ρ (ha i) 0 _
  have hP := CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 (ι := μ) (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ ρ.U ⟨c₀, 0⟩ ⊔ _)
  have hC := sup_le (matrix_linear_le_of_matrix_lem_52 q hU) hP
  have e := matrix_linear_eq_lem_8010 ρ (a := a) hb q p
  have coeff_ne_zero_of_val_lem := ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans_eq e)
  rw [show (det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i)) = _ from (matrix_linear_eq_of_matrix_lem_484 W le_sup_right q hU).symm,
    show (polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k)) = _ from (matrix_linear_eq_of_matrix_lem_872 W le_sup_right p (K := fun k =>
      ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (fun _ => le_sup_right)
      fun _ => sup_le_sup_right inf_le_left _).symm,
    ← W.convex_measure_eq_lem_4902 μ _ _ le_sup_right hC (le_inf hP (matrix_linear_le_of_matrix_lem_90 p _ _)) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hC, matrix_linear_eq_lem_8742 ρ ha hb q p,
    matrix_linear_eq_lem_7890 W le_sup_right le_sup_right (sup_le (inf_le_left.trans (matrix_linear_le_of_matrix_lem_52 q hU)) hP),
    ρ.M.matrix_linear_eq_lem_12718]
  have h := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.coe_ne_top coeff_ne_zero_of_val_lem, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  linarith

include ha in
theorem matrix_linear_eq_lem_3426 :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i)) = r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) q := by
  have h := matrix_linear_prop_lem_568 (b := Empty.elim) (hb := fun k => k.elim) (p := 0) (W := W) ha q
  rwa [matrix_eq_lem_208, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem matrix_eq_lem_1646 [DecidableEq μ] : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k)) =
    r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) (1 : Matrix μ μ ℚ) -
      r.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) p := by
  have h := matrix_linear_prop_lem_568 (a := fun _ : μ => c₀) (ha := fun _ => matrix_linear_eq_lem_982 c₀) (hb := hb)
    (q := 1) (p := p) (W := W)
  rwa [matrix_linear_eq_lem_2706, matrix_eq_lem_2734, matrix_eq_lem_2984, CoreArithmeticNs3334.matrix_linear_le_lem_1510, top_inf_eq, Matrix.mul_one] at h
end h_step_hyp_50816

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
