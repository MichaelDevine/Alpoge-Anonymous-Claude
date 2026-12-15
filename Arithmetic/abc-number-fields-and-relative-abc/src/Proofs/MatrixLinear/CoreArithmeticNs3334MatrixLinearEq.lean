module

public import Proofs.MatrixLinear.CoreArithmeticNs3334CoreArithmeticLe
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEq

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section contNormDef
variable {M : CoreArithmeticNs3872.{0} ℚ} {A B : M.toCoreArithmeticNs170.Sub Unit} (W : CoreArithmeticNs106 M A B) (hBA : B ≤ A)
include hBA

theorem matrix_linear_eq_lem_7890 {S : M.toCoreArithmeticNs170.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    ConvexMeasureNs826.matrixLinearDef_900 (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [ConvexMeasureNs826.matrixLinearDef_900, ← W.prop_fld_1866, W.convex_measure_eq_lem_5094 μ S _ hB hA le_rfl (matrix_linear_le_lem_1692 hBA)]

theorem matrix_linear_eq_lem_12794 (v : μ → ℚ) {U : M.toCoreArithmeticNs170.Sub Unit} (hU : U ≤ A) :
    W.read μ (suppSumDef v U ⊔ pow μ B) = suppSumDef v (W.read Unit (U ⊔ B)) := by
  have h := W.matrix_le_fld_4 (fun i (_ : Unit) => v i) (U ⊔ B) ((matrix_mem_lem_262 B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (matrix_mem_lem_262 A).ge)
  have e : suppSumDef v (U ⊔ B) ⊔ pow μ B = suppSumDef v U ⊔ pow μ B := by
    rw [matrix_le_lem_26, sup_assoc, sup_eq_right.2 (matrix_le_lem_28 v B)]
  exact (congrArg _ e.symm).trans h

theorem matrix_linear_eq_of_matrix_lem_484 (q : Matrix μ ι ℚ) {U : ι → M.toCoreArithmeticNs170.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (det_ne_zero_of_lin_indep_lem q U ⊔ pow μ B) = det_ne_zero_of_lin_indep_lem q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle : ∀ i, suppSumDef (fun m => q m i) (U i) ≤ pow μ A := fun i => (matrix_le_lem_28 _ _).trans (matrix_linear_le_lem_1692 (hU i))
  unfold det_ne_zero_of_lin_indep_lem
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using W.prop_fld_1866 μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.prop_fld_2222 μ _ _ le_sup_right
      (sup_le (hle i) (matrix_linear_le_lem_1692 hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (matrix_linear_le_lem_1692 hBA)), ih,
      matrix_linear_eq_lem_12794 W hBA _ (hU i)]

theorem matrix_linear_eq_of_matrix_lem_872 (p : Matrix κ μ ℚ) {K : κ → M.toCoreArithmeticNs170.Sub Unit} (hB : ∀ k, B ≤ K k) (hA : ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ polynomial_rings_eq_lem_4394 p K) = polynomial_rings_eq_lem_4394 p fun k => W.read Unit (K k) := by
  classical
  have hle : ∀ k, pow μ B ≤ (K k).tensorLiouvilleDef_10 fun _ m => p k m := fun k =>
    submodule_matrix_iff_lem_4.1 ((sum_le_of_matrix_lem_28 _ B).trans ((matrix_mem_lem_262 B).le.trans (hB k)))
  unfold polynomial_rings_eq_lem_4394
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simpa using W.prop_fld_1422 μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.convex_measure_eq_lem_4902 μ _ _
      (le_inf (matrix_linear_le_lem_1692 hBA) (hle k)) inf_le_left (le_inf (matrix_linear_le_lem_1692 hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.matrix_le_fld_6 _ _ ((matrix_mem_lem_262 B).le.trans (hB k)) ((hA k).trans (matrix_mem_lem_262 A).ge))
end contNormDef

def core_arithmetic_eq_of_matrix_lem_476 {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section h_step_hyp_50816
variable {C R : Type} {r : PolynomialRingsNs2058 C R} (ρ : CoreArithmeticNs1212 r) {c₀ : C} {r₀ : R}

theorem matrix_linear_eq_lem_982 (u : C) : r.MatrixStruct16 u u := fun _ _ _ _ => le_rfl
theorem matrix_eq_lem_2444 (τ : R) : r.CoreArithmeticNs898 τ τ := fun _ _ _ _ => le_rfl

theorem matrix_linear_eq_of_matrix_lem_948 [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _ : μ => k₀) = fun _ => ρ.K k₀ from rfl, matrix_eq_lem_2984] at h

theorem core_arithmetic_le_lem_2230 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem abs_le_lem_1646 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem matrix_le_lem_68 {u : C} (h : r.MatrixStruct16 u c₀) (c : ℝ) (k₀ : Tag R) : ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.tensor_liouville_le_lem_50 h c fun _ : Unit => k₀).trans (sup_le_sup_left (abs_le_lem_1646 ρ (fun _ : Unit => k₀) ()) _)

theorem matrix_linear_mem_of_matrix_lem (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ a)).1) : (fun _ => arithmeticAction _ p x k) ∈ (ρ.high a).1 :=
  submodule_iff_lem_6.1 (sum_le_of_matrix_lem_28 p _ ⟨x, matrix_linear_le_of_matrix_lem_52 q (core_arithmetic_le_lem_2230 ρ a) hx, rfl⟩) k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.MatrixStruct16 (a i) c₀) (hb : ∀ k, r.CoreArithmeticNs898 (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem matrix_linear_le_lem_1286 :
    det_ne_zero_of_lin_indep_lem q (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ polynomial_rings_eq_lem_4394 p (ρ.K ∘ core_arithmetic_eq_of_matrix_lem_476 0 b) := fun x hx =>
  core_arithmetic_iff_of_matrix_lem_14.2 fun k => ρ.tensor_liouville_le_lem_54 (hb k) 0 (core_arithmetic_eq_of_matrix_lem_476 0 a)
    ⟨submodule_iff_lem_6.1 (sum_le_of_matrix_lem_28 p _ ⟨x, hx.2, rfl⟩) k, matrix_linear_mem_of_matrix_lem ρ _ q p k hx.1⟩

include hb in
theorem matrix_linear_eq_lem_8010 [DecidableEq μ] :
    r.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 a) (p * q) +
      ρ.M.rel (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 a) ⊓ polynomial_rings_eq_lem_4394 p (ρ.K ∘ core_arithmetic_eq_of_matrix_lem_476 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) q := by
  have h₀ := matrix_linear_le_lem_1286 ρ (a := a) hb q p
  rw [← ρ.rel_eq, show core_arithmetic_eq_of_matrix_lem_476 0 (fun _ : μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← matrix_linear_eq_of_matrix_lem_948 ρ,
    ← ρ.M.prop_fld_2318 (det_ne_zero_of_lin_indep_lem q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.prop_fld_2318]
  congr 1
  refine ρ.M.matrix_linear_le_lem_34 (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

include ha hb in
theorem matrix_linear_eq_lem_8742 :
    (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ polynomial_rings_eq_lem_4394 p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      det_ne_zero_of_lin_indep_lem q (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 a) ⊓ polynomial_rings_eq_lem_4394 p (ρ.K ∘ core_arithmetic_eq_of_matrix_lem_476 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ polynomial_rings_eq_lem_4394 p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    core_arithmetic_iff_of_matrix_lem_14.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (submodule_iff_lem_6.1 (sum_le_of_matrix_lem_28 p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine submodule_iff_lem_212 fun x => and_congr_right fun hx => core_arithmetic_iff_of_matrix_lem_14.trans (Iff.trans (forall_congr' fun k => ?_) core_arithmetic_iff_of_matrix_lem_14.symm)
  have hy := matrix_linear_mem_of_matrix_lem ρ _ q p k hx
  revert hy
  generalize (fun _ : Unit => arithmeticAction _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := submodule_matrix_iff_lem.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.tensor_liouville_le_lem_54 (hb k) 0 (fun o : Option ι => o.elim ⟨c₀, 0⟩ (core_arithmetic_eq_of_matrix_lem_476 0 a)) ⟨hz, ?_⟩)
    have h₁ : ρ.high (core_arithmetic_eq_of_matrix_lem_476 0 a) ≤ ρ.high fun o : Option ι => o.elim ⟨c₀, 0⟩ (core_arithmetic_eq_of_matrix_lem_476 0 a) :=
      Finset.sup_le fun i _ => core_arithmetic_le_lem_2230 ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (core_arithmetic_eq_of_matrix_lem_476 0 a)) (some i)
    have h₂ := core_arithmetic_le_lem_2230 ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (core_arithmetic_eq_of_matrix_lem_476 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β : Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁ : ρ.high (core_arithmetic_eq_of_matrix_lem_476 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.tensor_liouville_le_lem_50 (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := submodule_matrix_iff_lem.1 (h₁ hy)
    refine submodule_matrix_iff_lem.2 ⟨u, ⟨hu, ?_⟩, z, abs_le_lem_1646 ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (abs_le_lem_1646 ρ β false hz)

abbrev ConvexMeasureNs1968 (c₀ : C) (r₀ : R) := CoreArithmeticNs106 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : ConvexMeasureNs1968 ρ c₀ r₀)

def IsAbsExistsPred156 (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def card_eq_lem_12 (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem matrix_linear_eq_lem_2706 : IsAbsExistsPred156 W c₀ = ⊤ := by rw [IsAbsExistsPred156, ← W.prop_fld_1422 Unit, matrix_mem_lem_262]

theorem matrix_linear_eq_lem_248 : card_eq_lem_12 W r₀ = ⊥ := 
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (matrix_mem_lem_262 _).symm)).trans (W.prop_fld_1866 Unit)

include ha hb in
theorem matrix_linear_prop_lem_568 :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q (fun i => IsAbsExistsPred156 W (a i)) ⊓ polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k)) =
      r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) q - r.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 a) (p * q) := by
  classical
  have hU : ∀ i, (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => matrix_le_lem_68 ρ (ha i) 0 _
  have hX := sup_le (matrix_linear_le_of_matrix_lem_52 q hU) (matrix_linear_le_lem_1692 le_sup_right)
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ polynomial_rings_eq_lem_4394 p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    core_arithmetic_iff_of_matrix_lem_14.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (submodule_iff_lem_6.1 (sum_le_of_matrix_lem_28 p _ ⟨x, hx, rfl⟩) k)
  have h₁ := matrix_linear_eq_of_matrix_lem_484 W le_sup_right q hU
  have h₂ := matrix_linear_eq_of_matrix_lem_872 W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := matrix_linear_eq_lem_8010 ρ (a := a) hb q p
  unfold IsAbsExistsPred156 card_eq_lem_12
  erw [← h₁]
  rw [← h₂, ← W.convex_measure_eq_lem_4902 μ _ _ le_sup_right hX (le_inf (matrix_linear_le_lem_1692 le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, matrix_linear_eq_lem_8742 ρ ha hb, matrix_linear_eq_lem_7890 W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.matrix_linear_eq_lem_12718, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]

include ha in
theorem matrix_linear_eq_lem_3426 : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (det_ne_zero_of_lin_indep_lem q fun i => IsAbsExistsPred156 W (a i)) = r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) q := by
  have h := matrix_linear_prop_lem_568 (b := (Empty.elim : Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [matrix_eq_lem_208, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem matrix_eq_lem_1646 [DecidableEq μ] : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (polynomial_rings_eq_lem_4394 p fun k => card_eq_lem_12 W (b k)) =
    r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) (1 : Matrix μ μ ℚ) - r.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) p := by
  have h := matrix_linear_prop_lem_568 (a := fun _ : μ => c₀) (fun _ => matrix_linear_eq_lem_982 c₀) hb 1 p W
  rwa [matrix_linear_eq_lem_2706, matrix_eq_lem_2734, matrix_eq_lem_2984, matrix_linear_le_lem_1510, top_inf_eq, Matrix.mul_one] at h
end h_step_hyp_50816

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
