module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.CoreArithmeticNs464ArtinGaloisNs2078Part2

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464

def coreArithmeticDef_2538 (M : CoreArithmeticNs3872.{0} ℚ) : CoreArithmeticNs3936 (M.toCoreArithmeticNs170.Sub Unit) where
  rel := M.rel
  of_le := M.convex_measure_eq_zero_lem_766
  inf := M.prop_fld_2318
  sup A B := by simpa only [CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

private theorem matrix_eq_lem_2442 : (Matrix.of fun _ _ => (1 : ℚ) : Matrix Unit Unit ℚ) = 1 := by
  ext; simp

private theorem matrix_eq_lem_2192 {ι : Type} [Fintype ι] {M : CoreArithmeticNs170.{0} ℚ} (U : ι → M.Sub Unit) :
    det_ne_zero_of_lin_indep_lem (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) U = univ.sup U := by
  simp only [det_ne_zero_of_lin_indep_lem, CoreArithmeticNs170.Sub.suppSumDef, Matrix.of_apply, matrix_eq_lem_2442, CoreArithmeticNs170.Sub.matrix_eq_lem]

private theorem matrix_eq_lem_882 {κ : Type} [Fintype κ] {M : CoreArithmeticNs170.{0} ℚ} (K : κ → M.Sub Unit) :
    polynomial_rings_eq_lem_4394 (Matrix.of fun _ (_ : Unit) => (1 : ℚ)) K = univ.inf K :=
  Finset.inf_congr rfl fun k _ =>
    (congrArg (fun t : Matrix Unit Unit ℚ => (K k).tensorLiouvilleDef_10 t) matrix_eq_lem_2442).trans (CoreArithmeticNs170.Sub.matrix_eq_lem_2506 _)

section IsCombinatoricsGraphIffPred16
variable {C R : Type} [Preorder C] [Preorder R] {r r' : CoreArithmeticNs760 C R} {ι κ inf_place_fld_8 : Type}
  [Fintype ι] [Fintype κ] [Fintype inf_place_fld_8]

private theorem core_arithmetic_eq_lem_13462 (ρ : CoreArithmeticNs1212 r) (u : C) : ρ.high (fun _ : Unit => u) = ρ.U u := by
  simp [CoreArithmeticNs1212.high]

private theorem matrix_eq_lem_2284 (ρ : CoreArithmeticNs1212 r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [CoreArithmeticNs1212.low]

theorem core_arithmetic_prop_lem_478 (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r') (b₀ : inf_place_fld_8 → R) (a : ι → C) (b : κ → R) :
    ρ.CoreArithmeticNs262 ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := CoreArithmeticNs1212.CoreArithmeticNs262.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b
    (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) (Matrix.of fun _ (_ : Unit) => (1 : ℚ))
    (1 : Matrix Unit Unit ℚ)
  simp only [matrix_eq_lem_2192, matrix_eq_lem_882, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_mem_lem_262] at h
  exact h

theorem core_arithmetic_prop_lem_1072 (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r') (b₀ : inf_place_fld_8 → R) (u : C) :
    ρ.CoreArithmeticNs262 ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [core_arithmetic_eq_lem_13462, CoreArithmeticNs1212.low] using
    core_arithmetic_prop_lem_478 ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem core_arithmetic_prop_lem_3128 (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r') (b₀ : inf_place_fld_8 → R) (a : ι → C) (k : R) :
    ρ.CoreArithmeticNs262 ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa only [matrix_eq_lem_2284] using core_arithmetic_prop_lem_478 ρ ρ' b₀ a (fun _ : Unit => k)

theorem core_arithmetic_eq_lem_12654 (ρ : CoreArithmeticNs1212 r) (u : C) (a : ι → C) :
    ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a := by
  simp [CoreArithmeticNs1212.high, univ_option, Finset.insertNone, Function.comp_def]

theorem core_arithmetic_eq_lem_1420 (ρ : CoreArithmeticNs1212 r) (k : R) (b : κ → R) :
    ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b := by
  simp [CoreArithmeticNs1212.low, univ_option, Finset.insertNone, Function.comp_def]

theorem core_arithmetic_eq_lem_2834 (ρ : CoreArithmeticNs1212 r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [CoreArithmeticNs1212.high, Finset.univ_fin2]

theorem core_arithmetic_le_lem_6192 (ρ : CoreArithmeticNs1212 r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [CoreArithmeticNs1212.low, Finset.univ_fin2]

theorem core_arithmetic_le_lem_5452 (r : CoreArithmeticNs760 C R) (b : κ → R) (a : ι → C) : 0 ≤ r.IsCardExistsPred b a :=
  NNReal.coe_nonneg _

theorem core_arithmetic_eq_lem_11042 (ρ : CoreArithmeticNs1212 r) (b : κ → R) (a : ι → C) (i : ι) :
    r.IsCardExistsPred b (fun o : Option ι => o.elim (a i) a) = r.IsCardExistsPred b a := by
  have hi : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (Finset.mem_univ i)
  have h := ρ.tensor_liouville_eq_lem_50 (fun o : Option ι => o.elim (a i) a) b
  rw [core_arithmetic_eq_lem_12654, sup_eq_right.2 hi, ρ.tensor_liouville_eq_lem_50] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (core_arithmetic_le_lem_5452 _ _ _) (core_arithmetic_le_lem_5452 _ _ _)).1 h).symm

theorem core_arithmetic_eq_lem_17484 (ρ : CoreArithmeticNs1212 r) (b : κ → R) (a : ι → C) (k : κ) :
    r.IsCardExistsPred (fun o : Option κ => o.elim (b k) b) a = r.IsCardExistsPred b a := by
  have hk : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (Finset.mem_univ k)
  have h := ρ.tensor_liouville_eq_lem_50 a (fun o : Option κ => o.elim (b k) b)
  rw [core_arithmetic_eq_lem_1420, inf_eq_right.2 hk, ρ.tensor_liouville_eq_lem_50] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (core_arithmetic_le_lem_5452 _ _ _) (core_arithmetic_le_lem_5452 _ _ _)).1 h).symm

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r')
include hN

theorem core_arithmetic_eq_lem_10690 (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have key {r₀ : CoreArithmeticNs760 C R} (σ : CoreArithmeticNs1212 r₀) :
      σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b)) (σ.U u ⊔ σ.K k) =
        σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b))
          (σ.U u ⊔ σ.low b ⊔ (σ.high ![u₀, u] ⊓ σ.K k ⊔ σ.low b)) :=
    (coreArithmeticDef_2538 σ.M).core_arithmetic_eq_lem_10864
      (by rw [core_arithmetic_eq_lem_2834]; exact inf_le_left.trans (sup_le_sup_right le_sup_left _))
      (by rw [core_arithmetic_eq_lem_2834]; exact le_sup_right)
      ((Finset.inf_le (f := σ.K ∘ b) (Finset.mem_univ i)).trans (σ.mono_fld_2 hi))
  rw [key ρ', key ρ, CoreArithmeticNs1212.CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 hN ((core_arithmetic_prop_lem_1072 ρ ρ' b u₀).inf (core_arithmetic_prop_lem_1072 ρ ρ' b u₁))
    ((core_arithmetic_prop_lem_1072 ρ ρ' b u).sup (core_arithmetic_prop_lem_3128 ρ ρ' b ![u₀, u] k)), ENNReal.coe_one, one_mul]

theorem core_arithmetic_eq_lem_16438 (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  have key {r₀ : CoreArithmeticNs760 C R} (σ : CoreArithmeticNs1212 r₀) :
      σ.M.rel (σ.K k ⊓ σ.U u) (σ.K k₀ ⊓ σ.high a ⊔ σ.K k₁ ⊓ σ.high a) =
        σ.M.rel (σ.high (fun _ : Unit => u) ⊓ σ.K k ⊔ σ.low fun _ : Unit => k₀)
          (σ.high a ⊓ σ.K k₀ ⊔ σ.low (fun _ : Unit => k₀) ⊔
            (σ.high a ⊓ σ.K k₁ ⊔ σ.low fun _ : Unit => k₀)) := by
    rw [core_arithmetic_eq_lem_13462, matrix_eq_lem_2284, inf_comm (σ.U u), inf_comm (σ.high a), inf_comm (σ.high a),
      ← sup_sup_distrib_right]
    exact (coreArithmeticDef_2538 σ.M).core_arithmetic_eq_lem_7098 (S := σ.high a)
      (inf_le_right.trans
        ((σ.mono_fld_14 hi).trans (Finset.le_sup (f := σ.U ∘ a) (Finset.mem_univ i))))
      (sup_le inf_le_right inf_le_right) le_sup_left
  rw [key ρ', key ρ, CoreArithmeticNs1212.CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 hN (core_arithmetic_prop_lem_3128 ρ ρ' _ _ k)
    ((core_arithmetic_prop_lem_3128 ρ ρ' _ a k₀).sup (core_arithmetic_prop_lem_3128 ρ ρ' _ a k₁)), ENNReal.coe_one, one_mul]
end IsCombinatoricsGraphIffPred16

def coreArithmeticDef_2382 (C : Type) (c : ℝ) : Tag C →o Tag C :=
  ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem matrix_eq_lem_628 {C : Type} (c : ℝ) (t : Tag C) : (t.up c).mvpoly_poly_eq_lem_14 = t.mvpoly_poly_eq_lem_14.up (-c) :=
  Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : PolynomialRingsNs2058 C R} (h : r.HasHasseSchmidtDerivationKernel) (ρ : CoreArithmeticNs1212 r) {ι κ : Type} [Fintype ι]
  [Fintype κ]
include h

theorem core_arithmetic_eq_of_matrix_lem_878 (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (coreArithmeticDef_2382 C c) (coreArithmeticDef_2382 R c)).N b a m = 1 * r.N b a m := by
  show r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m = 1 * r.N b a m
  rw [one_mul]
  apply NNReal.eq
  rw [h.row, h.col, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem exp_eq_lem_4 (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) =
      .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.tensor_liouville_eq_lem_50, ρ.tensor_liouville_eq_lem_50, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.col b a _ c)

theorem exp_eq_lem_70 (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) =
      .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.tensor_liouville_eq_lem_50, ρ.tensor_liouville_eq_lem_50, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row b a _ c)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464
