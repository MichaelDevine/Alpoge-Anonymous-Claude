module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEq
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.CoreArithmeticNs464ArtinGaloisNs2078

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

section IsCombinatoricsGraphIffPred16
variable {C R : Type} [Preorder C] [Preorder R] {r r' : CoreArithmeticNs760 C R} {ι κ inf_place_fld_8 : Type}
  [Fintype ι] [Fintype κ] [Fintype inf_place_fld_8]

theorem matrix_eq_lem_2192 {M : CoreArithmeticNs170.{0} ℚ} (U : ι → M.Sub Unit) : det_ne_zero_of_lin_indep_lem (fun _ _ => 1) U = univ.sup U := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun i => (congrArg (CoreArithmeticNs170.Sub.map · (U i)) e).trans (CoreArithmeticNs170.Sub.matrix_eq_lem _))

theorem matrix_eq_lem_882 {M : CoreArithmeticNs170.{0} ℚ} (K : κ → M.Sub Unit) : polynomial_rings_eq_lem_4394 (fun _ _ => 1) K = univ.inf K := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun k => (congrArg (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 · (K k)) e).trans (CoreArithmeticNs170.Sub.matrix_eq_lem_2506 _))

theorem core_arithmetic_prop_lem_478 (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r') (b₀ : inf_place_fld_8 → R) (a : ι → C) (b : κ → R) :
    ρ.CoreArithmeticNs262 ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := CoreArithmeticNs1212.CoreArithmeticNs262.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b (fun (_ : Unit) _ => 1) (fun _ _ => 1)
    (1 : Matrix Unit Unit ℚ)
  rwa [matrix_eq_lem_2192, matrix_eq_lem_2192, matrix_eq_lem_882, matrix_eq_lem_882, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_mem_lem_262,
    CoreArithmeticNs170.Sub.matrix_mem_lem_262] at h

theorem core_arithmetic_prop_lem_1072 (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r') (b₀ : inf_place_fld_8 → R) (u : C) :
    ρ.CoreArithmeticNs262 ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [CoreArithmeticNs1212.high, CoreArithmeticNs1212.low] using core_arithmetic_prop_lem_478 ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem core_arithmetic_prop_lem_3128 (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r') (b₀ : inf_place_fld_8 → R) (a : ι → C) (k : R) :
    ρ.CoreArithmeticNs262 ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa [CoreArithmeticNs1212.low] using core_arithmetic_prop_lem_478 ρ ρ' b₀ a (fun _ : Unit => k)

theorem core_arithmetic_eq_lem_12654 (ρ : CoreArithmeticNs1212 r) (u : C) (a : ι → C) : ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a :=
  le_antisymm
    (Finset.sup_le fun o _ => o.rec le_sup_left fun i => le_sup_of_le_right (le_sup (f := ρ.U ∘ a) (mem_univ i)))
    (sup_le (le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ none))
      (Finset.sup_le fun i _ => le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ (some i))))

theorem core_arithmetic_eq_lem_1420 (ρ : CoreArithmeticNs1212 r) (k : R) (b : κ → R) : ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b :=
  le_antisymm (le_inf (inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ none))
      (Finset.le_inf fun i _ => inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ (some i))))
    (Finset.le_inf fun o _ => o.rec inf_le_left fun i => inf_le_of_right_le (inf_le (mem_univ i)))

theorem core_arithmetic_eq_lem_2834 (ρ : CoreArithmeticNs1212 r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [CoreArithmeticNs1212.high, Finset.univ_fin2]

theorem core_arithmetic_le_lem_6192 (ρ : CoreArithmeticNs1212 r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [CoreArithmeticNs1212.low, Finset.univ_fin2]

theorem core_arithmetic_le_lem_5452 (r : CoreArithmeticNs760 C R) (b : κ → R) (a : ι → C) : 0 ≤ r.IsCardExistsPred b a := NNReal.coe_nonneg _

theorem core_arithmetic_eq_lem_11042 (ρ : CoreArithmeticNs1212 r) (b : κ → R) (a : ι → C) (i : ι) :
    r.IsCardExistsPred b (fun o : Option ι => o.elim (a i) a) = r.IsCardExistsPred b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.tensor_liouville_eq_lem_50 _ _).symm.trans (Eq.trans ?_ (ρ.tensor_liouville_eq_lem_50 _ _)))
  rw [core_arithmetic_eq_lem_12654, sup_eq_right.2 (show ρ.U (a i) ≤ ρ.high a from le_sup (f := ρ.U ∘ a) (mem_univ i))]

theorem core_arithmetic_eq_lem_17484 (ρ : CoreArithmeticNs1212 r) (b : κ → R) (a : ι → C) (k : κ) :
    r.IsCardExistsPred (fun o : Option κ => o.elim (b k) b) a = r.IsCardExistsPred b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.tensor_liouville_eq_lem_50 _ _).symm.trans (Eq.trans ?_ (ρ.tensor_liouville_eq_lem_50 _ _)))
  rw [core_arithmetic_eq_lem_1420, inf_eq_right.2 (show ρ.low b ≤ ρ.K (b k) from inf_le (mem_univ k))]

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 r')
include hN

theorem core_arithmetic_eq_lem_10690 (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have word : ∀ {r : CoreArithmeticNs760 C R} (ρ : CoreArithmeticNs1212 r),
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) =
        ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b))
          (ρ.U u ⊔ ρ.low b ⊔ (ρ.high ![u₀, u] ⊓ ρ.K k ⊔ ρ.low b)) := fun ρ =>
    (coreArithmeticDef_2538 ρ.M).core_arithmetic_eq_lem_10864
      (inf_le_left.trans (sup_le_sup_right (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 0)) _))
      (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 1)) ((inf_le (mem_univ i)).trans (ρ.mono_fld_2 hi))
  rw [word, word, CoreArithmeticNs1212.CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 hN ((core_arithmetic_prop_lem_1072 ρ ρ' b u₀).inf (core_arithmetic_prop_lem_1072 ρ ρ' b u₁))
    ((core_arithmetic_prop_lem_1072 ρ ρ' b u).sup (core_arithmetic_prop_lem_3128 ρ ρ' b _ k)), ENNReal.coe_one, one_mul]

theorem core_arithmetic_eq_lem_16438 (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  let b : Unit → R := fun _ => k₀
  have word : ∀ {r : CoreArithmeticNs760 C R} (ρ : CoreArithmeticNs1212 r),
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) =
        ρ.M.rel (ρ.high (fun _ : Unit => u) ⊓ ρ.K k ⊔ ρ.low b)
          ((ρ.high a ⊓ ρ.K k₀ ⊔ ρ.low b) ⊔ (ρ.high a ⊓ ρ.K k₁ ⊔ ρ.low b)) := fun ρ => by
    have e : ρ.high (fun _ : Unit => u) = ρ.U u := by simp [CoreArithmeticNs1212.high]
    rw [e, ← sup_sup_distrib_right, inf_comm (ρ.U u), inf_comm (ρ.high a), inf_comm (ρ.high a)]
    exact (coreArithmeticDef_2538 ρ.M).core_arithmetic_eq_lem_7098 (S := ρ.high a)
      (inf_le_right.trans ((ρ.mono_fld_14 hi).trans (le_sup (f := ρ.U ∘ a) (mem_univ i))))
      (sup_le inf_le_right inf_le_right) (le_sup_of_le_left (inf_le_inf_right _ (inf_le (mem_univ ()))))
  rw [word, word, CoreArithmeticNs1212.CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 hN (core_arithmetic_prop_lem_3128 ρ ρ' b _ k) ((core_arithmetic_prop_lem_3128 ρ ρ' b a k₀).sup (core_arithmetic_prop_lem_3128 ρ ρ' b a k₁)),
    ENNReal.coe_one, one_mul]
end IsCombinatoricsGraphIffPred16

def coreArithmeticDef_2382 (C : Type) (c : ℝ) : Tag C →o Tag C := ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem matrix_eq_lem_628 {C : Type} (c : ℝ) (t : Tag C) : (t.up c).mvpoly_poly_eq_lem_14 = t.mvpoly_poly_eq_lem_14.up (-c) := Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : PolynomialRingsNs2058 C R} (h : r.HasHasseSchmidtDerivationKernel) (ρ : CoreArithmeticNs1212 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem core_arithmetic_eq_of_matrix_lem_878 (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (coreArithmeticDef_2382 C c) (coreArithmeticDef_2382 R c)).N b a m = 1 * r.N b a m := by
  refine NNReal.eq ?_
  change (r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m : ℝ) = _
  rw [h.col, h.row, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]

theorem exp_eq_lem_4 (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) = .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.tensor_liouville_eq_lem_50, ρ.tensor_liouville_eq_lem_50, ← ENNReal.ofReal_mul (Real.exp_pos c).le]
  exact congrArg _ (h.col _ _ _ _)

theorem exp_eq_lem_70 (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) = .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.tensor_liouville_eq_lem_50, ρ.tensor_liouville_eq_lem_50, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row _ _ _ _)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464
