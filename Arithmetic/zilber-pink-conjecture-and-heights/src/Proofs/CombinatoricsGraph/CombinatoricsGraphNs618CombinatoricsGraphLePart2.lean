module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1354
import Proofs.CombinatoricsGraph.ConvexMeasureNs72ConvexMeasureNe
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

private theorem combinatorics_graph_le_lem_2580 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : towerBound) : 0 ≤ core_arithmetic_iff_lem_206 (artinGaloisDef_50 q l) o ∧ core_arithmetic_iff_lem_206 (artinGaloisDef_50 q l) o < q := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨by simp only [core_arithmetic_iff_lem_206]; positivity, ?_⟩
  simp only [core_arithmetic_iff_lem_206]
  exact_mod_cast ZMod.val_lt _

private theorem combinatorics_graph_le_lem_414 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (o : towerBound) :
    0 ≤ coreArithmeticDef_852 H N' o ∧ coreArithmeticDef_852 H N' o < H * N' := by
  obtain ⟨h1, h2⟩ := combinatorics_graph_le_lem_2580 hH 0 o
  obtain ⟨h3, h4⟩ := combinatorics_graph_le_lem_2580 hN 1 o
  simp only [coreArithmeticDef_852]
  constructor <;> nlinarith

theorem zmod_eq_lem_950 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') [NeZero (H * N')] :
    ∃ X : towerBound → ZMod (H * N'), MatrixLinearNs1134 X ∧ core_arithmetic_iff_lem_206 X = coreArithmeticDef_852 H N' := by
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 H 0) (artinGaloisDef_50 N' 1)) :=
    convex_measure_iff_lem_102.2 ⟨ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 hH 0, ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 hN 1, ConvexMeasureNs72.combinatorics_graph_le_lem_1764 (by intro h; have h2 := congrArg Prod.snd h; simp [val_iff_lem_8] at h2)⟩
  have hf : IsConvexMeasureEqPred184 (coreArithmeticDef_852 H N') (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 H 0) (artinGaloisDef_50 N' 1)) := by
    intro o o' h
    simp only [Prod.mk.injEq] at h
    simp only [coreArithmeticDef_852, core_arithmetic_iff_lem_206, h.1, h.2]
  have zmodDef_48 : ∀ o, ((coreArithmeticDef_852 H N' o : ZMod (H * N')).val : ℤ) = coreArithmeticDef_852 H N' o := by
    intro o
    obtain ⟨h1, h2⟩ := combinatorics_graph_le_lem_414 hH hN o
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h1 (by exact_mod_cast h2)
  refine ⟨fun o => (coreArithmeticDef_852 H N' o : ZMod (H * N')), ⟨(hU.1.convex_measure_eq_lem_7476 hf).comp _, fun c => ?_⟩, ?_⟩
  · have e1 : card_abs_prod_le_lem (fun o => (coreArithmeticDef_852 H N' o : ZMod (H * N')) = c) =
        card_abs_prod_le_lem (fun o => ((artinGaloisDef_50 H 0 o).val : ℤ) + (H : ℤ) * ((artinGaloisDef_50 N' 1 o).val : ℤ) + 0 = (c.val : ℤ)) := by
      refine CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => ?_
      constructor
      · intro h
        have := zmodDef_48 o
        rw [h] at this
        simp only [coreArithmeticDef_852, core_arithmetic_iff_lem_206] at this
        omega
      · intro h
        have h' : coreArithmeticDef_852 H N' o = (c.val : ℤ) := by simp only [coreArithmeticDef_852, core_arithmetic_iff_lem_206]; omega
        rw [h']
        simp
    rw [e1, ConvexMeasureNs72.core_arithmetic_mem_of_zmod_lem_2 (Z := fun _ => ()) hU (ConvexMeasureNs72.convex_measure_eq_lem_6748 hU.1) 0 (fun _ a => a = (c.val : ℤ))]
    have e2 : ∀ a : ℤ, card_abs_prod_le_lem (fun _ : towerBound => a = (c.val : ℤ)) = if a = (c.val : ℤ) then 1 else 0 := by
      intro a
      split_ifs with h
      · exact CombinatoricsGraphNs104.convex_measure_eq_lem_1278 fun _ => h
      · exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun _ => h
    simp only [e2]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq']
    have hc : (c.val : ℤ) ∈ Finset.Ico (0 : ℤ) (0 + (H : ℤ) * (N' : ℤ)) := by
      simp only [Finset.mem_Ico, zero_add]
      exact ⟨by positivity, by exact_mod_cast ZMod.val_lt c⟩
    rw [ite_cond_eq_true _ _ (eq_true hc), ZMod.card, Int.card_Ico]
    have ht : ((0 + (H : ℤ) * N') - 0).toNat = H * N' := by
      rw [zero_add, sub_zero, ← Nat.cast_mul, Int.toNat_natCast]
    rw [ht]
  · funext o
    exact zmodDef_48 o

theorem combinatorics_graph_eq_lem_3894 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (coreArithmeticDef_852 H N') = (fun o => coreArithmeticDef_852 H N' o + (H : ℤ) * coreArithmeticDef_2252 N' o) ∧
      convex_measure_eq_lem_1760 g (coreArithmeticDef_2252 N') = fun o => -coreArithmeticDef_2252 N' o := by
  classical
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = N' - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, convexMeasureDef_94 τ (convexMeasureDef_94 τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = N' - 2
    · (simp only [convexMeasureDef_94, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [convexMeasureDef_94, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({val_iff_lem_8 N' 1, val_iff_lem_8 N' 2} : Finset CombinatoricsGraphNs16), convexMeasureDef_94 τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = N' - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [convexMeasureDef_94, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [convexMeasureDef_94, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : convexMeasureDef_312 := ⟨convexMeasureDef_264 τ, ⟨_, CombinatoricsGraphNs104.combinatorics_graph_prop_lem_314 inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : towerBound), convex_measure_eq_lem_1760 g (artinGaloisDef_50 q l) o = ((o (convexMeasureDef_94 τ (val_iff_lem_8 q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [convex_measure_eq_lem_1760, Function.comp, artinGaloisDef_50, g]
    rw [CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152]
  have e1 : convexMeasureDef_94 τ (val_iff_lem_8 N' 1) = val_iff_lem_8 N' 2 := by
    (simp only [convexMeasureDef_94, val_iff_lem_8, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : convexMeasureDef_94 τ (val_iff_lem_8 N' 2) = val_iff_lem_8 N' 1 := by
    (simp only [convexMeasureDef_94, val_iff_lem_8, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : convexMeasureDef_94 τ (val_iff_lem_8 H 0) = val_iff_lem_8 H 0 := by
    by_cases h : H - 2 = N' - 2
    · (simp only [convexMeasureDef_94, val_iff_lem_8, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [convexMeasureDef_94, val_iff_lem_8, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 1) (g.1.symm o) = core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 2) o := by
    intro o
    show ((artinGaloisDef_50 N' 1 (g.1.symm o)).val : ℤ) = ((artinGaloisDef_50 N' 2 o).val : ℤ)
    have := hc N' 1 o
    rw [e1] at this
    rw [show artinGaloisDef_50 N' 1 (g.1.symm o) = convex_measure_eq_lem_1760 g (artinGaloisDef_50 N' 1) o from rfl, this]
    rfl
  have h2 : ∀ o, core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 2) (g.1.symm o) = core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 1) o := by
    intro o
    show ((artinGaloisDef_50 N' 2 (g.1.symm o)).val : ℤ) = ((artinGaloisDef_50 N' 1 o).val : ℤ)
    have := hc N' 2 o
    rw [e2] at this
    rw [show artinGaloisDef_50 N' 2 (g.1.symm o) = convex_measure_eq_lem_1760 g (artinGaloisDef_50 N' 2) o from rfl, this]
    rfl
  have h0 : ∀ o, core_arithmetic_iff_lem_206 (artinGaloisDef_50 H 0) (g.1.symm o) = core_arithmetic_iff_lem_206 (artinGaloisDef_50 H 0) o := by
    intro o
    show ((artinGaloisDef_50 H 0 (g.1.symm o)).val : ℤ) = ((artinGaloisDef_50 H 0 o).val : ℤ)
    have := hc H 0 o
    rw [e0] at this
    rw [show artinGaloisDef_50 H 0 (g.1.symm o) = convex_measure_eq_lem_1760 g (artinGaloisDef_50 H 0) o from rfl, this]
    rfl
  refine ⟨g, ?_, ?_⟩
  · funext o
    simp only [convex_measure_eq_lem_1760, Function.comp, coreArithmeticDef_852, coreArithmeticDef_2252]
    rw [h0, h1]
    ring
  · funext o
    simp only [convex_measure_eq_lem_1760, Function.comp, coreArithmeticDef_2252]
    rw [h1, h2]
    ring

theorem zmod_ne_lem_28 {H N' m : ℕ} [NeZero m] (hH : 2 ≤ H) (hN : 2 ≤ N') (hm : 1 ≤ m) (hmN : m ≤ N') :
    ∃ E₁ E₂ : towerBound → ZMod m, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) ∧ Indep E₂ (mvpoly_poly_eq_lem_28 (coreArithmeticDef_852 H N') E₁) ∧
      card_abs_prod_le_lem (fun o => E₁ o ≠ matrixLinearDef_666 m (coreArithmeticDef_852 H N') o) ≤ 2 * m / N' ∧
      card_abs_prod_le_lem (fun o => E₂ o ≠ matrixLinearDef_666 m (coreArithmeticDef_2252 N') o) ≤ 2 * m / N' := by
  classical
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have : NeZero (H * N') := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have val_fld_4070 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hHN : (m : ℝ) / ((H * N' : ℕ) : ℝ) ≤ 2 * m / N' := by
    rw [Nat.cast_mul]
    have h_le_hyp_1782 : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    rw [div_le_div_iff₀ (by positivity) val_fld_4070]
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_1782 (mul_nonneg hm0 val_fld_4070.le)
    nlinarith
  have hNN : (m : ℝ) / N' ≤ 2 * m / N' := by
    rw [div_le_div_iff_of_pos_right val_fld_4070]
    linarith
  set W : towerBound → ZMod H × ZMod N' := mvpoly_poly_eq_lem_28 (artinGaloisDef_50 H 0) (artinGaloisDef_50 N' 1) with h_eq_hyp_5796
  let h_zmod_hyp_24 : ZMod H × ZMod N' → ℤ := fun w => (w.1.val : ℤ) + (H : ℤ) * (w.2.val : ℤ)
  have hUW : coreArithmeticDef_852 H N' = fun o => h_zmod_hyp_24 (W o) := rfl
  have hW : DependsOn W ((({val_iff_lem_8 H 0} ∪ {val_iff_lem_8 N' 1} : Finset CombinatoricsGraphNs16)) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_56 (ConvexMeasureNs72.zmod_le_lem_72 H 0) (ConvexMeasureNs72.zmod_le_lem_72 N' 1)
  have h_step_hyp_56700 : DependsOn (coreArithmeticDef_852 H N') ((({val_iff_lem_8 H 0} ∪ {val_iff_lem_8 N' 1} : Finset CombinatoricsGraphNs16)) : Set CombinatoricsGraphNs16) := by
    rw [hUW]
    exact CombinatoricsGraphNs104.convex_measure_prop_lem_664 hW (CombinatoricsGraphNs104.convex_measure_exists_lem_434 W h_zmod_hyp_24)
  set V : towerBound → ZMod m := matrixLinearDef_666 m (coreArithmeticDef_852 H N') with h_step_hyp_56340
  have h_step_hyp_51332 : DependsOn V ((({val_iff_lem_8 H 0} ∪ {val_iff_lem_8 N' 1} : Finset CombinatoricsGraphNs16)) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_664 h_step_hyp_56700 (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (coreArithmeticDef_852 H N') (fun z : ℤ => (z : ZMod m)))
  have h_step_hyp_29060 : Loc V := ⟨_, h_step_hyp_51332⟩
  obtain ⟨X, hX, h_le_hyp_10292⟩ := zmod_eq_lem_950 hH hN (H := H) (N' := N')
  have h_card_eq_hyp_30 : Indep X (fun _ => ()) := ConvexMeasureNs72.convex_measure_eq_lem_6748 hX.1
  obtain ⟨E₀, h_step_hyp_40588, h_step_hyp_10158, h_step_hyp_27840⟩ := ConvexMeasureNs72.abs_le_lem_580 (m := m) (le_trans hmN (Nat.le_mul_of_pos_left N' (by omega))) hX h_card_eq_hyp_30
  have h_step_hyp_6806 : card_abs_prod_le_lem (fun o => E₀ o ≠ V o) ≤ 2 * m / N' := by
    refine le_trans (le_of_eq (ConvexMeasureNs72.convex_measure_eq_zero_lem_322 fun o => ?_)) (le_trans h_step_hyp_27840 hHN)
    have : V o = (((X o).val : ℕ) : ZMod m) := by
      rw [h_step_hyp_56340]
      simp only [matrixLinearDef_666]
      rw [← h_le_hyp_10292]
      simp only [core_arithmetic_iff_lem_206, Int.cast_natCast]
    rw [this]
  obtain ⟨E₁, U₁, hU₁, h_step_hyp_23638, -, h_step_hyp_62510, h_step_hyp_36420⟩ :=
    ConvexMeasureNs72.disjoint_exists_lem_30 (Z := fun _ : towerBound => ()) h_step_hyp_29060 h_step_hyp_40588 h_step_hyp_10158 ({val_iff_lem_8 N' 2} : Finset CombinatoricsGraphNs16)
  have hconst : DependsOn (fun _ : towerBound => ()) (((∅ : Finset CombinatoricsGraphNs16)) : Set CombinatoricsGraphNs16) := fun _ _ _ => rfl
  have h_step_hyp_36842 : DependsOn E₁ (((∅ ∪ ({val_iff_lem_8 H 0} ∪ {val_iff_lem_8 N' 1}) ∪ U₁ : Finset CombinatoricsGraphNs16)) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_664
      (CombinatoricsGraphNs104.convex_measure_prop_lem_56 (CombinatoricsGraphNs104.convex_measure_prop_lem_56 hconst h_step_hyp_51332) (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 U₁))
      h_step_hyp_36420
  have h_step_hyp_51330 : DependsOn (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (coreArithmeticDef_852 H N') E₁) (artinGaloisDef_50 N' 1))
      ((((({val_iff_lem_8 H 0} ∪ {val_iff_lem_8 N' 1}) ∪ (∅ ∪ ({val_iff_lem_8 H 0} ∪ {val_iff_lem_8 N' 1}) ∪ U₁)) ∪ {val_iff_lem_8 N' 1} : Finset CombinatoricsGraphNs16)) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_56 (CombinatoricsGraphNs104.convex_measure_prop_lem_56 h_step_hyp_56700 h_step_hyp_36842) (ConvexMeasureNs72.zmod_le_lem_72 N' 1)
  have h_le_hyp_11598 : val_iff_lem_8 N' 2 ≠ val_iff_lem_8 H 0 := by
    intro h; have := congrArg Prod.snd h; simp [val_iff_lem_8] at this
  have h21 : val_iff_lem_8 N' 2 ≠ val_iff_lem_8 N' 1 := by
    intro h; have := congrArg Prod.snd h; simp [val_iff_lem_8] at this
  have h2U : val_iff_lem_8 N' 2 ∉ U₁ := Finset.disjoint_left.1 hU₁ (Finset.mem_singleton_self _)
  have hdis : Disjoint ({val_iff_lem_8 N' 2} : Finset CombinatoricsGraphNs16)
      ((({val_iff_lem_8 H 0} ∪ {val_iff_lem_8 N' 1}) ∪ (∅ ∪ ({val_iff_lem_8 H 0} ∪ {val_iff_lem_8 N' 1}) ∪ U₁)) ∪ {val_iff_lem_8 N' 1}) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, not_or]
    exact ⟨⟨⟨h_le_hyp_11598, h21⟩, ⟨h_le_hyp_11598, h21⟩, h2U⟩, h21⟩
  have hind : Indep (artinGaloisDef_50 N' 2) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (coreArithmeticDef_852 H N') E₁) (artinGaloisDef_50 N' 1)) :=
    convex_measure_prop_of_disjoint_lem_2 (ConvexMeasureNs72.zmod_le_lem_72 N' 2) h_step_hyp_51330 hdis
  obtain ⟨E', h_exp_le_hyp_114, h_step_hyp_32990, h_step_hyp_52334⟩ := ConvexMeasureNs72.abs_le_lem_580 (m := m) hmN (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 hN 2) hind
  obtain ⟨h_step_hyp_19514, h_step_hyp_576⟩ := Indep.wittSubspaceDef_454 h_exp_le_hyp_114 h_step_hyp_32990 (fun z => Equiv.subRight (((z.2.val : ℕ)) : ZMod m))
  refine ⟨E₁, _, convex_measure_iff_lem_102.2 ⟨h_step_hyp_23638, h_step_hyp_19514, (ConvexMeasureNs72.convex_measure_eq_lem_5114 h_step_hyp_576 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)).symm.mono
    (CombinatoricsGraphNs104.inj_eq_lem_156 _ _) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)⟩,
    ConvexMeasureNs72.convex_measure_eq_lem_5114 h_step_hyp_576 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _), le_trans h_step_hyp_62510 h_step_hyp_6806, ?_⟩
  refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o h => ?_) (le_trans h_step_hyp_52334 hNN)
  intro h'
  apply h
  simp only [Equiv.subRight_apply, matrixLinearDef_666, coreArithmeticDef_2252, core_arithmetic_iff_lem_206, h']
  push_cast
  rfl

end AnalyticZeroFree
