module

public import Proofs.MatrixLinear.CombinatoricsGraphNs618SubmoduleZmod

public import Proofs.MatrixLinear.MatrixLinearNs2036RingCoreArithmetic62Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036 (matrixLinearDef_462 matrix_linear_eq_lem_7828 matrix_supp_eq_of_sum_lem matrix_linear_exists_of_submodule_lem_28 finrank_card_supp_exists_lem matrix_linear_prop_lem_632)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036 (matrix_linear_eq_lem_6340 matrix_linear_le_lem_780 abs_eq_lem_326 matrix_linear_mem_lem_180 matrix_eq_lem_2788 matrix_linear_eventually_lem_104)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036 (supp_iff_lem_4 supp_mem_lem_20 coreArithmeticDef_62 supp_mem_lem_50)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (surj_zmod_exists_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : MatrixLinearNs806 p j} {s s' : Finset ℕ}
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)}

namespace MatrixLinearNs2036
open _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036

theorem polynomial_rings_le_lem_14 (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def IsSubmoduleIffPred : MatrixLinearNs806 p j →* MatrixLinearDigitsNs (ZMod p) := (surj_zmod_exists_lem (p := p) (n := j)).choose

private theorem convex_measure_mem_lem_332 : Function.Surjective (IsSubmoduleIffPred (p := p) (j := j)) ∧
    (∀ (g : MatrixLinearNs806 p j) a, (IsSubmoduleIffPred g).1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a)) ∧
    ∀ h m, MatrixLinearDigitsNs.ArtinGaloisNs846 h m → ∃ g : MatrixLinearNs806 p j, IsSubmoduleIffPred g = h ∧ MatrixLinearDigitsNs.ArtinGaloisNs846 g m :=
  (surj_zmod_exists_lem (p := p) (n := j)).choose_spec

theorem combinatorics_graph_eq_lem_410 (g : MatrixLinearNs806 p j) (a : IsSubmoduleIffPred42 p j) : (IsSubmoduleIffPred g).1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a) :=
  convex_measure_mem_lem_332.2.1 g a

theorem convex_measure_prop_lem_20 {h : MatrixLinearDigitsNs (ZMod p)} (hh : MatrixLinearDigitsNs.ArtinGaloisNs846 h d) :
    ∃ g : MatrixLinearNs806 p j, IsSubmoduleIffPred g = h ∧ MatrixLinearDigitsNs.ArtinGaloisNs846 g d :=
  convex_measure_mem_lem_332.2.2 h d hh

theorem zmod_eq_lem_1094 (n : ℕ) : zmodZmodDef_58 p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [zmodZmodDef_58, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p j.succ_ne_zero)]

theorem zmod_eq_lem_670 (x : ZMod p) : zmodZmodDef_58 p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [zmod_eq_lem_1094, ZMod.natCast_zmod_val]

theorem combinatorics_graph_eq_lem_4262 (a : IsSubmoduleIffPred42 p j) (l : ℕ) : zmodZmodDef_66 a l = zmodZmodDef_58 p 0 (a l) := rfl

theorem zmod_eq_lem_800 (l : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) = Finsupp.single l 1 := by
  ext m; rw [combinatorics_graph_eq_lem_4262, convexMeasureDef_40, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact_mod_cast zmod_eq_lem_1094 (p := p) (j := j) 1
  · exact_mod_cast zmod_eq_lem_1094 (p := p) (j := j) 0

theorem zmod_eq_lem_568 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a + b) = zmodZmodDef_66 a + zmodZmodDef_66 b := by
  ext l; simp only [combinatorics_graph_eq_lem_4262, Finsupp.add_apply, zmod_eq_lem_190]

theorem matrix_linear_exists_of_zmod_lem_8 (c : ZMod (p ^ (j + 1))) (a : IsSubmoduleIffPred42 p j) :
    zmodZmodDef_66 (c • a) = zmodZmodDef_58 p 0 c • zmodZmodDef_66 a := by
  ext l; simp only [combinatorics_graph_eq_lem_4262, Finsupp.smul_apply, smul_eq_mul, zmod_le_lem_16]

private theorem surj_eq_lem_34 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a - b) = zmodZmodDef_66 a - zmodZmodDef_66 b :=
  eq_sub_of_add_eq (by rw [← zmod_eq_lem_568, sub_add_cancel])

theorem surj_supp_zmod_mem_lem : Function.Surjective (zmodZmodDef_66 : IsSubmoduleIffPred42 p j → ArtinGaloisStruct14 p) := fun x =>
  ⟨x.mapRange (fun c => (c.val : ZMod (p ^ (j + 1)))) (by simp), by
    ext l; rw [combinatorics_graph_eq_lem_4262, Finsupp.mapRange_apply, zmod_eq_lem_670]⟩

theorem supp_zmod_mem_lem_4 {a : IsSubmoduleIffPred42 p j} (h : a.support ⊆ s) : zmodZmodDef_66 a ∈ coreArithmeticDef_62 (ZMod p) s :=
  supp_iff_lem_4.2 (Finsupp.support_mapRange.trans h)

theorem combinatorics_graph_ne_zero_lem_402 (g : MatrixLinearNs806 p j) (l : ℕ) :
    (IsSubmoduleIffPred g).1 (Finsupp.single l 1) = zmodZmodDef_66 (matrix_linear_exists_lem g l) := by
  rw [← zmod_eq_lem_800, combinatorics_graph_eq_lem_410]

theorem matrix_linear_ne_zero_lem_426 (g : MatrixLinearNs806 p j) (l : ℕ) : zmodZmodDef_66 (matrix_linear_exists_lem g l) ≠ 0 := by
  rw [← combinatorics_graph_ne_zero_lem_402, LinearEquiv.map_ne_zero_iff]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem combinatorics_graph_le_lem_556 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : MatrixLinearDigitsNs.ArtinGaloisNs846 (IsSubmoduleIffPred g) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rw [combinatorics_graph_ne_zero_lem_402, matrix_linear_exists_lem, hg.1 l hl, ← convexMeasureDef_40, zmod_eq_lem_800]
  · rw [combinatorics_graph_ne_zero_lem_402]
    exact Finsupp.support_mapRange.trans (hg.2 l hl)

theorem supp_iff_lem_18 {d d' : ℕ} (h : d ≤ d') : MatrixLinearNs2008 p d ≤ MatrixLinearNs2008 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

private theorem submodule_zmod_eq_lem_28 (g : MatrixLinearNs806 p j) (s : Finset ℕ) :
    Submodule.span (ZMod p) ((fun l => zmodZmodDef_66 (matrix_linear_exists_lem g l)) '' s) =
      (coreArithmeticDef_62 (ZMod p) s).map (IsSubmoduleIffPred g).1.toLinearMap := by
  rw [supp_mem_lem_50, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => (combinatorics_graph_ne_zero_lem_402 g l).symm)

theorem zmod_iff_lem_84 : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18 ↔
    MatrixLinearDigitsNs.ArtinGaloisNs846 g d ∧ s ⊆ Finset.range d ∧ ComplexAnalyticNs18 = (coreArithmeticDef_62 (ZMod p) s).map (IsSubmoduleIffPred g).1.toLinearMap := by
  rw [CombinatoricsGraphNs42, submodule_zmod_eq_lem_28]

theorem combinatorics_graph_eq_lem_5020 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : CombinatoricsGraphNs42 g (Finset.range d) d (MatrixLinearNs2008 p d) :=
  zmod_iff_lem_84.2 ⟨hg, subset_rfl, (matrix_linear_eventually_lem_104 (combinatorics_graph_le_lem_556 hg)).symm⟩

theorem submodule_zmod_lt_lem_2 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : CombinatoricsGraphNs42 g ∅ d ⊥ :=
  ⟨hg, Finset.empty_subset _, by rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]⟩

theorem submodule_zmod_prop_lem (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {i : ℕ} (hi : i < d) :
    CombinatoricsGraphNs42 g {i} d (Submodule.span (ZMod p) {zmodZmodDef_66 (matrix_linear_exists_lem g i)}) :=
  ⟨hg, Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi), by
    rw [Finset.coe_singleton, Set.image_singleton]⟩

end MatrixLinearNs2036

open MatrixLinearNs2036

namespace CombinatoricsGraphNs42

theorem finrank_card_zmod_le_lem (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) : Module.finrank (ZMod p) ComplexAnalyticNs18 = s.card := by
  obtain ⟨-, -, rfl⟩ := zmod_iff_lem_84.1 h
  rw [LinearEquiv.finrank_map_eq, finrank_card_supp_exists_lem]

theorem mono (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) {d' : ℕ} (hd : d ≤ d') : CombinatoricsGraphNs42 g s d' ComplexAnalyticNs18 :=
  ⟨abs_eq_lem_326 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩

theorem abs_eq_lem_14 (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) (h' : CombinatoricsGraphNs42 g s' d h_submodule_hyp_56) :
    CombinatoricsGraphNs42 g (s ∪ s') d (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) :=
  ⟨h.1, Finset.union_subset h.2.1 h'.2.1, by
    rw [h.2.2, h'.2.2, Finset.coe_union, Set.image_union, Submodule.span_union]⟩

theorem convex_measure_prop_lem_8 (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) (h' : CombinatoricsGraphNs42 g s' d h_submodule_hyp_56) :
    CombinatoricsGraphNs42 g (s ∩ s') d (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56) := by
  obtain ⟨hg, hs, rfl⟩ := zmod_iff_lem_84.1 h
  obtain ⟨-, -, rfl⟩ := zmod_iff_lem_84.1 h'
  refine zmod_iff_lem_84.2 ⟨hg, Finset.inter_subset_left.trans hs, ?_⟩
  rw [← Submodule.map_inf _ (IsSubmoduleIffPred g).1.injective, coreArithmeticDef_62, coreArithmeticDef_62, coreArithmeticDef_62, Finset.coe_inter,
    Finsupp.supported_inter]

theorem move (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g' d)
    (e : ∀ a, zmodZmodDef_66 a ∈ ComplexAnalyticNs18 ↔ zmodZmodDef_66 (g'.1 a) ∈ h_submodule_hyp_56) : CombinatoricsGraphNs42 (g' * g) s d h_submodule_hyp_56 := by
  refine ⟨matrix_linear_mem_lem_180 hg h.1, h.2.1, ?_⟩
  have key : h_submodule_hyp_56 = ComplexAnalyticNs18.map (IsSubmoduleIffPred g').1.toLinearMap := by
    ext w
    rw [Submodule.mem_map_equiv]
    obtain ⟨a, ha⟩ := surj_supp_zmod_mem_lem (j := j) ((IsSubmoduleIffPred g').1.symm w)
    have hw : w = zmodZmodDef_66 (g'.1 a) := by rw [← combinatorics_graph_eq_lem_410, ha, LinearEquiv.apply_symm_apply]
    rw [← ha, e a, hw]
  rw [key, h.2.2, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ => combinatorics_graph_eq_lem_410 g' (matrix_linear_exists_lem g l))

end CombinatoricsGraphNs42

theorem combinatorics_graph_exists_of_submodule_zmod_lem_2 {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d : ℕ} (h : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d)
    (h' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d) :
    ∃ (g : MatrixLinearNs806 p j) (s s' : Finset ℕ), CombinatoricsGraphNs42 g s d ComplexAnalyticNs18 ∧ CombinatoricsGraphNs42 g s' d h_submodule_hyp_56 ∧
      CombinatoricsGraphNs42 g (s ∪ s') d (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) ∧ CombinatoricsGraphNs42 g (s ∩ s') d (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56) := by
  obtain ⟨k, s, s', hk, hs, hs', rfl, rfl⟩ := matrix_linear_exists_of_submodule_lem_28 h h'
  obtain ⟨g, rfl, hg⟩ := convex_measure_prop_lem_20 (j := j) hk
  have hA := zmod_iff_lem_84.2 ⟨hg, hs, rfl⟩; have hA' := zmod_iff_lem_84.2 ⟨hg, hs', rfl⟩
  exact ⟨g, s, s', hA, hA', hA.abs_eq_lem_14 hA', hA.convex_measure_prop_lem_8 hA'⟩

theorem combinatorics_graph_exists_of_submodule_zmod_lem {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d : ℕ} (h : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) :
    ∃ (g : MatrixLinearNs806 p j) (s : Finset ℕ), CombinatoricsGraphNs42 g s d ComplexAnalyticNs18 :=
  let ⟨g, s, _, hA, _⟩ := combinatorics_graph_exists_of_submodule_zmod_lem_2 (j := j) h h; ⟨g, s, hA⟩

namespace MatrixLinearNs2036
open _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036

private theorem supp_zmod_eq_lem_2 (s : Finset ℕ) : FiniteDimensional (ZMod p) (coreArithmeticDef_62 (ZMod p) s) :=
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (s : Set ℕ)).symm

attribute [local instance] supp_zmod_eq_lem_2

theorem combinatorics_graph_exists_of_supp_lem (h : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0)
    (matrix_det_le_of_cont_lem : a.support ⊆ Finset.range d) :
    ∃ (g : MatrixLinearNs806 p j) (s : Finset ℕ) (i : ℕ), CombinatoricsGraphNs42 g s d ComplexAnalyticNs18 ∧ i < d ∧ matrix_linear_exists_lem g i = a := by
  obtain ⟨g₀, s, s', hA, hA', -, -⟩ :=
    combinatorics_graph_exists_of_submodule_zmod_lem_2 (j := j) h ((Submodule.span_singleton_le_iff_mem _ _).2 (supp_zmod_mem_lem_4 matrix_det_le_of_cont_lem))
  obtain ⟨i, rfl⟩ : ∃ i, s' = {i} := by
    rw [← Finset.card_eq_one, ← hA'.finrank_card_zmod_le_lem, finrank_span_singleton ha]
  have hi : i < d := Finset.mem_range.1 (hA'.2.1 (Finset.mem_singleton_self i))
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, c • zmodZmodDef_66 (matrix_linear_exists_lem g₀ i) = zmodZmodDef_66 a := by
    have h2 := hA'.2.2; rw [Finset.coe_singleton, Set.image_singleton] at h2
    exact Submodule.mem_span_singleton.1 (h2 ▸ Submodule.mem_span_singleton_self _)
  set v : IsSubmoduleIffPred42 p j := (g₀⁻¹).1 a with core_arithmetic_eq_lem_15176
  have hav : g₀.1 v = a := g₀.1.apply_symm_apply a
  have hbv : zmodZmodDef_66 v = c • Finsupp.single i 1 := by
    rw [core_arithmetic_eq_lem_15176, ← combinatorics_graph_eq_lem_410, ← hc, map_smul, combinatorics_graph_eq_lem_410, ← zmod_eq_lem_800]
    congr 2
    exact g₀.1.symm_apply_apply _
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact ha hc.symm
  have h_eq_hyp_7176 : zmodZmodDef_58 p 0 (v i) = c := by simpa [combinatorics_graph_eq_lem_4262] using congrArg (· i) hbv
  set w : IsSubmoduleIffPred42 p j := v - convexMeasureDef_40 i with hw
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (IsSubmoduleIffPred42 p j) := Finsupp.lapply i with h_step_hyp_45494
  have hunit : IsUnit (1 + ψ w) := by
    rw [h_step_hyp_45494, Finsupp.lapply_apply, hw, Finsupp.sub_apply, convexMeasureDef_40, Finsupp.single_eq_same,
      add_sub_cancel]
    exact (prime_zmod_iff_lem_2 _).2 (h_eq_hyp_7176 ▸ hc0)
  have h_ne_zero_hyp_1598 : ∀ l, l ≠ i → ψ (Finsupp.single l 1) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (Ne.symm hl)
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨i + 1, fun n hn => h_ne_zero_hyp_1598 n (by omega)⟩
  have h_deriv_hyp_20 : w ∈ coreArithmeticDef_62 (ZMod (p ^ (j + 1))) (Finset.range d) := Submodule.sub_mem _
    (matrix_linear_le_lem_780 (matrix_linear_eq_lem_6340 hA.1) (supp_iff_lem_4.2 matrix_det_le_of_cont_lem)) (supp_mem_lem_20 (Finset.mem_range.2 hi))
  set m : MatrixLinearNs806 p j := matrixLinearDef_462 ψ w hunit hψ
  have hm : MatrixLinearDigitsNs.ArtinGaloisNs846 m d := matrix_linear_prop_lem_632 hunit hψ (fun l hl => h_ne_zero_hyp_1598 l (by omega)) h_deriv_hyp_20
  have h_step_hyp_62116 : ∀ x, m.1 x = x + ψ x • w := matrix_linear_eq_lem_7828 hunit hψ
  have hbw : zmodZmodDef_66 w = (c - 1) • Finsupp.single i 1 := by
    rw [hw, surj_eq_lem_34, hbv, zmod_eq_lem_800, sub_smul, one_smul]
  have h_mem_hyp_742 : ∀ x ∈ coreArithmeticDef_62 (ZMod p) s, (IsSubmoduleIffPred m).1 x ∈ coreArithmeticDef_62 (ZMod p) s := by
    intro x hx
    obtain ⟨b, rfl⟩ := surj_supp_zmod_mem_lem (j := j) x
    rw [combinatorics_graph_eq_lem_410, h_step_hyp_62116, zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, hbw]
    refine Submodule.add_mem _ hx ?_
    by_cases his : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (supp_mem_lem_20 his))
    · have matrix_linear_eq_lem_7622 : zmodZmodDef_66 b i = 0 := Finsupp.notMem_support_iff.1 fun h => his (supp_iff_lem_4.1 hx h)
      have : zmodZmodDef_58 p 0 (ψ b) = 0 := by rw [h_step_hyp_45494, Finsupp.lapply_apply, ← combinatorics_graph_eq_lem_4262, matrix_linear_eq_lem_7622]
      rw [this, zero_smul]; exact Submodule.zero_mem _
  have mvpoly_poly_submodule_exists_lem_6 : (coreArithmeticDef_62 (ZMod p) s).map (IsSubmoduleIffPred m).1.toLinearMap = coreArithmeticDef_62 (ZMod p) s :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 h_mem_hyp_742)
      (by rw [LinearEquiv.finrank_map_eq])
  refine ⟨g₀ * m, s, i, zmod_iff_lem_84.2 ⟨matrix_linear_mem_lem_180 hA.1 hm, hA.2.1, ?_⟩, hi, ?_⟩
  · rw [(zmod_iff_lem_84.1 hA).2.2]
    conv_lhs => rw [← mvpoly_poly_submodule_exists_lem_6]
    rw [← Submodule.map_comp, map_mul]
    rfl
  · show g₀.1 (m.1 (convexMeasureDef_40 i)) = a
    rw [h_step_hyp_62116, show ψ (convexMeasureDef_40 i) = 1 from Finsupp.single_eq_same, one_smul, hw, add_sub_cancel, hav]

private theorem card_mem_lem {d : ℕ} {s : Finset ℕ} (h : s ⊆ Finset.range d) :
    (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s).card = s.card :=
  Finset.card_bij (fun α _ => (α : ℕ)) (fun _ hα => (Finset.mem_filter.1 hα).2)
    (fun _ _ _ _ e => Fin.ext e)
    (fun l hl => ⟨⟨l, Finset.mem_range.1 (h hl)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩)

private theorem matrix_linear_eventually_lem_138 {d : ℕ} {s s' : Finset ℕ} (h : s ⊆ Finset.range d)
    (h' : s' ⊆ Finset.range d) (hc : s.card = s'.card) :
    ∃ π : Equiv.Perm (Fin d), ∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s := by
  classical
  have e1 : Fintype.card {α : Fin d // (α : ℕ) ∈ s} =
      Fintype.card {α : Fin d // (α : ℕ) ∈ s'} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_mem_lem h, card_mem_lem h', hc]
  have e2 : Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s} = Fintype.card {α : Fin d // ¬(α : ℕ) ∈ s'} :=
    by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, e1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq e1) (Fintype.equivOfCardEq e2), fun α => ?_⟩
  by_cases hα : (α : ℕ) ∈ s
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e1 ⟨α, hα⟩).2
  · simpa [Equiv.subtypeCongr, Equiv.sumCompl, hα] using (Fintype.equivOfCardEq e2 ⟨α, hα⟩).2

theorem matrix_exists_lem_84 (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) (h' : CombinatoricsGraphNs42 g' s' d ComplexAnalyticNs18) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧
      (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → zmodZmodDef_58 p 0 (M α β) = 0) ∧
      ∀ α, matrix_linear_exists_lem g' (π α) = ∑ β, M α β • matrix_linear_exists_lem g β := by
  obtain ⟨π, hπ⟩ := matrix_linear_eventually_lem_138 h.2.1 h'.2.1 (h.finrank_card_zmod_le_lem.symm.trans h'.finrank_card_zmod_le_lem)
  have hIn : MatrixLinearDigitsNs.ArtinGaloisNs846 (g⁻¹ * g') d := matrix_linear_mem_lem_180 (matrix_linear_eq_lem_6340 h.1) h'.1
  refine ⟨π, _, matrix_eq_lem_2788 hIn π, hπ, fun α β hα hβ => ?_, fun α => ?_⟩
  · have hmem : zmodZmodDef_66 (matrix_linear_exists_lem g' (π α)) ∈ ComplexAnalyticNs18 :=
      h'.2.2 ▸ Submodule.subset_span ⟨_, Finset.mem_coe.2 ((hπ α).2 hα), rfl⟩
    obtain ⟨y, hy, h_step_hyp_48096⟩ := (zmod_iff_lem_84.1 h).2.2 ▸ hmem
    have h_step_hyp_26672 : zmodZmodDef_66 ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) = y := by
      show zmodZmodDef_66 ((g⁻¹).1 (matrix_linear_exists_lem g' (π α))) = y
      rw [← combinatorics_graph_eq_lem_410, ← h_step_hyp_48096, LinearEquiv.coe_coe, map_inv]
      exact (IsSubmoduleIffPred g).1.symm_apply_apply y
    show zmodZmodDef_66 ((g⁻¹ * g').1 (Finsupp.single (π α) 1)) β = 0
    rw [h_step_hyp_26672]
    exact Finsupp.notMem_support_iff.1 fun hb => hβ (supp_iff_lem_4.1 hy hb)
  · have hx := matrix_supp_eq_of_sum_lem
      (matrix_linear_le_lem_780 hIn (supp_mem_lem_20 (R := ZMod (p ^ (j + 1))) (Finset.mem_range.2 (π α).2)))
    calc matrix_linear_exists_lem g' (π α) = g.1 ((g⁻¹ * g').1 (convexMeasureDef_40 (π α))) := (g.1.apply_symm_apply _).symm
      _ = _ := by
        conv_lhs => rw [hx]
        rw [map_sum]
        exact Finset.sum_congr rfl fun β _ => map_smul _ _ _

theorem supp_iff_lem_28 {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) :
    ∃ (g : MatrixLinearNs806 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, matrix_linear_exists_lem g l = convexMeasureDef_40 l) ∧ matrix_linear_exists_lem g i = convexMeasureDef_40 i ∧
    (∀ l, (matrix_linear_exists_lem g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d →
      CombinatoricsGraphNs42 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ MatrixLinearNs2008 p d) := by
  classical
  obtain ⟨h_ne_zero_hyp_34, hfin⟩ := hφ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hfin
  set t := (Finset.range N).filter fun l => φ (Finsupp.single l 1) ≠ 0 with ht
  have hmem : ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 := fun l => by
    rw [ht, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨not_le.1 fun hl => h (hN l hl), h⟩⟩
  obtain ⟨i, hi⟩ : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    refine h_ne_zero_hyp_34 (Finsupp.basisSingleOne.ext fun l => ?_)
    rw [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
    exact not_not.1 fun h => by simpa [h0] using (hmem l).2 h
  have h_eq_hyp_890 : φ (Finsupp.single i 1) ≠ 0 := (hmem i).1 hi
  set c : ℕ → ZMod (p ^ (j + 1)) := Function.update (fun l =>
    ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : ZMod (p ^ (j + 1)))) i 0
  have hci : c i = 0 := Function.update_self ..
  have polynomial_rings_eq_lem_148 : ∀ l, l ≠ i →
      c l = ((-φ (Finsupp.single l 1) / φ (Finsupp.single i 1) : ZMod p).val : _) :=
    fun l hl => Function.update_of_ne hl ..
  have hc0 : ∀ l, l ∉ t → c l = 0 := fun l hl => by
    rw [polynomial_rings_eq_lem_148 l fun h => hl (h ▸ hi), not_not.1 (mt (hmem l).2 hl), neg_zero, zero_div,
      ZMod.val_zero, Nat.cast_zero]
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (IsSubmoduleIffPred42 p j) := Finsupp.linearCombination _ c with h_step_hyp_45494
  have hψs : ∀ l, ψ (Finsupp.single l 1) = c l := fun l => by
    rw [h_step_hyp_45494, Finsupp.linearCombination_single, one_smul]
  have hunit : IsUnit (1 + ψ (convexMeasureDef_40 i)) := by rw [convexMeasureDef_40, hψs, hci, add_zero]; exact isUnit_one
  have hψ : ∀ᶠ n in Filter.atTop, ψ (Finsupp.single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨N, fun n hn => by
      rw [hψs, hc0 n fun h => (hmem n).1 h (hN n hn)]⟩
  set g : MatrixLinearNs806 p j := matrixLinearDef_462 ψ (convexMeasureDef_40 i) hunit hψ
  have hfr : ∀ l, matrix_linear_exists_lem g l = convexMeasureDef_40 l + c l • convexMeasureDef_40 i := fun l => by rw [matrix_linear_exists_lem, matrix_linear_eq_lem_7828, convexMeasureDef_40, hψs]
  have h_step_hyp_30962 : matrix_linear_exists_lem g i = convexMeasureDef_40 i := by rw [hfr, hci, zero_smul, add_zero]
  have hsupp : ∀ l, (matrix_linear_exists_lem g l).support ⊆ {l, i} := fun l => by
    rw [hfr]
    refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
    · exact Finsupp.support_single_subset.trans (by simp)
    · exact Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp))
  refine ⟨g, i, t, hi, hmem, fun l hl => ?_, h_step_hyp_30962, hsupp, fun d htd => ?_⟩
  · rw [hfr, hc0 l hl, zero_smul, add_zero]
  have coreArithmeticDef_2274 : i < d := Finset.mem_range.1 (htd hi)
  have hIn : MatrixLinearDigitsNs.ArtinGaloisNs846 g d := matrix_linear_prop_lem_632 hunit hψ
    (fun l hl => by rw [hψs, hc0 l fun h => by have := Finset.mem_range.1 (htd h); omega])
    (supp_mem_lem_20 (Finset.mem_range.2 coreArithmeticDef_2274))
  refine ⟨hIn, Finset.erase_subset _ _, ?_⟩
  have : FiniteDimensional (ZMod p) (MatrixLinearNs2008 p d) := supp_zmod_eq_lem_2 _
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨l, hl, rfl⟩
    have hl' := Finset.mem_erase.1 (Finset.mem_coe.1 hl)
    refine ⟨?_, supp_zmod_mem_lem_4 ((hsupp l).trans ?_)⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [hfr, zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_800, convexMeasureDef_40, zmod_eq_lem_800, polynomial_rings_eq_lem_148 l hl'.1, zmod_eq_lem_670, map_add,
        map_smul, smul_eq_mul]
      field_simp
      ring
    · simp [Finset.insert_subset_iff, Finset.mem_range.1 hl'.2, coreArithmeticDef_2274]
  · have hlt : LinearMap.ker φ ⊓ MatrixLinearNs2008 p d < MatrixLinearNs2008 p d := lt_of_le_of_ne inf_le_right fun h =>
      h_eq_hyp_890 (show Finsupp.single i (1 : ZMod p) ∈ LinearMap.ker φ ⊓ MatrixLinearNs2008 p d by
        rw [h]; exact supp_mem_lem_20 (Finset.mem_range.2 coreArithmeticDef_2274)).1
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Module.finrank (ZMod p) (MatrixLinearNs2008 p d) = d := by
      rw [show MatrixLinearNs2008 p d = coreArithmeticDef_62 (ZMod p) (Finset.range d) from rfl, finrank_card_supp_exists_lem, Finset.card_range]
    rw [submodule_zmod_eq_lem_28, LinearEquiv.finrank_map_eq, finrank_card_supp_exists_lem,
      Finset.card_erase_of_mem (Finset.mem_range.2 coreArithmeticDef_2274), Finset.card_range]
    omega

end MatrixLinearNs2036

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
