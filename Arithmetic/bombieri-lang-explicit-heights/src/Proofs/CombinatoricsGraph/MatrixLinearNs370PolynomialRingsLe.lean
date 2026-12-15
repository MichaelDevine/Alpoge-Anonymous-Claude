module

public import Proofs.MatrixLinear.MatrixLinearNs370SubmoduleZmod
public import Proofs.MatrixLinear.MatrixLinearNs2036RingCoreArithmetic62

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : MatrixLinearNs806 p j} {s s' : Finset ℕ} {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)}

namespace MatrixLinearNs2036
theorem polynomial_rings_le_lem_14 (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def IsSubmoduleIffPred : MatrixLinearNs806 p j →* MatrixLinearDigitsNs (ZMod p) := (surj_zmod_exists_lem (p := p) (n := j)).choose
theorem combinatorics_graph_eq_lem_410 (g : MatrixLinearNs806 p j) (a : IsSubmoduleIffPred42 p j) : (IsSubmoduleIffPred g).1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a) :=
  (surj_zmod_exists_lem (p := p) (n := j)).choose_spec.2.1 g a
theorem convex_measure_prop_lem_20 {h : MatrixLinearDigitsNs (ZMod p)} (hh : MatrixLinearDigitsNs.ArtinGaloisNs846 h d) : ∃ g : MatrixLinearNs806 p j, IsSubmoduleIffPred g = h ∧ MatrixLinearDigitsNs.ArtinGaloisNs846 g d :=
  (surj_zmod_exists_lem (p := p) (n := j)).choose_spec.2.2 h d hh

theorem zmod_eq_lem_1094 (n : ℕ) : zmodZmodDef_58 p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [zmodZmodDef_58, pow_zero, Nat.div_one, ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero))
theorem zmod_eq_lem_670 (x : ZMod p) : zmodZmodDef_58 p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [zmod_eq_lem_1094, ZMod.natCast_zmod_val]
theorem combinatorics_graph_eq_lem_4262 (a : IsSubmoduleIffPred42 p j) (l : ℕ) : zmodZmodDef_66 a l = zmodZmodDef_58 p 0 (a l) := rfl
theorem zmod_eq_lem_800 (l : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) = Finsupp.single l 1 := by
  rw [zmodZmodDef_66, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), zmod_eq_lem_1094, Nat.cast_one]
theorem zmod_eq_lem_568 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a + b) = zmodZmodDef_66 a + zmodZmodDef_66 b := Finsupp.ext fun _ => zmod_eq_lem_190 _ _
theorem matrix_linear_exists_of_zmod_lem_8 (c : ZMod (p ^ (j + 1))) (a : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (c • a) = zmodZmodDef_58 p 0 c • zmodZmodDef_66 a :=
  Finsupp.ext fun _ => zmod_le_lem_16 _ _
theorem surj_supp_zmod_mem_lem : Function.Surjective (zmodZmodDef_66 : IsSubmoduleIffPred42 p j → ArtinGaloisStruct14 p) := fun v =>
  ⟨v.mapRange (fun x => (x.val : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => zmod_eq_lem_670 (v l)⟩
theorem supp_zmod_mem_lem_4 {a : IsSubmoduleIffPred42 p j} (h : a.support ⊆ s) : zmodZmodDef_66 a ∈ coreArithmeticDef_62 (ZMod p) s :=
  supp_iff_lem_4.2 (Finsupp.support_mapRange.trans h)
theorem combinatorics_graph_ne_zero_lem_402 (g : MatrixLinearNs806 p j) (l : ℕ) : (IsSubmoduleIffPred g).1 (Finsupp.single l 1) = zmodZmodDef_66 (matrix_linear_exists_lem g l) := by
  rw [← combinatorics_graph_eq_lem_410, zmod_eq_lem_800]
theorem matrix_linear_ne_zero_lem_426 (g : MatrixLinearNs806 p j) (l : ℕ) : zmodZmodDef_66 (matrix_linear_exists_lem g l) ≠ 0 := by
  rw [← combinatorics_graph_ne_zero_lem_402]
  simp
theorem combinatorics_graph_le_lem_556 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : MatrixLinearDigitsNs.ArtinGaloisNs846 (IsSubmoduleIffPred g) d :=
  ⟨fun l hl => by rw [combinatorics_graph_ne_zero_lem_402, matrix_linear_exists_lem, hg.1 l hl, zmod_eq_lem_800],
    fun l hl => by rw [combinatorics_graph_ne_zero_lem_402]; exact supp_iff_lem_4.1 (supp_zmod_mem_lem_4 (hg.2 l hl))⟩
theorem supp_iff_lem_18 {d d' : ℕ} (h : d ≤ d') : MatrixLinearNs2008 p d ≤ MatrixLinearNs2008 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

theorem zmod_iff_lem_84 : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18 ↔
    MatrixLinearDigitsNs.ArtinGaloisNs846 g d ∧ s ⊆ Finset.range d ∧ ComplexAnalyticNs18 = (coreArithmeticDef_62 (ZMod p) s).map (IsSubmoduleIffPred g).1.toLinearMap := by
  simp only [CombinatoricsGraphNs42, supp_mem_lem_50, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, combinatorics_graph_ne_zero_lem_402]
theorem combinatorics_graph_eq_lem_5020 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : CombinatoricsGraphNs42 g (Finset.range d) d (MatrixLinearNs2008 p d) :=
  zmod_iff_lem_84.2 ⟨hg, subset_rfl, (matrix_linear_eventually_lem_104 (combinatorics_graph_le_lem_556 hg)).symm⟩
theorem submodule_zmod_lt_lem_2 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : CombinatoricsGraphNs42 g ∅ d ⊥ := ⟨hg, Finset.empty_subset _, by simp⟩
theorem submodule_zmod_prop_lem (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {i : ℕ} (hi : i < d) :
    CombinatoricsGraphNs42 g {i} d (Submodule.span (ZMod p) {zmodZmodDef_66 (matrix_linear_exists_lem g i)}) := ⟨hg, by simpa using hi, by simp⟩
end MatrixLinearNs2036
open MatrixLinearNs2036

namespace CombinatoricsGraphNs42
theorem finrank_card_zmod_le_lem (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) : Module.finrank (ZMod p) ComplexAnalyticNs18 = s.card := by
  rw [(zmod_iff_lem_84.1 h).2.2, LinearEquiv.finrank_map_eq, finrank_card_supp_exists_lem]
theorem mono (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) {d' : ℕ} (hd : d ≤ d') : CombinatoricsGraphNs42 g s d' ComplexAnalyticNs18 :=
  ⟨abs_eq_lem_326 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩
theorem abs_eq_lem_14 (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) (h' : CombinatoricsGraphNs42 g s' d h_submodule_hyp_56) : CombinatoricsGraphNs42 g (s ∪ s') d (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) := by
  refine zmod_iff_lem_84.2 ⟨h.1, Finset.union_subset h.2.1 h'.2.1, ?_⟩
  rw [(zmod_iff_lem_84.1 h).2.2, (zmod_iff_lem_84.1 h').2.2, ← Submodule.map_sup, ← Finsupp.supported_union,
    ← Finset.coe_union]
theorem convex_measure_prop_lem_8 (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) (h' : CombinatoricsGraphNs42 g s' d h_submodule_hyp_56) : CombinatoricsGraphNs42 g (s ∩ s') d (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56) := by
  refine zmod_iff_lem_84.2 ⟨h.1, Finset.inter_subset_left.trans h.2.1, ?_⟩
  rw [(zmod_iff_lem_84.1 h).2.2, (zmod_iff_lem_84.1 h').2.2, ← Submodule.map_inf _ (IsSubmoduleIffPred g).1.injective,
    ← Finsupp.supported_inter, ← Finset.coe_inter]
theorem move (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g' d) (e : ∀ a, zmodZmodDef_66 a ∈ ComplexAnalyticNs18 ↔ zmodZmodDef_66 (g'.1 a) ∈ h_submodule_hyp_56) :
    CombinatoricsGraphNs42 (g' * g) s d h_submodule_hyp_56 := by
  refine zmod_iff_lem_84.2 ⟨matrix_linear_mem_lem_180 hg h.1, h.2.1, Submodule.ext fun v => ?_⟩
  obtain ⟨a, rfl⟩ := surj_supp_zmod_mem_lem (j := j) v
  obtain ⟨a, rfl⟩ := g'.1.surjective a
  rw [← e, (zmod_iff_lem_84.1 h).2.2, ← combinatorics_graph_eq_lem_410, map_mul]
  exact exists_congr fun x => and_congr_right fun _ => (IsSubmoduleIffPred g').1.injective.eq_iff.symm
end CombinatoricsGraphNs42

theorem combinatorics_graph_exists_of_submodule_zmod_lem_2 {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d : ℕ} (h : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (h' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d) :
    ∃ (g : MatrixLinearNs806 p j) (s s' : Finset ℕ), CombinatoricsGraphNs42 g s d ComplexAnalyticNs18 ∧ CombinatoricsGraphNs42 g s' d h_submodule_hyp_56 ∧ CombinatoricsGraphNs42 g (s ∪ s') d (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) ∧
      CombinatoricsGraphNs42 g (s ∩ s') d (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56) := by
  obtain ⟨k, s, s', hk, hs, hs', e, e'⟩ := matrix_linear_exists_of_submodule_lem_28 h h'
  obtain ⟨g, rfl, hg⟩ := convex_measure_prop_lem_20 (j := j) hk
  have a := zmod_iff_lem_84.2 ⟨hg, hs, e⟩
  have a' := zmod_iff_lem_84.2 ⟨hg, hs', e'⟩
  exact ⟨g, s, s', a, a', a.abs_eq_lem_14 a', a.convex_measure_prop_lem_8 a'⟩
theorem combinatorics_graph_exists_of_submodule_zmod_lem {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d : ℕ} (h : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) :
    ∃ (g : MatrixLinearNs806 p j) (s : Finset ℕ), CombinatoricsGraphNs42 g s d ComplexAnalyticNs18 :=
  let ⟨g, s, _, a, _⟩ := combinatorics_graph_exists_of_submodule_zmod_lem_2 (j := j) h h
  ⟨g, s, a⟩

namespace MatrixLinearNs2036
theorem combinatorics_graph_exists_of_supp_lem (h : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) (matrix_det_le_of_cont_lem : a.support ⊆ Finset.range d) :
    ∃ (g : MatrixLinearNs806 p j) (s : Finset ℕ) (i : ℕ), CombinatoricsGraphNs42 g s d ComplexAnalyticNs18 ∧ i < d ∧ matrix_linear_exists_lem g i = a := by
  obtain ⟨g, s, s', hs, hs', -⟩ := combinatorics_graph_exists_of_submodule_zmod_lem_2 (j := j) (h_submodule_hyp_56 := Submodule.span (ZMod p) {zmodZmodDef_66 a}) h
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (supp_zmod_mem_lem_4 matrix_det_le_of_cont_lem)))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hs'.finrank_card_zmod_le_lem.symm.trans (finrank_span_singleton ha))
  have hi : i < d := by simpa using hs'.2.1
  have line : Submodule.span (ZMod p) {zmodZmodDef_66 a} = Submodule.span (ZMod p) {zmodZmodDef_66 (matrix_linear_exists_lem g i)} := by simpa using hs'.2.2
  obtain ⟨v, rfl⟩ := g.1.surjective a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line.le (Submodule.mem_span_singleton_self _))
  have core_arithmetic_eq_lem_15176 : zmodZmodDef_66 v = c • Finsupp.single i 1 := (IsSubmoduleIffPred g).1.injective (by rw [combinatorics_graph_eq_lem_410, map_smul, combinatorics_graph_ne_zero_lem_402, hc])
  have unit : IsUnit (1 + Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (v - convexMeasureDef_40 i)) := by
    have : zmodZmodDef_58 p 0 (v i) = c := by simpa [combinatorics_graph_eq_lem_4262] using congrArg (· i) core_arithmetic_eq_lem_15176
    rw [prime_zmod_iff_lem_2]
    simpa [this] using fun e => ha (by rw [← hc, e, zero_smul])
  have fin : ∀ l, d ≤ l → Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (by omega)
  let k := matrixLinearDef_462 _ _ unit (eventually_atTop.2 ⟨d, fin⟩)
  have hk : MatrixLinearDigitsNs.ArtinGaloisNs846 k d := matrix_linear_prop_lem_632 _ _ fin
    (sub_mem (matrix_linear_mem_lem_984 hs.1 (supp_iff_lem_4.2 matrix_det_le_of_cont_lem)) (supp_mem_lem_20 (Finset.mem_range.2 hi)))
  have self : matrix_linear_exists_lem (g * k) i = g.1 v := congrArg g.1 (by simp [k, matrix_linear_eq_lem_7828])
  have other : ∀ l ≠ i, matrix_linear_exists_lem (g * k) l = matrix_linear_exists_lem g l := fun l hl => congrArg g.1 (by
    simp [k, matrix_linear_eq_lem_7828, Finsupp.single_eq_of_ne hl.symm])
  refine ⟨g * k, s, i, ⟨matrix_linear_mem_lem_180 hs.1 hk, hs.2.1, ?_⟩, hi, self⟩
  rw [hs.2.2, Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
    iSup_image, iSup_image]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [self, line]
  · rw [other l hl]

theorem matrix_exists_lem_84 (h : CombinatoricsGraphNs42 g s d ComplexAnalyticNs18) (h' : CombinatoricsGraphNs42 g' s' d ComplexAnalyticNs18) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧ (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → zmodZmodDef_58 p 0 (M α β) = 0) ∧
      ∀ α, matrix_linear_exists_lem g' (π α) = ∑ β, M α β • matrix_linear_exists_lem g β := by
  have card : ∀ t ⊆ Finset.range d, Fintype.card {α : Fin d // (α : ℕ) ∈ t} = t.card := fun t ht => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun α => ⟨α.1, α.2⟩, fun l => ⟨⟨l, Finset.mem_range.1 (ht l.2)⟩, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : {α : Fin d // (α : ℕ) ∈ s} ≃ {α : Fin d // (α : ℕ) ∈ s'} := Fintype.equivOfCardEq (by
    rw [card s h.2.1, card s' h'.2.1, ← h.finrank_card_zmod_le_lem, ← h'.finrank_card_zmod_le_lem])
  have hk := matrix_linear_mem_lem_180 (matrix_linear_eq_lem_6340 h.1) h'.1
  have back : ∀ a, g.1 ((g⁻¹ * g').1 a) = g'.1 a := fun a => g.1.apply_symm_apply _
  refine ⟨e.extendSubtype, _, matrix_eq_lem_2788 hk e.extendSubtype,
    fun α => ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ => ?_, fun α => ?_⟩
  · have mem : zmodZmodDef_66 (matrix_linear_exists_lem g' (e.extendSubtype α)) ∈ ComplexAnalyticNs18 :=
      h'.2.2.ge (Submodule.subset_span ⟨_, e.extendSubtype_mem α hα, rfl⟩)
    obtain ⟨x, hx, ex⟩ := (zmod_iff_lem_84.1 h).2.2.le mem
    rw [matrix_linear_exists_lem, ← back, ← combinatorics_graph_eq_lem_410] at ex
    rw [(IsSubmoduleIffPred g).1.injective ex] at hx
    exact Finsupp.notMem_support_iff.1 fun hm => hβ (supp_iff_lem_4.1 hx hm)
  · rw [matrix_linear_exists_lem, ← back, matrix_supp_eq_of_sum_lem (matrix_linear_le_lem_780 hk (supp_mem_lem_20 (Finset.mem_range.2 (e.extendSubtype α).2))), map_sum]
    simp only [map_smul, Matrix.of_apply]

theorem supp_iff_lem_28 {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) : ∃ (g : MatrixLinearNs806 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, matrix_linear_exists_lem g l = convexMeasureDef_40 l) ∧ matrix_linear_exists_lem g i = convexMeasureDef_40 i ∧
    (∀ l, (matrix_linear_exists_lem g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d → CombinatoricsGraphNs42 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ MatrixLinearNs2008 p d) := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 :=
    ⟨(Finset.range d₀).filter fun l => φ (Finsupp.single l 1) ≠ 0, fun l => by
      simpa using fun h => lt_of_not_ge fun hl => h (hd₀ l hl)⟩
  obtain ⟨i, hi⟩ : ∃ i, φ (Finsupp.single i 1) ≠ 0 := by
    by_contra! h
    exact hφ.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l))
  let c : ℕ → ZMod p := fun l => if l = i then 0 else -(φ (Finsupp.single l 1) / φ (Finsupp.single i 1))
  let ψ := Finsupp.linearCombination (ZMod (p ^ (j + 1))) fun l => ((c l).val : ZMod (p ^ (j + 1)))
  have hψ : ∀ l, ψ (convexMeasureDef_40 l) = (c l).val := fun l => by simp [ψ]
  have zero : ∀ l ∉ t, ψ (convexMeasureDef_40 l) = 0 := fun l hl => by simp [hψ, c, not_not.1 (mt (ht l).2 hl)]
  have self : ψ (convexMeasureDef_40 i) = 0 := by simp [hψ, c]
  have log_eventually_lem_8 : ∀ d, t ⊆ Finset.range d → ∀ l, d ≤ l → ψ (convexMeasureDef_40 l) = 0 := fun d hd l hl =>
    zero l fun h => (Finset.mem_range.1 (hd h)).not_ge hl
  let g := matrixLinearDef_462 ψ (convexMeasureDef_40 i) (by simp [self]) (eventually_atTop.2 ⟨_, log_eventually_lem_8 _ t.subset_range_sup_succ⟩)
  have hg : ∀ l, matrix_linear_exists_lem g l = convexMeasureDef_40 l + ψ (convexMeasureDef_40 l) • convexMeasureDef_40 i := fun l => matrix_linear_eq_lem_7828 _ _ _
  have gi : matrix_linear_exists_lem g i = convexMeasureDef_40 i := by rw [hg, self, zero_smul, add_zero]
  refine ⟨g, i, t, (ht i).2 hi, ht, fun l hl => by rw [hg, zero l hl, zero_smul, add_zero], gi, fun l => ?_,
    fun d hd => ?_⟩
  · rw [hg]
    exact supp_iff_lem_4.1 (add_mem (supp_mem_lem_20 (by simp)) (Submodule.smul_mem _ _ (supp_mem_lem_20 (by simp))))
  have core_arithmetic_prop_lem_2620 : MatrixLinearDigitsNs.ArtinGaloisNs846 g d := matrix_linear_prop_lem_632 _ _ (log_eventually_lem_8 d hd) (supp_mem_lem_20 (hd ((ht i).2 hi)))
  have val : ∀ x, φ ((IsSubmoduleIffPred g).1 x) = x i * φ (Finsupp.single i 1) := fun x => by
    refine LinearMap.congr_fun (f := φ ∘ₗ (IsSubmoduleIffPred g).1.toLinearMap)
      (g := (Finsupp.lapply i).smulRight (φ (Finsupp.single i 1))) (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_) x
    change φ ((IsSubmoduleIffPred g).1 (Finsupp.single l 1)) = Finsupp.single l (1 : ZMod p) i • φ (Finsupp.single i 1)
    rw [combinatorics_graph_ne_zero_lem_402, hg, zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_800, zmod_eq_lem_800, hψ, zmod_eq_lem_670, map_add, map_smul]
    rcases eq_or_ne l i with rfl | hl
    · simp [c]
    · simp [c, hl, hi, Finsupp.single_eq_of_ne hl.symm]
  refine zmod_iff_lem_84.2 ⟨core_arithmetic_prop_lem_2620, Finset.erase_subset _ _, Submodule.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (IsSubmoduleIffPred g).1.surjective y
  rw [Submodule.mem_inf, LinearMap.mem_ker, val, mul_eq_zero_iff_right hi]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨x, supp_iff_lem_4.2 (Finset.subset_erase.2 ⟨supp_iff_lem_4.1 (matrix_linear_mem_lem_984 (combinatorics_graph_le_lem_556 core_arithmetic_prop_lem_2620) h₂), ?_⟩), rfl⟩,
    fun ⟨x', hx', e⟩ => ?_⟩
  · exact Finsupp.notMem_support_iff.2 h₁
  · obtain rfl : x' = x := (IsSubmoduleIffPred g).1.injective e
    have := Finset.subset_erase.1 (supp_iff_lem_4.1 hx')
    exact ⟨Finsupp.notMem_support_iff.1 this.2, matrix_linear_le_lem_780 (combinatorics_graph_le_lem_556 core_arithmetic_prop_lem_2620) (supp_iff_lem_4.2 this.1)⟩
end MatrixLinearNs2036

end PlacedTensorLiouville.MatrixLinearNs370
