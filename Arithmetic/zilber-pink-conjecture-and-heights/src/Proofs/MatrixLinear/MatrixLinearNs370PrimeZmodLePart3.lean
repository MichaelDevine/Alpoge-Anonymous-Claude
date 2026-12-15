module
public import Proofs.ConvexMeasure.WittSubspaceNs122SuppNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsAbsZmodEqZeroPred)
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
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}
namespace MatrixLinearNs580
theorem prime_zmod_le_lem_6 : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem zmod_eq_lem_1094 (n : ℕ) (hn : n < p) : zmodZmodDef_58 p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow j.succ_ne_zero p)
  simp [zmodZmodDef_58, ZMod.val_natCast, Nat.mod_eq_of_lt this]
theorem zmod_eq_lem_748 (c : ZMod p) : zmodZmodDef_58 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [zmod_eq_lem_1094 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]
theorem zmod_eq_lem_800 (l : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) = Finsupp.single l 1 := by
  simpa [zmodZmodDef_66, convexMeasureDef_40] using
    congrArg (Finsupp.single l) (zmod_eq_lem_1094 (p := p) (j := j) 1 (Fact.out : p.Prime).one_lt)
theorem zmod_eq_lem_568 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a + b) = zmodZmodDef_66 a + zmodZmodDef_66 b :=
  Finsupp.ext fun l => by simp [zmodZmodDef_66, zmod_eq_lem_190]
theorem matrix_linear_exists_of_zmod_lem_8 (c : ZMod (p ^ (j + 1))) (a : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (c • a) = zmodZmodDef_58 p 0 c • zmodZmodDef_66 a :=
  Finsupp.ext fun l => by simp [zmodZmodDef_66, zmod_le_lem_16]
theorem zmod_exists_lem_34 (d : ArtinGaloisStruct14 p) : ∃ a : IsSubmoduleIffPred42 p j, zmodZmodDef_66 a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp),
    Finsupp.ext fun l => by
      rw [zmodZmodDef_66, Finsupp.mapRange_apply, Finsupp.mapRange_apply]; exact zmod_eq_lem_748 _⟩
theorem matrix_linear_eq_lem_11928 (g : MatrixLinearNs806 p j) : ∃ c : MatrixLinearNs2728 p, ∀ a, c.1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a) := by
  obtain ⟨b, -, hb, -⟩ := surj_zmod_exists_lem (p := p) (n := j)
  exact ⟨⟨(b g).1, (b g).2⟩, hb g⟩
omit [Fact p.Prime] in
theorem matrix_linear_ne_zero_lem_858 (l : ℕ) : matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) l = convexMeasureDef_40 l := rfl
theorem matrix_linear_ne_zero_lem_426 (g : MatrixLinearNs806 p j) (i : ℕ) : zmodZmodDef_66 (matrix_linear_exists_lem g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_11928 g
  rw [matrix_linear_exists_lem, ← hc, zmod_eq_lem_800]
  exact (LinearEquiv.map_ne_zero_iff _).2 (Finsupp.single_ne_zero.2 one_ne_zero)
theorem lin_indep_zmod_prop_lem_8 {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : ArtinGaloisStruct14 p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := Finsupp.ext_iff.1 hst i
  have h2 := Finsupp.ext_iff.1 hst i'
  simp [h, Ne.symm h] at h1 h2
  exact ⟨h1, h2⟩
theorem matrix_linear_lt_lem_92 {i : ℕ} {a : IsSubmoduleIffPred42 p j} (ha : ¬ IsSuppSubsetPred2 p i (zmodZmodDef_66 a)) :
    ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g i = a ∧ ∀ l < i, matrix_linear_exists_lem g l = convexMeasureDef_40 l := by
  let v : Fin (i + 1) → IsSubmoduleIffPred42 p j := Fin.snoc (fun k : Fin i => convexMeasureDef_40 k) a
  have core_arithmetic_eq_lem_15176 : (fun k => zmodZmodDef_66 (v k)) =
      Fin.snoc (fun k : Fin i => (Finsupp.single (k : ℕ) 1 : ArtinGaloisStruct14 p)) (zmodZmodDef_66 a) := by
    funext k
    exact Fin.lastCases (by simp [v]) (fun k => by simp [v, zmod_eq_lem_800]) k
  have indep : LinearIndependent (ZMod p) fun k => zmodZmodDef_66 (v k) := by
    rw [core_arithmetic_eq_lem_15176, linearIndependent_finSnoc]
    refine ⟨Finsupp.basisSingleOne.linearIndependent.comp (fun k : Fin i => (k : ℕ))
      Fin.val_injective,
      fun mem => ha (Finset.coe_subset.1 ((Finsupp.mem_supported _ _).1
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
          Finsupp.single_mem_supported _ _ (by simp)) mem)))⟩
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem_2 v indep Fin.valEmbedding
  refine ⟨g, ?_, fun l hl => ?_⟩
  · simpa [v] using hg (Fin.last i)
  · have := hg (Fin.castSucc ⟨l, hl⟩)
    simp only [v, Fin.snoc_castSucc] at this
    exact this
theorem matrix_linear_iff_lem_106 {d : ArtinGaloisStruct14 p} : IsSuppSubsetPred2 p 0 d ↔ d = 0 := by
  simp [IsSuppSubsetPred2, Finset.subset_empty]
theorem matrix_linear_exists_lem_570 {i : ℕ} {d : ArtinGaloisStruct14 p} (h : ¬ IsSuppSubsetPred2 p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [IsSuppSubsetPred2])
theorem matrix_linear_eq_lem_1358 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g 0 = a := by
  obtain ⟨g, hg, -⟩ := matrix_linear_lt_lem_92 (i := 0) (a := a) (by rwa [matrix_linear_iff_lem_106])
  exact ⟨g, hg⟩
theorem supp_eventually_lem_10 {R : Type} [Zero R] (a : ℕ →₀ R) :
    ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  eventually_atTop.2 ⟨a.support.sup id + 1, fun _ hn _ hx =>
    Finset.mem_range.2 ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)).trans_le hn)⟩
theorem submodule_zmod_eventually_of_supp_lem {d : ArtinGaloisStruct14 p} {n : ℕ} (h : d.support ⊆ Finset.range n) :
    Submodule.span (ZMod p) {d} ≤ MatrixLinearNs2008 p n :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 h))
theorem submodule_zmod_eventually_lem (d : ArtinGaloisStruct14 p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ MatrixLinearNs2008 p n :=
  (supp_eventually_lem_10 d).mono fun _ h => submodule_zmod_eventually_of_supp_lem h
theorem matrix_linear_eventually_lem_150 (i : ℕ) : MatrixLinearNs2146 p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, eventually_atTop.2 ⟨i + 1, fun n hn => ?_⟩⟩
  · have := LinearMap.congr_fun h (Finsupp.single i 1)
    simp at this
  · simp [e, Finsupp.single_apply]
    omega
theorem sum_exists_lem_64 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : ∃ φ : PolynomialRingsNs232 p, MatrixLinearNs2146 p φ ∧ φ d ≠ 0 := by
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
  exact ⟨Finsupp.lapply l, matrix_linear_eventually_lem_150 l, by simpa using hl⟩
theorem MatrixLinearNs2146.matrix_linear_eventually_lem {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  eventually_forall_ge_atTop.2 hφ.2
private theorem core_arithmetic_eq_zero_of_nat_deg_lem {φ : PolynomialRingsNs232 p} {i : ℕ} (hφ : IsAbsZmodEqZeroPred p i φ) {d : ArtinGaloisStruct14 p}
    (hd : d.support ⊆ Finset.range i) : φ d = 0 := by
  rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun k hk => by
    rw [← Finsupp.smul_single_one, map_smul, hφ k (Finset.mem_range.1 (hd hk)), _root_.smul_zero]
theorem matrix_linear_eq_lem_8322 {g : MatrixLinearNs806 p j} {i : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g i) {c : MatrixLinearNs2728 p}
    (hc : ∀ a, c.1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a))
    {φ : PolynomialRingsNs232 p} (hφ : IsAbsZmodEqZeroPred p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have key : φ ∘ₗ c.1.toLinearMap = φ := Finsupp.lhom_ext fun l b => by
    show φ (c.1 (Finsupp.single l b)) = φ (Finsupp.single l b)
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul]
    congr 1
    rw [show c.1 (Finsupp.single l 1) = zmodZmodDef_66 (g.1 (convexMeasureDef_40 l)) by rw [← hc, zmod_eq_lem_800]]
    rcases lt_or_ge l i with hl | hl
    · rw [hφ l hl]
      exact core_arithmetic_eq_zero_of_nat_deg_lem hφ (Finsupp.support_mapRange.trans (hg.2 l hl))
    · rw [show (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) = Finsupp.single l 1 from rfl, hg.1 l hl]
      exact congrArg φ (zmod_eq_lem_800 l)
  exact LinearMap.ext fun v => by simpa using (LinearMap.congr_fun key (c.1.symm v)).symm
def primeAbsDef (j : ℕ) : OnePoint (ZMod p) → IsSubmoduleIffPred42 p j
  | OnePoint.infty => convexMeasureDef_40 1
  | (s : ZMod p) => convexMeasureDef_40 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • convexMeasureDef_40 1
def primeAbsDef_2 (j : ℕ) : OnePoint (ZMod p) → IsSubmoduleIffPred42 p j
  | OnePoint.infty => convexMeasureDef_40 0
  | (_ : ZMod p) => convexMeasureDef_40 1
omit [Fact p.Prime] in
theorem prime_abs_zmod_eq_lem (v : OnePoint (ZMod p)) : artinGaloisDef_1418 (primeAbsDef j v) = absZmodDef_14 (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    show sum_eq_lem_32 _ convexMeasureDef_470 (convexMeasureDef_40 0 + _ • convexMeasureDef_40 1) = _
    rw [zmod_eq_lem_1160, norm_eq_lem_112]
    rfl
omit [Fact p.Prime] in
theorem zmod_lt_lem_42 (v : OnePoint (ZMod p)) :
    artinGaloisDef_1418 (primeAbsDef_2 j v) = absZmodDef_26 (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl
theorem matrix_linear_eq_of_zmod_lem_36 (v : OnePoint (ZMod p)) :
    zmodZmodDef_66 (primeAbsDef j v) = absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  induction v using OnePoint.rec with
  | infty => exact zmod_eq_lem_800 1
  | coe s =>
    show zmodZmodDef_66 (convexMeasureDef_40 0 + _ • convexMeasureDef_40 1) = Finsupp.single 0 1 + s • Finsupp.single 1 1
    rw [zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_800, zmod_eq_lem_800, zmod_eq_lem_748]
omit [Fact p.Prime] in
theorem supp_subset_of_zmod_lem (v : OnePoint (ZMod p)) :
    (primeAbsDef j v).support ⊆ Finset.range 2 ∧ (primeAbsDef_2 j v).support ⊆ Finset.range 2 := by
  have h : ∀ a : IsSubmoduleIffPred42 p j, (∀ x, 2 ≤ x → a x = 0) → a.support ⊆ Finset.range 2 :=
    fun a h x hx => Finset.mem_range.2 (by_contra fun hx2 =>
      (Finsupp.mem_support_iff.1 hx) (h x (by omega)))
  have n0 : ∀ x, 2 ≤ x → (0 : ℕ) ≠ x ∧ (1 : ℕ) ≠ x := fun x hx => ⟨by omega, by omega⟩
  induction v using OnePoint.rec <;>
    exact ⟨h _ fun x hx => by simp [primeAbsDef, n0 x hx], h _ fun x hx => by simp [primeAbsDef_2, n0 x hx]⟩
theorem submodule_zmod_eq_lem_14 (v : OnePoint (ZMod p)) :
    ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g 0 = primeAbsDef j v ∧ matrix_linear_exists_lem g 1 = primeAbsDef_2 j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have indep : LinearIndependent (ZMod p) fun k => zmodZmodDef_66 (![primeAbsDef j v, primeAbsDef_2 j v] k) := by
    rw [show (fun k => zmodZmodDef_66 (![primeAbsDef j v, primeAbsDef_2 j v] k)) = ![zmodZmodDef_66 (primeAbsDef j v), zmodZmodDef_66 (primeAbsDef_2 j v)]
      from funext fun k => by fin_cases k <;> rfl]
    induction v using OnePoint.rec with
    | infty => simpa [primeAbsDef, primeAbsDef_2, zmod_eq_lem_800] using lin_indep_zmod_prop_lem_8 (p := p) one_ne_zero
    | coe c =>
      rw [LinearIndependent.pair_iff, matrix_linear_eq_of_zmod_lem_36 (j := j) (c : OnePoint (ZMod p))]
      intro s t hst
      have h0 := Finsupp.ext_iff.1 hst 0
      have h1 := Finsupp.ext_iff.1 hst 1
      simp [absZmodDef_44, primeAbsDef_2, zmod_eq_lem_800] at h0 h1
      subst h0
      simpa using h1
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem_2 _ indep Fin.valEmbedding
  have matrixLinearDef_936 : matrix_linear_exists_lem g 0 = primeAbsDef j v := hg 0
  have g1 : matrix_linear_exists_lem g 1 = primeAbsDef_2 j v := hg 1
  refine ⟨g, matrixLinearDef_936, g1, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    matrixLinearDef_936, g1, matrix_linear_ne_zero_lem_858]
  induction v using OnePoint.rec with
  | infty => exact congrArg _ (Set.pair_comm _ _)
  | coe s =>
    show Submodule.span _ {convexMeasureDef_40 0 + _ • convexMeasureDef_40 1, convexMeasureDef_40 1} = _
    apply le_antisymm <;>
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨Submodule.mem_span_pair.2 ?_, Submodule.subset_span (by simp)⟩
    · exact ⟨1, _, by rw [one_smul]⟩
    · exact ⟨1, -_, by rw [one_smul, neg_smul, add_neg_cancel_right]⟩
end MatrixLinearNs580
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
