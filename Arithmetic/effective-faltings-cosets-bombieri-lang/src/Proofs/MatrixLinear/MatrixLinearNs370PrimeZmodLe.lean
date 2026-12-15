module

public import Proofs.ConvexMeasure.MatrixLinearNs370SuppNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

namespace MatrixLinearNs580

theorem prime_zmod_le_lem_6 : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem zmod_eq_lem_1094 (n : ℕ) (hn : n < p) : zmodZmodDef_58 p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [zmodZmodDef_58, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one]

theorem zmod_eq_lem_748 (c : ZMod p) : zmodZmodDef_58 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [zmod_eq_lem_1094 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]

theorem zmod_eq_lem_800 (l : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j) = Finsupp.single l 1 := by
  have one : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    simpa using zmod_eq_lem_1094 (j := j) 1 (Fact.out : p.Prime).one_lt
  rw [zmodZmodDef_66, Finsupp.mapRange_single, one]

theorem zmod_eq_lem_568 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a + b) = zmodZmodDef_66 a + zmodZmodDef_66 b :=
  Finsupp.ext fun l => zmod_eq_lem_190 (a l) (b l)

theorem matrix_linear_exists_of_zmod_lem_8 (c : ZMod (p ^ (j + 1))) (a : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (c • a) = zmodZmodDef_58 p 0 c • zmodZmodDef_66 a :=
  Finsupp.ext fun l => zmod_le_lem_16 c (a l)

theorem zmod_exists_lem_34 (d : ArtinGaloisStruct14 p) : ∃ a : IsSubmoduleIffPred42 p j, zmodZmodDef_66 a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => zmod_eq_lem_748 (d l)⟩

theorem matrix_linear_eq_lem_11928 (g : MatrixLinearNs806 p j) : ∃ c : MatrixLinearNs2728 p, ∀ a, c.1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a) :=
  let ⟨b, _, hb, _⟩ := surj_zmod_exists_lem (p := p) (n := j)
  ⟨⟨(b g).1, (b g).2⟩, hb g⟩

omit [Fact p.Prime] in
theorem matrix_linear_ne_zero_lem_858 (l : ℕ) : matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) l = convexMeasureDef_40 l := rfl

theorem matrix_linear_ne_zero_lem_426 (g : MatrixLinearNs806 p j) (i : ℕ) : zmodZmodDef_66 (matrix_linear_exists_lem g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_11928 g
  rw [← hc, zmod_eq_lem_800]
  simp

theorem lin_indep_zmod_prop_lem_8 {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : ArtinGaloisStruct14 p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e₁ := DFunLike.congr_fun e i
  have e₂ := DFunLike.congr_fun e i'
  simp [h, h.symm] at e₁ e₂
  exact ⟨e₁, e₂⟩

theorem matrix_linear_lt_lem_92 {i : ℕ} {a : IsSubmoduleIffPred42 p j} (ha : ¬ IsSuppSubsetPred2 p i (zmodZmodDef_66 a)) :
    ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g i = a ∧ ∀ l < i, matrix_linear_exists_lem g l = convexMeasureDef_40 l := by
  have ind : LinearIndependent (ZMod p) fun l : Fin (i + 1) =>
      zmodZmodDef_66 ((Fin.snoc (fun l : Fin i => convexMeasureDef_40 l) a : Fin (i + 1) → IsSubmoduleIffPred42 p j) l) := by
    have e := Fin.comp_snoc (zmodZmodDef_66 : IsSubmoduleIffPred42 p j → ArtinGaloisStruct14 p) (fun l : Fin i => convexMeasureDef_40 l) a
    rw [← Function.comp_def zmodZmodDef_66, e, linearIndependent_finSnoc]
    simp only [Function.comp_def, zmod_eq_lem_800]
    refine ⟨(Finsupp.basisSingleOne (R := ZMod p)).linearIndependent.comp Fin.val Fin.val_injective, fun h => ha ?_⟩
    have le : Submodule.span (ZMod p) (Set.range fun l : Fin i => (Finsupp.single l 1 : ArtinGaloisStruct14 p)) ≤ MatrixLinearNs2008 p i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
    exact Finset.coe_subset.1 (le h)
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem_2 _ ind Fin.valEmbedding
  exact ⟨g, by simpa using hg (Fin.last i), fun l hl =>
    (hg (Fin.castSucc ⟨l, hl⟩)).trans (by rw [Fin.snoc_castSucc])⟩

theorem matrix_linear_iff_lem_106 {d : ArtinGaloisStruct14 p} : IsSuppSubsetPred2 p 0 d ↔ d = 0 := by simp [IsSuppSubsetPred2]

theorem matrix_linear_exists_lem_570 {i : ℕ} {d : ArtinGaloisStruct14 p} (h : ¬ IsSuppSubsetPred2 p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [IsSuppSubsetPred2])

theorem matrix_linear_eq_lem_1358 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g 0 = a :=
  (matrix_linear_lt_lem_92 (i := 0) (by rwa [matrix_linear_iff_lem_106])).imp fun _ h => h.1

theorem supp_eventually_lem_10 {R : Type} [Zero R] (a : ℕ →₀ R) : ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  (eventually_gt_atTop (a.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)

theorem submodule_zmod_eventually_of_supp_lem {d : ArtinGaloisStruct14 p} {n : ℕ} (h : d.support ⊆ Finset.range n) : Submodule.span (ZMod p) {d} ≤ MatrixLinearNs2008 p n := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Finset.coe_subset.2 h

theorem submodule_zmod_eventually_lem (d : ArtinGaloisStruct14 p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ MatrixLinearNs2008 p n :=
  (supp_eventually_lem_10 d).mono fun _ => submodule_zmod_eventually_of_supp_lem

theorem sum_exists_lem_64 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : ∃ φ : PolynomialRingsNs232 p, MatrixLinearNs2146 p φ ∧ φ d ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  refine ⟨Finsupp.lapply i, ⟨fun e => hi ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩, hi⟩
  · exact DFunLike.congr_fun e d
  · simp [e, hn.ne']

theorem matrix_linear_eventually_lem_150 (i : ℕ) : MatrixLinearNs2146 p (Finsupp.lapply i) := by
  refine ⟨fun e => ?_, (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
  simpa using DFunLike.congr_fun e (Finsupp.single i 1)

theorem MatrixLinearNs2146.matrix_linear_eventually_lem {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  let ⟨n, hn⟩ := eventually_atTop.1 hφ.2
  (eventually_ge_atTop n).mono fun _ hd i hi => hn i (hd.trans hi)

theorem matrix_linear_eq_lem_8322 {g : MatrixLinearNs806 p j} {i : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g i) {c : MatrixLinearNs2728 p} (hc : ∀ a, c.1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a))
    {φ : PolynomialRingsNs232 p} (hφ : IsAbsZmodEqZeroPred p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have matrix_det_eq_lem_252 : ∀ d : ArtinGaloisStruct14 p, d.support ⊆ Finset.range i → φ d = 0 := fun d hd => by
    rw [← d.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    beta_reduce
    rw [← Finsupp.smul_single_one, φ.map_smul, hφ l (Finset.mem_range.1 (hd hl)), smul_eq_mul, mul_zero]
  have e : φ ∘ₗ c.1.toLinearMap = φ := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    change φ (c.1 (Finsupp.single l 1)) = φ (Finsupp.single l 1)
    rw [← zmod_eq_lem_800 (j := j), hc]
    rcases lt_or_ge l i with hl | hl
    · rw [matrix_det_eq_lem_252 (zmodZmodDef_66 (matrix_linear_exists_lem g l)) (Finsupp.support_mapRange.trans (hg.2 l hl)), zmod_eq_lem_800, hφ l hl]
    · rw [hg.1 l hl]
  refine LinearMap.ext fun d => ?_
  simpa using (DFunLike.congr_fun e (c.1.symm d)).symm

def primeAbsDef (j : ℕ) : OnePoint (ZMod p) → IsSubmoduleIffPred42 p j
  | OnePoint.infty => convexMeasureDef_40 1
  | (s : ZMod p) => convexMeasureDef_40 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • convexMeasureDef_40 1
def primeAbsDef_2 (j : ℕ) : OnePoint (ZMod p) → IsSubmoduleIffPred42 p j
  | OnePoint.infty => convexMeasureDef_40 0
  | (_ : ZMod p) => convexMeasureDef_40 1

omit [Fact p.Prime] in
theorem prime_abs_zmod_eq_lem (v : OnePoint (ZMod p)) : artinGaloisDef_1418 (primeAbsDef j v) = absZmodDef_14 (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 1)) v := by
  cases v with
  | infty => rfl
  | coe s => exact (zmod_eq_lem_1160 convexMeasureDef_470 _ _).trans (by rw [norm_eq_lem_112]; rfl)

omit [Fact p.Prime] in
theorem zmod_lt_lem_42 (v : OnePoint (ZMod p)) : artinGaloisDef_1418 (primeAbsDef_2 j v) = absZmodDef_26 (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 1)) v := by
  cases v <;> rfl

theorem matrix_linear_eq_of_zmod_lem_36 (v : OnePoint (ZMod p)) :
    zmodZmodDef_66 (primeAbsDef j v) = absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  cases v with
  | infty => exact zmod_eq_lem_800 1
  | coe s => exact (zmod_eq_lem_568 _ _).trans (by rw [matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_748, zmod_eq_lem_800, zmod_eq_lem_800]; rfl)

omit [Fact p.Prime] in
theorem supp_subset_of_zmod_lem (v : OnePoint (ZMod p)) :
    (primeAbsDef j v).support ⊆ Finset.range 2 ∧ (primeAbsDef_2 j v).support ⊆ Finset.range 2 := by
  have s : ∀ l < 2, (convexMeasureDef_40 l : IsSubmoduleIffPred42 p j).support ⊆ Finset.range 2 := fun l hl =>
    Finsupp.support_single_subset.trans (by simpa using hl)
  cases v with
  | infty => exact ⟨s 1 one_lt_two, s 0 two_pos⟩
  | coe c =>
    exact ⟨Finsupp.support_add.trans (Finset.union_subset (s 0 two_pos) (Finsupp.support_smul.trans (s 1 one_lt_two))),
      s 1 one_lt_two⟩

theorem submodule_zmod_eq_lem_14 (v : OnePoint (ZMod p)) : ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g 0 = primeAbsDef j v ∧ matrix_linear_exists_lem g 1 = primeAbsDef_2 j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have ind : LinearIndependent (ZMod p) fun l : Fin 2 => zmodZmodDef_66 ((![primeAbsDef j v, primeAbsDef_2 j v] : Fin 2 → IsSubmoduleIffPred42 p j) l) := by
    have e : (fun l : Fin 2 => zmodZmodDef_66 ((![primeAbsDef j v, primeAbsDef_2 j v] : Fin 2 → IsSubmoduleIffPred42 p j) l)) =
        ![zmodZmodDef_66 (primeAbsDef j v), zmodZmodDef_66 (primeAbsDef_2 j v)] := by
      ext1 l; fin_cases l <;> rfl
    rw [e, matrix_linear_eq_of_zmod_lem_36]
    cases v with
    | infty => simpa [absZmodDef_44, primeAbsDef_2, zmod_eq_lem_800] using lin_indep_zmod_prop_lem_8 (p := p) (one_ne_zero (α := ℕ))
    | coe s =>
      rw [LinearIndependent.pair_iff]
      intro a b e
      have e₁ := DFunLike.congr_fun e 0
      have e₂ := DFunLike.congr_fun e 1
      simp [absZmodDef_44, primeAbsDef_2, zmod_eq_lem_800] at e₁ e₂
      exact ⟨e₁, by simpa [e₁] using e₂⟩
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem_2 _ ind Fin.valEmbedding
  have h₀ : matrix_linear_exists_lem g 0 = primeAbsDef j v := hg 0
  have h₁ : matrix_linear_exists_lem g 1 = primeAbsDef_2 j v := hg 1
  refine ⟨g, h₀, h₁, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₀, h₁, matrix_linear_ne_zero_lem_858]
  cases v with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    refine Submodule.ext fun x => ?_
    simp only [Submodule.mem_span_pair, primeAbsDef, primeAbsDef_2]
    constructor <;> rintro ⟨a, b, rfl⟩
    · exact ⟨a, a * s.val + b, by module⟩
    · exact ⟨a, b - a * s.val, by module⟩

end MatrixLinearNs580

end PlacedTensorLiouville.MatrixLinearNs370
