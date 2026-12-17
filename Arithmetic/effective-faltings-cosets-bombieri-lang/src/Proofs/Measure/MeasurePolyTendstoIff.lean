module

public import Proofs.Measure.MeasurePolyMatrixDefs4
public import Proofs.Measure.MeasureSubmoduleLinearMap7
public import Proofs.Measure.MeasureIntegrableIntegralLe26

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033
open aux_sym_10020
variable {K : Type} [Field K] {I : Type} {𝒰 : Ultrafilter I} {M : I → aux_sym_3844.{0} K} {M' : aux_sym_3844.{0} K}
  {U : aux_sym_3844.AuxNs398 𝒰 M M'} {C : ℝ}

theorem i_inf_iff_lem_2 {x : ∀ i, (M i).F} {y : M'.F} :
    AuxNs2594 U x y ↔ ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.aux_sym_205 fun i => (x i).step b := by
  refine ⟨fun h => h (fun b => AuxStruct26.auxDef_2461 fun i => (x i).step b) fun _ _ => AuxStruct26.aux_iff_lem_449, fun h A hA a => ?_⟩
  obtain rfl : A = fun b => AuxStruct26.auxDef_2461 (M := fun i => (M i).toAuxStruct26) fun i => (x i).step b :=
    funext fun b => AuxStruct26.Sub.ext fun w => (hA b w).trans AuxStruct26.aux_iff_lem_449.symm
  exact h a

theorem AuxNs2594.aux_lem_392 {x : ∀ i, (M i).F} {y y' : M'.F} (h : AuxNs2594 U x y) (h' : AuxNs2594 U x y') : y = y' :=
  aux_sym_6440.ext (funext fun a => (i_inf_iff_lem_2.1 h a).trans (i_inf_iff_lem_2.1 h' a).symm)

theorem of_nnreal_lem_67 {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).AuxNs381 R) : AuxNs2532 𝒰 x :=
  fun _ hε => ⟨R, .of_forall fun i => by rw [(h i).aux_eq_lem_10710, dist_self]; exact hε.le⟩

theorem eventually_filter_le_of_finset_lem_3 {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, AuxNs2532 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).aux_decl_133 A) ≤ ε := by
  choose! A hA using fun j hj => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  linarith [aux_sym_6440.dist_le_of_nnreal_lem_30 (x j i) (Finset.le_sup (f := A) hj)]

theorem AuxNs2532.aux_sym_352 {x y : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) (hy : AuxNs2532 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux_decl_133 A) ≤ ε ∧ dist (y i) ((y i).aux_decl_133 A) ≤ ε := by
  obtain ⟨A, hA⟩ := eventually_filter_le_of_finset_lem_3 Finset.univ (x := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem AuxNs2532.aux_sym_9458 (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), aux_sym_2804 (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √C, hA.mono fun i hi => (dist_triangle _ ((x i).aux_decl_133 A) _).trans (add_le_add hi ?_)⟩
  exact ((aux_sym_6440.of_nnreal_lem_371 (x i) A).aux_le_lem_6447 A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) A.2)

theorem AuxNs2532.aux_exists_lem_240 (U : aux_sym_3844.AuxNs398 𝒰 M M') (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) :
    ∃ y, AuxNs2594 U x y := by
  obtain ⟨lim, h⟩ := (U.auxDef_1457 hC).aux_lem_17194 C hC
  exact ⟨lim x, i_inf_iff_lem_2.2 (h x x (hx.aux_sym_352 hx)).2.2⟩

theorem AuxNs2594.tendsto_nhds_lem_260 (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x x' : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) (hx' : AuxNs2532 𝒰 x')
    {y y' : M'.F} (h : AuxNs2594 U x y) (h' : AuxNs2594 U x' y') :
    Tendsto (fun i => aux_sym_6129 (x i) (x' i)) 𝒰 (𝓝 (aux_sym_6129 y y')) := by
  obtain ⟨lim, hlim⟩ := (U.auxDef_1457 hC).aux_lem_17194 C hC
  rw [h.aux_lem_392 (i_inf_iff_lem_2.2 (hlim x x (hx.aux_sym_352 hx)).2.2), h'.aux_lem_392 (i_inf_iff_lem_2.2 (hlim x' x' (hx'.aux_sym_352 hx')).2.2),
    (hlim x x' (hx.aux_sym_352 hx')).1]
  obtain ⟨B, hB⟩ := hx.aux_sym_9458 hC
  obtain ⟨B', hB'⟩ := hx'.aux_sym_9458 hC
  refine tendsto_nhds_lem_109 𝒰 (C := B * B') ((hB.and hB').mono fun i hi => (aux_le_lem_2748 _ _).trans ?_)
  exact mul_le_mul hi.1 hi.2 (aux_sym_6881 _) ((aux_sym_6881 _).trans hi.1)

theorem AuxNs2594.aux_le_lem_87 (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x x' : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) (hx' : AuxNs2532 𝒰 x')
    {y y' : M'.F} (h : AuxNs2594 U x y) (h' : AuxNs2594 U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  have lim := (((h.tendsto_nhds_lem_260 hC hx hx h).add (h'.tendsto_nhds_lem_260 hC hx' hx' h')).sub
    ((h.tendsto_nhds_lem_260 hC hx hx' h').const_mul 2)).sqrt
  simp only [aux_sym_2604, ← dist_lem, Real.sqrt_sq dist_nonneg] at lim
  exact le_of_tendsto lim hε

theorem AuxNs2594.smul {x : ∀ i, (M i).F} {y : M'.F} (h : AuxNs2594 U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    AuxNs2594 U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := by positivity
  refine i_inf_iff_lem_2.2 fun a => ?_
  simp only [aux_sym_6440.aux_sym_10291 hc]
  rw [i_inf_iff_lem_2.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · have hb' : b / c ∈ Set.Iio (a / c) := div_lt_div_of_pos_right hb hc'
    exact iInf₂_le_of_le (b / c) hb' le_rfl
  · have hb' : b * c ∈ Set.Iio a := (lt_div_iff₀ hc').1 hb
    refine iInf₂_le_of_le (b * c) hb' ?_
    rw [mul_div_cancel_right₀ _ hc'.ne']

theorem aux_lem_3224 {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.aux_sym_205 fun i => (x i).step a) = y.step a) :
    AuxNs2594 U x y := i_inf_iff_lem_2.2 fun a => by simpa only [h] using y.left a

theorem AuxNs2594.aux_eq_lem_13347 {x : ∀ i, (M i).F} {y : M'.F} (h : AuxNs2594 U x y) {R : ℕ} (hx : ∀ i, AuxNs2652 (x i) R) (a : ℝ) :
    (U.aux_sym_205 fun i => (x i).step a) = y.step a := by
  rw [i_inf_iff_lem_2.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => U.aux_lem_19382 fun i => (x i).anti (le_of_lt hb)) ?_
  have lt : ((⌈a⌉ - 1 : ℤ) : ℝ) < a := by
    push_cast
    linarith [Int.ceil_lt_add_one a]
  obtain ⟨b, hb, hba⟩ := exists_between lt
  have e : ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by exact_mod_cast hb, hba.le.trans (Int.le_ceil a)⟩
  refine iInf₂_le_of_le b hba (U.aux_lem_19382 fun i => ?_)
  rw [(hx i).1 b, (hx i).1 a, e]

theorem AuxNs2594.aux_lem_5670 {x : ∀ i, (M i).F} {y : M'.F} (h : AuxNs2594 U x y) {R : ℕ} (hx : ∀ i, AuxNs2652 (x i) R) :
    AuxNs2652 y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h.aux_eq_lem_13347 hx, ← h.aux_eq_lem_13347 hx]
    exact congrArg U.aux_sym_205 (funext fun i => (hx i).1 a)
  · rw [← h.aux_eq_lem_13347 hx, ← U.aux_sym_3237]
    exact congrArg U.aux_sym_205 (funext fun i => (hx i).2.1)
  · rw [← h.aux_eq_lem_13347 hx, ← U.aux_eq_lem_16212]
    exact congrArg U.aux_sym_205 (funext fun i => (hx i).2.2)

section aux_sym_8238
variable {k : ℕ} {D : ∀ i, AuxStruct29 (M i) k} {D' : AuxStruct29 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.aux_sym_205 fun i => ((D i).z v).step a) = (D'.z v).step a)

theorem aux_eq_lem_9854 {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.aux_sym_205 fun i => aux_sym_3244 fun j => A j i) = aux_sym_3244 fun j => U.aux_sym_205 (A j) := by
  simp only [aux_sym_3244, U.i_inf_eq_lem_13]
  exact iInf_congr fun j => U.aux_sym_2951 _ (A j)

include hg hR hz
theorem aux_eq_lem_8016 (e : ℕ) : (U.aux_sym_205 fun i => (D i).aux_decl_973 e) = D'.aux_decl_973 e := by
  simp only [AuxStruct29.aux_decl_973, hg, hR, U.i_inf_eq_lem_13, U.aux_sym_2229, aux_eq_lem_9854, hz]
theorem aux_eq_lem_5843 (e e' : ℕ) : (U.aux_sym_205 fun i => (D i).aux_decl_813 e e') = D'.aux_decl_813 e e' := by
  simp only [AuxStruct29.aux_decl_813, U.i_sup_eq_lem_40, U.aux_sym_2229, aux_eq_lem_8016 hg hR hz]
theorem aux_eq_lem_9807 (e e' : ℕ) : (U.aux_sym_205 fun i => (D i).aux_sym_10797 e e') = D'.aux_sym_10797 e e' := by
  have key : ∀ i, (D i).aux_sym_10797 e e' = ((D i).aux_decl_813 (min e (2 * D'.aux_sym_5734 + 1)) (e' + 2 * D'.aux_sym_5734)).aux_sym_254
      (polyMatrixCoeffDef_3 D'.aux_sym_6066 e' (e' + 2 * D'.aux_sym_5734)) := fun i => by
    have h₁ : (D i).aux_sym_5734 = D'.aux_sym_5734 := by rw [AuxStruct29.aux_sym_5734, hR, AuxStruct29.aux_sym_5734]
    have h₂ : (D i).aux_sym_6066 = D'.aux_sym_6066 := by rw [AuxStruct29.aux_sym_6066, hg, hR, AuxStruct29.aux_sym_6066]
    rw [AuxStruct29.aux_sym_10797, h₂, h₁]
  simp only [key, U.aux_sym_2951, aux_eq_lem_5843 hg hR hz]
  rfl
theorem aux_eq_lem_8127 [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.aux_sym_205 fun i => ((D i).aux_sym_228.aux_sym_347 p).step a) = (D'.aux_sym_228.aux_sym_347 p).step a := by
  have idx : ∀ i, (D i).aux_sym_204 a = D'.aux_sym_204 a := fun i => by rw [AuxStruct29.aux_sym_204, AuxStruct29.aux_sym_5734, hR, AuxStruct29.aux_sym_204, AuxStruct29.aux_sym_5734]
  simp only [AuxStruct29.aux_eq_lem_9634, idx, AuxStruct29.aux_eq_lem_8791 _ _ hp, U.aux_sym_2229, aux_eq_lem_9807 hg hR hz]
end aux_sym_8238

end aux_sym_4249.aux_sym_10033
