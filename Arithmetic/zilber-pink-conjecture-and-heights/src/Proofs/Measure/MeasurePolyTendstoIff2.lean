module
public import Proofs.Measure.MeasurePolyMatrixDefs9
public import Proofs.Measure.MeasureSubmoduleLinearMap16
public import Proofs.Measure.MeasureTendstoNhdsLe7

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
  refine ⟨fun h a => h (fun b => AuxStruct26.submoduleLinearMapComapDef_3 fun i => (x i).step b) (fun _ _ => AuxStruct26.aux_iff_lem_864) a, fun h A hA a => ?_⟩
  rw [h a]
  exact iInf_congr fun b => iInf_congr fun _ => congrArg (U.hom.app Unit)
    (AuxStruct26.Sub.ext fun w => AuxStruct26.aux_iff_lem_864.trans (hA b w).symm)
theorem AuxNs2594.aux_lem_392 {x : ∀ i, (M i).F} {y y' : M'.F} (h : AuxNs2594 U x y) (h' : AuxNs2594 U x y') : y = y' :=
  aux_sym_6440.ext (funext fun a => (i_inf_iff_lem_2.1 h a).trans (i_inf_iff_lem_2.1 h' a).symm)
theorem of_nnreal_lem_67 {x : ∀ i, (M i).F} {R : ℝ≥0} (h : ∀ i, (x i).AuxNs381 R) : AuxNs2532 𝒰 x :=
  aux_sym_6440.AuxNs2532.aux_lem_250 R (.of_forall fun i => (h i).aux_eq_lem_10710)
theorem eventually_filter_le_of_finset_lem_3 {J : Type} (s : Finset J) {x : J → ∀ i, (M i).F} (h : ∀ j ∈ s, AuxNs2532 𝒰 (x j)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ j ∈ s, dist (x j i) ((x j i).aux_decl_133 A) ≤ ε := by
  choose! A hA using fun j (hj : j ∈ s) => h j hj (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  exact (aux_sym_6440.dist_le_of_nnreal_lem_30 _ (Finset.le_sup hj)).trans (by linarith)
theorem AuxNs2532.aux_sym_352 {x y : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) (hy : AuxNs2532 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux_decl_133 A) ≤ ε ∧ dist (y i) ((y i).aux_decl_133 A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i hi => ⟨?_, ?_⟩⟩
  · exact (aux_sym_6440.dist_le_of_nnreal_lem_30 _ (le_max_left A B)).trans (by linarith [hi.1])
  · exact (aux_sym_6440.dist_le_of_nnreal_lem_30 _ (le_max_right A B)).trans (by linarith [hi.2])
theorem AuxNs2532.aux_sym_9458 (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰 : Filter I), aux_sym_2804 (x i) ≤ B := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨1 + A * √(max C 0), hA.mono fun i hi => ?_⟩
  have hm : aux_sym_4249.aux_sym_127 ((M i).Sub Unit) ≤ max C 0 := by
    rw [aux_sym_3844.aux_eq_lem_7075, Fintype.card_unit, Nat.cast_one, one_mul]
    exact (hC i).trans (le_max_left _ _)
  have h₁ := ((aux_sym_6440.of_nnreal_lem_371 (x i) A).aux_le_lem_6447 A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) A.2)
  have h₂ : dist (x i) 0 ≤ dist (x i) ((x i).aux_decl_133 A) + dist ((x i).aux_decl_133 A) 0 := dist_triangle _ _ _
  exact h₂.trans (by unfold aux_sym_2804 at h₁; linarith)
private theorem aux_eq_lem_2262 (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) {y : M'.F}
    (h : AuxNs2594 U x y) : y = (U.auxDef_1457 hC).aux_decl_25 x :=
  aux_sym_6440.ext (funext fun a => (i_inf_iff_lem_2.1 h a).trans ((U.auxDef_1457 hC).aux_sym_3316 hx a).symm)
theorem AuxNs2532.aux_exists_lem_240 (U : aux_sym_3844.AuxNs398 𝒰 M M') (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) :
    ∃ y, AuxNs2594 U x y :=
  ⟨(U.auxDef_1457 hC).aux_decl_25 x, i_inf_iff_lem_2.2 fun a => (U.auxDef_1457 hC).aux_sym_3316 hx a⟩
theorem AuxNs2594.tendsto_nhds_lem_260 (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x x' : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) (hx' : AuxNs2532 𝒰 x')
    {y y' : M'.F} (h : AuxNs2594 U x y) (h' : AuxNs2594 U x' y') :
    Tendsto (fun i => aux_sym_6129 (x i) (x' i)) 𝒰 (𝓝 (aux_sym_6129 y y')) := by
  rw [aux_eq_lem_2262 hC hx h, aux_eq_lem_2262 hC hx' h']
  exact (U.auxDef_1457 hC).tendsto_nhds_lem_260 hx hx'
theorem AuxNs2594.aux_le_lem_87 (hC : ∀ i, (M i).aux_sym_127 ≤ C) {x x' : ∀ i, (M i).F} (hx : AuxNs2532 𝒰 x) (hx' : AuxNs2532 𝒰 x')
    {y y' : M'.F} (h : AuxNs2594 U x y) (h' : AuxNs2594 U x' y') {ε : ℝ}
    (hε : ∀ᶠ i in (𝒰 : Filter I), dist (x i) (x' i) ≤ ε) : dist y y' ≤ ε := by
  rw [aux_eq_lem_2262 hC hx h, aux_eq_lem_2262 hC hx' h']
  exact le_of_tendsto ((U.auxDef_1457 hC).tendsto_nhds_lem_268 hx hx') hε
theorem AuxNs2594.smul {x : ∀ i, (M i).F} {y : M'.F} (h : AuxNs2594 U x y) {c : ℝ≥0} (hc : c ≠ 0) :
    AuxNs2594 U (fun i => c • x i) (c • y) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  refine i_inf_iff_lem_2.2 fun a => ?_
  rw [aux_sym_6440.aux_sym_10291 hc, i_inf_iff_lem_2.1 h]
  simp only [aux_sym_6440.aux_sym_10291 hc]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · exact biInf_le (fun b => U.aux_sym_205 fun i => (x i).step b) (Set.mem_Iio.2 (div_lt_div_of_pos_right hb hc'))
  · refine (biInf_le (fun b => U.aux_sym_205 fun i => (x i).step (b / c))
      (Set.mem_Iio.2 ((lt_div_iff₀ hc').1 hb))).trans_eq ?_
    simp only [mul_div_cancel_right₀ _ hc'.ne']
theorem aux_lem_3224 {x : ∀ i, (M i).F} {y : M'.F} (h : ∀ a, (U.aux_sym_205 fun i => (x i).step a) = y.step a) :
    AuxNs2594 U x y :=
  i_inf_iff_lem_2.2 fun a => by simp only [h]; exact y.left a
theorem AuxNs2594.aux_eq_lem_13347 {x : ∀ i, (M i).F} {y : M'.F} (h : AuxNs2594 U x y) {R : ℕ} (hx : ∀ i, AuxNs2652 (x i) R) (a : ℝ) :
    (U.aux_sym_205 fun i => (x i).step a) = y.step a := by
  rw [i_inf_iff_lem_2.1 h a]
  refine le_antisymm (le_iInf₂ fun b hb => U.aux_lem_19382 fun i => (x i).anti hb.le) ?_
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.le_ceil a
  have hb : ((⌈a⌉ : ℝ) - 1 + a) / 2 < a := by linarith
  have hc : ⌈((⌈a⌉ : ℝ) - 1 + a) / 2⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine (biInf_le (fun b => U.aux_sym_205 fun i => (x i).step b)
    (Set.mem_Iio.2 hb)).trans_eq (congrArg U.aux_sym_205 (funext fun i => ?_))
  rw [(hx i).1, hc, ← (hx i).1]
theorem AuxNs2594.aux_lem_5670 {x : ∀ i, (M i).F} {y : M'.F} (h : AuxNs2594 U x y) {R : ℕ} (hx : ∀ i, AuxNs2652 (x i) R) :
    AuxNs2652 y R := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [← h.aux_eq_lem_13347 hx]
  · exact congrArg U.aux_sym_205 (funext fun i => (hx i).1 a)
  · exact (congrArg U.aux_sym_205 (funext fun i => (hx i).2.1)).trans U.aux_sym_3237
  · exact (congrArg U.aux_sym_205 (funext fun i => (hx i).2.2)).trans U.aux_eq_lem_16212
private theorem aux_eq_lem_9634 [Infinite K] {N : aux_sym_3844.{0} K} {k : ℕ} (E : AuxStruct29 N k) {p : K × K} (hp : p ≠ 0)
    (a : ℝ) : (E.aux_sym_228.aux_sym_347 p).step a = (E.aux_sym_10797 (E.aux_sym_204 a) (E.aux_sym_204 a)).map (aux_sym_8762 p _) := by
  rw [AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662]
  exact E.aux_eq_lem_8791 _ hp
section aux_sym_8238
variable {k : ℕ} {D : ∀ i, AuxStruct29 (M i) k} {D' : AuxStruct29 M' k} (hg : ∀ i, (D i).g = D'.g) (hR : ∀ i, (D i).R = D'.R)
  (hz : ∀ v a, (U.aux_sym_205 fun i => ((D i).z v).step a) = (D'.z v).step a)
theorem aux_eq_lem_9854 {J : Type} [Fintype J] (A : J → ∀ i, (M i).Sub Unit) :
    (U.aux_sym_205 fun i => aux_sym_3244 fun j => A j i) = aux_sym_3244 fun j => U.aux_sym_205 (A j) := by
  simp only [aux_sym_3244]
  rw [U.i_inf_eq_lem_13]
  exact iInf_congr fun j => U.aux_sym_2951 _ _
include hg hR hz
theorem aux_eq_lem_8016 (e : ℕ) : (U.aux_sym_205 fun i => (D i).aux_decl_973 e) = D'.aux_decl_973 e := by
  simp only [AuxStruct29.aux_decl_973, hg, hR]
  rw [U.i_inf_eq_lem_13]
  refine iInf_congr fun v => ?_
  rw [U.aux_sym_2229, aux_eq_lem_9854]
  exact congrArg _ (congrArg aux_sym_3244 (funext fun j => hz v _))
theorem aux_eq_lem_5843 (e e' : ℕ) : (U.aux_sym_205 fun i => (D i).aux_decl_813 e e') = D'.aux_decl_813 e e' := by
  simp only [AuxStruct29.aux_decl_813]
  rw [U.i_sup_eq_lem_40]
  exact iSup_congr fun j => by rw [U.aux_sym_2229, aux_eq_lem_8016 hg hR hz]
theorem aux_eq_lem_9807 (e e' : ℕ) : (U.aux_sym_205 fun i => (D i).aux_sym_10797 e e') = D'.aux_sym_10797 e e' := by
  have h_step_10213 : ∀ i, (D i).aux_sym_5734 = D'.aux_sym_5734 := fun i => by simp only [AuxStruct29.aux_sym_5734, hR]
  have hl : ∀ i, (D i).aux_sym_6066 = D'.aux_sym_6066 := fun i => by simp only [AuxStruct29.aux_sym_6066, hg, hR]
  have h : ∀ i, (D i).aux_sym_10797 e e' = ((D i).aux_decl_813 (min e (2 * D'.aux_sym_5734 + 1)) (e' + 2 * D'.aux_sym_5734)).aux_sym_254
      (polyMatrixCoeffDef_3 D'.aux_sym_6066 e' (e' + 2 * D'.aux_sym_5734)) := fun i => by simp only [AuxStruct29.aux_sym_10797]; rw [hl i, h_step_10213 i]
  rw [funext h, U.aux_sym_2951, aux_eq_lem_5843 hg hR hz]; rfl
theorem aux_eq_lem_8127 [Infinite K] {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    (U.aux_sym_205 fun i => ((D i).aux_sym_228.aux_sym_347 p).step a) = (D'.aux_sym_228.aux_sym_347 p).step a := by
  have hidx : ∀ i, (D i).aux_sym_204 a = D'.aux_sym_204 a := fun i => by simp only [AuxStruct29.aux_sym_204, AuxStruct29.aux_sym_5734, hR]
  have h : ∀ i, ((D i).aux_sym_228.aux_sym_347 p).step a = ((D i).aux_sym_10797 (D'.aux_sym_204 a) (D'.aux_sym_204 a)).map (aux_sym_8762 p _) :=
    fun i => by rw [aux_eq_lem_9634 _ hp, hidx]
  rw [funext h, U.aux_sym_2229, aux_eq_lem_9807 hg hR hz, aux_eq_lem_9634 _ hp]
end aux_sym_8238
end aux_sym_4249.aux_sym_10033
