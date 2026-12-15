module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart47
public import Proofs.WittSubspace.WittSubspaceNs50WittSubspaceNe
public import Proofs.WittSubspace.CoreArithmeticNs1128IdealNormIdeal

@[expose] public section

noncomputable section
namespace Corollaries.CoreArithmeticNs1128
open NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace WittSubspaceProductNs

theorem abelian_heights_ne_zero_lem_118 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : matrixDetDef_4 x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  apply h
  unfold matrixDetDef_4
  exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]

variable {F : Type} [Field F] [NumberField F]

theorem log_ne_zero_lem_22 (w : FinitePlace F) : 0 ≤ WittSubspaceNs1084.logNorm w := Real.log_natCast_nonneg _

theorem fin_place_abs_ne_zero_lem_2 (y : F) : {w : FinitePlace F | y ≠ 0 ∧ w y ≠ 1}.Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => hw.2

section CoreArithmeticNs2126
variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def IsInfPlaceFinPlaceFinPlaceExistsPred2 (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) : ℝ :=
  if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (I s)) ≠ 1 then WittSubspaceNs1084.logNorm w else 0

def infPlaceFinPlaceDef_10 (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
    (b : FinitePlace F → σ → σ ⊕ ν) : ℝ :=
  ∑ w : InfinitePlace F, w.mult * Real.log (w (matrixDetDef_4 x v (a w))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (matrixDetDef_4 x v (b w))) - IsInfPlaceFinPlaceFinPlaceExistsPred2 z x (b w) w)

theorem inf_place_fin_place_iff_lem (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) :
    IsPrimeSpectrumPropPred6 z x v E ↔ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, matrixDetDef_4 x v (a w) ≠ 0) → (∀ w, matrixDetDef_4 x v (b w) ≠ 0) → infPlaceFinPlaceDef_10 z x v a b ≤ E := Iff.rfl

theorem witt_subspace_le_of_fin_place_lem_88 (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) :
    0 ≤ IsInfPlaceFinPlaceFinPlaceExistsPred2 z x I w := by
  unfold IsInfPlaceFinPlaceFinPlaceExistsPred2
  split_ifs
  · exact log_ne_zero_lem_22 w
  · exact le_rfl

theorem witt_subspace_eq_of_fin_place_lem_12 {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hz : ∀ j, z j ≠ 0 → w (z j) = 1) {s : σ} (hs : w (x (I s)) ≠ 1) : IsInfPlaceFinPlaceFinPlaceExistsPred2 z x I w = WittSubspaceNs1084.logNorm w := by
  unfold IsInfPlaceFinPlaceFinPlaceExistsPred2
  rw [if_pos ⟨hz, s, hs⟩]

theorem witt_subspace_eq_zero_of_fin_place_lem_4 {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hx : ∀ s, w (x (I s)) = 1) : IsInfPlaceFinPlaceFinPlaceExistsPred2 z x I w = 0 := by
  unfold IsInfPlaceFinPlaceFinPlaceExistsPred2
  rw [if_neg fun h => h.2.elim fun s hs => hs (hx s)]

open Classical in
def IsFinPlaceFinPlaceNeZeroPred2 (z : Z → F) (w : FinitePlace F) : ℝ := if ∀ j, z j ≠ 0 → w (z j) = 1 then 0 else WittSubspaceNs1084.logNorm w

theorem fin_place_ne_zero_lem {z : Z → F} {w : FinitePlace F} (h : ∀ j, z j ≠ 0 → w (z j) = 1) : IsFinPlaceFinPlaceNeZeroPred2 z w = 0 := by
  unfold IsFinPlaceFinPlaceNeZeroPred2
  rw [if_pos h]

theorem witt_subspace_eq_of_fin_place_lem_78 {z : Z → F} {w : FinitePlace F} (h : ¬ ∀ j, z j ≠ 0 → w (z j) = 1) :
    IsFinPlaceFinPlaceNeZeroPred2 z w = WittSubspaceNs1084.logNorm w := by
  unfold IsFinPlaceFinPlaceNeZeroPred2
  rw [if_neg h]

theorem fin_place_le_lem_8 (z : Z → F) (w : FinitePlace F) : 0 ≤ IsFinPlaceFinPlaceNeZeroPred2 z w := by
  unfold IsFinPlaceFinPlaceNeZeroPred2
  split_ifs
  · exact le_rfl
  · exact log_ne_zero_lem_22 w

end CoreArithmeticNs2126

open Classical in
def IsInfPlaceFinPlaceIdealNormExistsPred {B ι : Type} (u : B → ι → F) (I : B) (w : FinitePlace F) : ℝ :=
  if ∃ i, w (u I i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

theorem fin_place_log_finite_of_inf_place_lem_2 {B ι : Type} (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    infPlaceFinPlaceDef_4 j u a b = ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) - IsInfPlaceFinPlaceIdealNormExistsPred u (b w) w) := rfl

theorem witt_subspace_eq_of_fin_place_lem {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ∃ i, w (u I i) ≠ 1) :
    IsInfPlaceFinPlaceIdealNormExistsPred u I w = WittSubspaceNs1084.logNorm w := by
  unfold IsInfPlaceFinPlaceIdealNormExistsPred
  rw [if_pos h]
  rfl

theorem witt_subspace_eq_zero_of_fin_place_lem_2 {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ¬ ∃ i, w (u I i) ≠ 1) :
    IsInfPlaceFinPlaceIdealNormExistsPred u I w = 0 := by
  unfold IsInfPlaceFinPlaceIdealNormExistsPred
  rw [if_neg h]

theorem sum_le_of_fin_place_lem_6 {f : FinitePlace F → ℝ} (hf : Function.HasFiniteSupport f) (h0 : ∀ w, 0 ≤ f w)
    (s : Finset (FinitePlace F)) : ∑ w ∈ s, f w ≤ ∑ᶠ w, f w := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := s ∪ Set.Finite.toFinset hf)
    fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => h0 w

theorem sum_le_of_fin_place_lem_30 {Z : Type} [Fintype Z] (z : Z → F) (w : FinitePlace F) :
    IsFinPlaceFinPlaceNeZeroPred2 z w ≤ ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) := by
  have h0 : ∀ j, 0 ≤ Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹) := fun j =>
    add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
  · rw [fin_place_ne_zero_lem hg]
    exact Finset.sum_nonneg fun j _ => h0 j
  · rw [witt_subspace_eq_of_fin_place_lem_78 hg]
    push Not at hg
    obtain ⟨j, hj, hw⟩ := hg
    exact (Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128.WittSubspaceNs562.ideal_norm_ideal_le_of_fin_place_lem_26 w hj hw).trans
      (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j))

theorem log_height_sum_le_of_fin_place_lem {Z : Type} [Fintype Z] (z : Z → F) (s : Finset (FinitePlace F)) :
    ∑ w ∈ s, IsFinPlaceFinPlaceNeZeroPred2 z w ≤ 2 * ∑ j, logHeight₁ (z j) := by
  calc ∑ w ∈ s, IsFinPlaceFinPlaceNeZeroPred2 z w ≤ ∑ w ∈ s, ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) :=
        Finset.sum_le_sum fun w _ => sum_le_of_fin_place_lem_30 z w
    _ = ∑ j, (∑ w ∈ s, Real.posLog (w (z j)) + ∑ w ∈ s, Real.posLog (w (z j)⁻¹)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
    _ ≤ ∑ j, (logHeight₁ (z j) + logHeight₁ (z j)) := Finset.sum_le_sum fun j _ => add_le_add
        ((sum_le_of_fin_place_lem_6 (Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128.WittSubspaceNs562.fin_place_finite_lem (z j))
          (fun _ => Real.posLog_nonneg) s).trans (Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128.WittSubspaceNs562.fin_place_log_height_le_of_sum_lem_2 (z j)))
        ((sum_le_of_fin_place_lem_6 (Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128.WittSubspaceNs562.fin_place_finite_lem (z j)⁻¹)
          (fun _ => Real.posLog_nonneg) s).trans
            (Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128.WittSubspaceNs562.fin_place_log_height_le_of_sum_lem_6 (z j)))
    _ = 2 * ∑ j, logHeight₁ (z j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_prop_of_inf_place_fin_place_lem {r : ℕ} {c : F} (hc : c ≠ 0) (s : Finset (FinitePlace F))
    (inf : Fin r → InfinitePlace F → ℝ) (h_inf_place_hyp_2 : InfinitePlace F → ℝ) (fin : Fin r → FinitePlace F → ℝ)
    (computable_eq_lem_264 schemes_curves_prop_lem_1272 : FinitePlace F → ℝ) (B : ℝ) (hinf : ∀ v, ∑ i, inf i v = h_inf_place_hyp_2 v + v.mult * Real.log (v c))
    (hfin : ∀ w, ∑ i, fin i w ≤ computable_eq_lem_264 w + Real.log (w c) + schemes_curves_prop_lem_1272 w)
    (hout : ∀ w ∉ s, (∀ i, fin i w = 0) ∧ computable_eq_lem_264 w = 0 ∧ w c = 1) (h_step_hyp_23802 : ∑ w ∈ s, schemes_curves_prop_lem_1272 w ≤ B) :
    ∑ i, (∑ v, inf i v + ∑ᶠ w, fin i w) ≤ ∑ v, h_inf_place_hyp_2 v + ∑ᶠ w, computable_eq_lem_264 w + B := by
  have hs : ∀ f : FinitePlace F → ℝ, (∀ w ∉ s, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ s, f w := fun f hf =>
    finsum_eq_sum_of_support_subset f fun w hw => by_contra fun h => hw (hf w h)
  have hpf := Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50.witt_subspace_eq_lem_1144 F c hc
  rw [hs (fun w => Real.log (w c)) fun w hw => by rw [(hout w hw).2.2, Real.log_one]] at hpf
  have h1 : ∑ i, ∑ᶠ w, fin i w = ∑ w ∈ s, ∑ i, fin i w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hs (fin i) fun w hw => (hout w hw).1 i
  have h2 : ∑ i, ∑ v, inf i v = ∑ v, h_inf_place_hyp_2 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hinf v
  have h3 : ∑ w ∈ s, ∑ i, fin i w ≤ ∑ w ∈ s, (computable_eq_lem_264 w + Real.log (w c) + schemes_curves_prop_lem_1272 w) :=
    Finset.sum_le_sum fun w _ => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
  rw [Finset.sum_add_distrib, h1, h2, hs computable_eq_lem_264 fun w hw => (hout w hw).2.1]
  linarith

section Product
variable {Z σ ν ι : Type} [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  {r : ℕ} {z : Z → F} {U : Finset Z} {x : Fin r → σ ⊕ ν → F} {v : Fin r → σ → σ ⊕ ν → F} {X : ι → F}
  {V : U ⊕ Fin r × σ → ι → F} {Φ : (Fin r → σ → σ ⊕ ν) → U ⊕ Fin r × σ → ι}

theorem witt_subspace_ne_zero_of_prod_lem (hz : ∀ j ∈ U, z j ≠ 0)
    (matrix_eq_zero_lem_168 : ∀ I, matrixDetDef_4 X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, matrixDetDef_4 (x i) (v i) (I i))
    {I : Fin r → σ → σ ⊕ ν} (hI : ∀ i, matrixDetDef_4 (x i) (v i) (I i) ≠ 0) : matrixDetDef_4 X V (Φ I) ≠ 0 := by
  rw [matrix_eq_zero_lem_168]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hz j j.2))
    (Finset.prod_ne_zero_iff.2 fun i _ => hI i)

theorem sum_le_of_fin_place_lem_20 (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2)) (I : Fin r → σ → σ ⊕ ν) (w : FinitePlace F) :
    IsInfPlaceFinPlaceIdealNormExistsPred (fun K s => X (K s)) (Φ I) w ≤ ∑ i, IsInfPlaceFinPlaceFinPlaceExistsPred2 z (x i) (I i) w + IsFinPlaceFinPlaceNeZeroPred2 z w := by
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => witt_subspace_le_of_fin_place_lem_88 z (x i) (I i) w
  by_cases hk : ∃ k, w (X (Φ I k)) ≠ 1
  · rw [witt_subspace_eq_of_fin_place_lem hk]
    by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
    · obtain ⟨k, hk⟩ := hk
      rcases k with j | q
      · rw [hX₁] at hk
        exact absurd (hg j (hz j j.2)) hk
      · rw [hX₂] at hk
        have h1 := witt_subspace_eq_of_fin_place_lem_12 (x := x q.1) hg hk
        have h2 : IsInfPlaceFinPlaceFinPlaceExistsPred2 z (x q.1) (I q.1) w ≤ ∑ i, IsInfPlaceFinPlaceFinPlaceExistsPred2 z (x i) (I i) w :=
          Finset.single_le_sum (fun i _ => witt_subspace_le_of_fin_place_lem_88 z (x i) (I i) w) (Finset.mem_univ q.1)
        linarith [fin_place_le_lem_8 z w]
    · rw [witt_subspace_eq_of_fin_place_lem_78 hg]
      linarith
  · rw [witt_subspace_eq_zero_of_fin_place_lem_2 hk]
    linarith [fin_place_le_lem_8 z w]

theorem sum_le_of_inf_place_fin_place_lem (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2))
    (matrix_eq_zero_lem_168 : ∀ I, matrixDetDef_4 X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, matrixDetDef_4 (x i) (v i) (I i))
    (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν)
    (ha : ∀ i w, matrixDetDef_4 (x i) (v i) (a i w) ≠ 0) (hb : ∀ i w, matrixDetDef_4 (x i) (v i) (b i w) ≠ 0) :
    ∑ i, infPlaceFinPlaceDef_10 z (x i) (v i) (a i) (b i) ≤ infPlaceFinPlaceDef_4 (matrixDetDef_4 X V) (fun K s => X (K s))
      (fun w => Φ fun i => a i w) (fun w => Φ fun i => b i w) + 2 * ∑ j, logHeight₁ (z j) := by
  obtain ⟨c, h_step_hyp_13634⟩ : ∃ c : F, c = ∏ j : U, z j := ⟨_, rfl⟩
  have hc : c ≠ 0 := h_step_hyp_13634 ▸ Finset.prod_ne_zero_iff.2 fun j _ => hz j j.2
  have hJ' : ∀ I, matrixDetDef_4 X V (Φ I) = c⁻¹ * ∏ i, matrixDetDef_4 (x i) (v i) (I i) := fun I => by
    rw [matrix_eq_zero_lem_168, Finset.prod_inv_distrib, h_step_hyp_13634]
  obtain ⟨s, hs⟩ : ∃ s : Finset (FinitePlace F), ∀ w ∉ s, w c = 1 ∧ (∀ j, z j ≠ 0 → w (z j) = 1) ∧
      (∀ i l, x i l ≠ 0 → w (x i l) = 1) ∧
        ∀ i I, matrixDetDef_4 (x i) (v i) I ≠ 0 → w (matrixDetDef_4 (x i) (v i) I) = 1 := by
    have hfin := ((fin_place_abs_ne_zero_lem_2 c).union (Set.finite_iUnion fun j => fin_place_abs_ne_zero_lem_2 (z j))).union
      ((Set.finite_iUnion fun p : Fin r × (σ ⊕ ν) => fin_place_abs_ne_zero_lem_2 (x p.1 p.2)).union
        (Set.finite_iUnion fun p : Fin r × (σ → σ ⊕ ν) => fin_place_abs_ne_zero_lem_2 (matrixDetDef_4 (x p.1) (v p.1) p.2)))
    refine ⟨hfin.toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
      not_and, not_not, Prod.forall] at hw
    exact ⟨hw.1.1 hc, hw.1.2, hw.2.1, hw.2.2⟩
  rw [fin_place_log_finite_of_inf_place_lem_2]
  unfold infPlaceFinPlaceDef_10
  refine sum_prop_of_inf_place_fin_place_lem hc s _ _ _ _ (IsFinPlaceFinPlaceNeZeroPred2 z) _ ?_ ?_ ?_ (log_height_sum_le_of_fin_place_lem z s)
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (matrixDetDef_4 (x i) (v i) (a i w)) ≠ 0 := fun i => by simpa using ha i w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i), ← Finset.mul_sum]
    ring
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (matrixDetDef_4 (x i) (v i) (b i w)) ≠ 0 := fun i => by simpa using hb i w
    have h_tendsto_hyp_12 := sum_le_of_fin_place_lem_20 hz hX₁ hX₂ (fun i => b i w) w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i),
      Finset.sum_sub_distrib]
    linarith
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hs w hw
    have hx : ∀ i s, w (x i (b i w s)) = 1 := fun i s =>
      h3 i _ (abelian_heights_ne_zero_lem_118 (hb i w) s)
    refine ⟨fun i => ?_, ?_, h1⟩
    · rw [h4 i _ (hb i w), Real.log_one, witt_subspace_eq_zero_of_fin_place_lem_4 (hx i), sub_zero]
    · rw [hJ', map_mul, map_inv₀, h1, map_prod, Finset.prod_eq_one fun i _ => h4 i _ (hb i w), inv_one, one_mul,
        Real.log_one, witt_subspace_eq_zero_of_fin_place_lem_2, sub_zero]
      rintro ⟨k, hk⟩
      rcases k with j | q
      · rw [hX₁] at hk
        exact hk (h2 j (hz j j.2))
      · rw [hX₂] at hk
        exact hk (hx q.1 q.2)

end Product

theorem witt_subspace_exists_of_inf_place_fin_place_lem_4 {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {r : ℕ}
    (hr : 0 < r) (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F) (E : Fin r → ℝ)
    (h : ∀ (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν),
      (∀ i w, matrixDetDef_4 (x i) (v i) (a i w) ≠ 0) → (∀ i w, matrixDetDef_4 (x i) (v i) (b i w) ≠ 0) →
        ∑ i, infPlaceFinPlaceDef_10 z (x i) (v i) (a i) (b i) ≤ ∑ i, E i) :
    ∃ i, IsPrimeSpectrumPropPred6 z (x i) (v i) (E i) := by
  by_contra coeff_ne_zero_of_val_lem
  have hi : ∀ i, ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, matrixDetDef_4 (x i) (v i) (a w) ≠ 0) ∧ (∀ w, matrixDetDef_4 (x i) (v i) (b w) ≠ 0) ∧
        E i < infPlaceFinPlaceDef_10 z (x i) (v i) a b := by
    intro i
    have hs : ¬ IsPrimeSpectrumPropPred6 z (x i) (v i) (E i) := fun hs => coeff_ne_zero_of_val_lem ⟨i, hs⟩
    rw [inf_place_fin_place_iff_lem] at hs
    push Not at hs
    exact hs
  choose a b ha hb hlt using hi
  have hsum := h a b ha hb
  have hlt' : ∑ i, E i < ∑ i, infPlaceFinPlaceDef_10 z (x i) (v i) (a i) (b i) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ => hlt i
  linarith

end WittSubspaceProductNs

end Corollaries.CoreArithmeticNs1128
