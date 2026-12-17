module
public import Proofs.General.AuxModule81
public import Proofs.NumberField.NumberFieldPlaceLogNeZero
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe59

@[expose] public section

noncomputable section
namespace AuxNs3019.aux_sym_2892
open NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace NumberFieldPlaceNs7

theorem aux_ne_zero_lem_411 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : matrixDetDef_2 x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  apply h
  unfold matrixDetDef_2
  exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_7951 (w : FinitePlace F) : 0 ≤ AuxNs6103.aux_sym_4393 w := Real.log_natCast_nonneg _

theorem place_ne_zero_lem_2 (y : F) : {w : FinitePlace F | y ≠ 0 ∧ w y ≠ 1}.Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => hw.2

section AuxNs3655
variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def placeDef_36 (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) : ℝ :=
  if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (I s)) ≠ 1 then AuxNs6103.aux_sym_4393 w else 0

def placeLogSumDef_2 (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
    (b : FinitePlace F → σ → σ ⊕ ν) : ℝ :=
  ∑ w : InfinitePlace F, w.mult * Real.log (w (matrixDetDef_2 x v (a w))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (matrixDetDef_2 x v (b w))) - placeDef_36 z x (b w) w)

theorem place_iff_lem_2 (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) :
    numberFieldDef_32 z x v E ↔ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, matrixDetDef_2 x v (b w) ≠ 0) → placeLogSumDef_2 z x v a b ≤ E := Iff.rfl

theorem le_of_place_lem_84 (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) :
    0 ≤ placeDef_36 z x I w := by
  unfold placeDef_36
  split_ifs
  · exact aux_le_lem_7951 w
  · exact le_rfl

theorem eq_of_place_lem_30 {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hz : ∀ j, z j ≠ 0 → w (z j) = 1) {s : σ} (hs : w (x (I s)) ≠ 1) : placeDef_36 z x I w = AuxNs6103.aux_sym_4393 w := by
  unfold placeDef_36
  rw [if_pos ⟨hz, s, hs⟩]

theorem eq_zero_of_place_lem_11 {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hx : ∀ s, w (x (I s)) = 1) : placeDef_36 z x I w = 0 := by
  unfold placeDef_36
  rw [if_neg fun h => h.2.elim fun s hs => hs (hx s)]

open Classical in
def placeDef_30 (z : Z → F) (w : FinitePlace F) : ℝ := if ∀ j, z j ≠ 0 → w (z j) = 1 then 0 else AuxNs6103.aux_sym_4393 w

theorem eq_zero_of_place_lem_2 {z : Z → F} {w : FinitePlace F} (h : ∀ j, z j ≠ 0 → w (z j) = 1) : placeDef_30 z w = 0 := by
  unfold placeDef_30
  rw [if_pos h]

theorem eq_of_place_lem_83 {z : Z → F} {w : FinitePlace F} (h : ¬ ∀ j, z j ≠ 0 → w (z j) = 1) :
    placeDef_30 z w = AuxNs6103.aux_sym_4393 w := by
  unfold placeDef_30
  rw [if_neg h]

theorem le_of_place_lem_20 (z : Z → F) (w : FinitePlace F) : 0 ≤ placeDef_30 z w := by
  unfold placeDef_30
  split_ifs
  · exact le_rfl
  · exact aux_le_lem_7951 w

end AuxNs3655

open Classical in
def placeIdealLogDef {B ι : Type} (u : B → ι → F) (I : B) (w : FinitePlace F) : ℝ :=
  if ∃ i, w (u I i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

theorem log_sum_eq_of_place_lem_3 {B ι : Type} (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    aux_sym_5267 j u a b = ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) - placeIdealLogDef u (b w) w) := rfl

theorem eq_of_place_lem_4 {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ∃ i, w (u I i) ≠ 1) :
    placeIdealLogDef u I w = AuxNs6103.aux_sym_4393 w := by
  unfold placeIdealLogDef
  rw [if_pos h]
  rfl

theorem eq_zero_of_place_lem_10 {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ¬ ∃ i, w (u I i) ≠ 1) :
    placeIdealLogDef u I w = 0 := by
  unfold placeIdealLogDef
  rw [if_neg h]

theorem sum_le_of_place_finset_lem_2 {f : FinitePlace F → ℝ} (hf : Function.HasFiniteSupport f) (h0 : ∀ w, 0 ≤ f w)
    (s : Finset (FinitePlace F)) : ∑ w ∈ s, f w ≤ ∑ᶠ w, f w := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := s ∪ Set.Finite.toFinset hf)
    fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => h0 w

theorem sum_le_of_place_lem_8 {Z : Type} [Fintype Z] (z : Z → F) (w : FinitePlace F) :
    placeDef_30 z w ≤ ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) := by
  have h0 : ∀ j, 0 ≤ Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹) := fun j =>
    add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
  · rw [eq_zero_of_place_lem_2 hg]
    exact Finset.sum_nonneg fun j _ => h0 j
  · rw [eq_of_place_lem_83 hg]
    push Not at hg
    obtain ⟨j, hj, hw⟩ := hg
    exact (aux_sym_5167.AuxNs4620.Frame.aux_sym_2892.AuxNs3380.ideal_log_le_of_place_lem_6 w hj hw).trans
      (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j))

theorem sum_le_of_place_finset_lem_5 {Z : Type} [Fintype Z] (z : Z → F) (s : Finset (FinitePlace F)) :
    ∑ w ∈ s, placeDef_30 z w ≤ 2 * ∑ j, logHeight₁ (z j) := by
  calc ∑ w ∈ s, placeDef_30 z w ≤ ∑ w ∈ s, ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) :=
        Finset.sum_le_sum fun w _ => sum_le_of_place_lem_8 z w
    _ = ∑ j, (∑ w ∈ s, Real.posLog (w (z j)) + ∑ w ∈ s, Real.posLog (w (z j)⁻¹)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
    _ ≤ ∑ j, (logHeight₁ (z j) + logHeight₁ (z j)) := Finset.sum_le_sum fun j _ => add_le_add
        ((sum_le_of_place_finset_lem_2 (aux_sym_5167.AuxNs4620.Frame.aux_sym_2892.AuxNs3380.aux_sym_3828 (z j))
          (fun _ => Real.posLog_nonneg) s).trans (aux_sym_5167.AuxNs4620.Frame.aux_sym_2892.AuxNs3380.place_sum_le_lem_3 (z j)))
        ((sum_le_of_place_finset_lem_2 (aux_sym_5167.AuxNs4620.Frame.aux_sym_2892.AuxNs3380.aux_sym_3828 (z j)⁻¹)
          (fun _ => Real.posLog_nonneg) s).trans
            (aux_sym_5167.AuxNs4620.Frame.aux_sym_2892.AuxNs3380.place_log_le_lem_4 (z j)))
    _ = 2 * ∑ j, logHeight₁ (z j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_le_of_place_log_lem {r : ℕ} {c : F} (hc : c ≠ 0) (s : Finset (FinitePlace F))
    (inf : Fin r → InfinitePlace F → ℝ) (h_step_51724 : InfinitePlace F → ℝ) (fin : Fin r → FinitePlace F → ℝ)
    (aux_sym_2125 aux_sym_8494 : FinitePlace F → ℝ) (B : ℝ) (hinf : ∀ v, ∑ i, inf i v = h_step_51724 v + v.mult * Real.log (v c))
    (hfin : ∀ w, ∑ i, fin i w ≤ aux_sym_2125 w + Real.log (w c) + aux_sym_8494 w)
    (hout : ∀ w ∉ s, (∀ i, fin i w = 0) ∧ aux_sym_2125 w = 0 ∧ w c = 1) (h_step_21078 : ∑ w ∈ s, aux_sym_8494 w ≤ B) :
    ∑ i, (∑ v, inf i v + ∑ᶠ w, fin i w) ≤ ∑ v, h_step_51724 v + ∑ᶠ w, aux_sym_2125 w + B := by
  have hs : ∀ f : FinitePlace F → ℝ, (∀ w ∉ s, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ s, f w := fun f hf =>
    finsum_eq_sum_of_support_subset f fun w hw => by_contra fun h => hw (hf w h)
  have hpf := aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278.aux_lem_11029 F c hc
  rw [hs (fun w => Real.log (w c)) fun w hw => by rw [(hout w hw).2.2, Real.log_one]] at hpf
  have h1 : ∑ i, ∑ᶠ w, fin i w = ∑ w ∈ s, ∑ i, fin i w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hs (fin i) fun w hw => (hout w hw).1 i
  have h2 : ∑ i, ∑ v, inf i v = ∑ v, h_step_51724 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hinf v
  have h3 : ∑ w ∈ s, ∑ i, fin i w ≤ ∑ w ∈ s, (aux_sym_2125 w + Real.log (w c) + aux_sym_8494 w) :=
    Finset.sum_le_sum fun w _ => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
  rw [Finset.sum_add_distrib, h1, h2, hs aux_sym_2125 fun w hw => (hout w hw).2.1]
  linarith

section Product
variable {Z σ ν ι : Type} [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  {r : ℕ} {z : Z → F} {U : Finset Z} {x : Fin r → σ ⊕ ν → F} {v : Fin r → σ → σ ⊕ ν → F} {X : ι → F}
  {V : U ⊕ Fin r × σ → ι → F} {Φ : (Fin r → σ → σ ⊕ ν) → U ⊕ Fin r × σ → ι}

theorem ne_zero_of_prod_lem (hz : ∀ j ∈ U, z j ≠ 0)
    (aux_sym_5952 : ∀ I, matrixDetDef_2 X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, matrixDetDef_2 (x i) (v i) (I i))
    {I : Fin r → σ → σ ⊕ ν} (hI : ∀ i, matrixDetDef_2 (x i) (v i) (I i) ≠ 0) : matrixDetDef_2 X V (Φ I) ≠ 0 := by
  rw [aux_sym_5952]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hz j j.2))
    (Finset.prod_ne_zero_iff.2 fun i _ => hI i)

theorem sum_le_of_place_lem_4 (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2)) (I : Fin r → σ → σ ⊕ ν) (w : FinitePlace F) :
    placeIdealLogDef (fun K s => X (K s)) (Φ I) w ≤ ∑ i, placeDef_36 z (x i) (I i) w + placeDef_30 z w := by
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => le_of_place_lem_84 z (x i) (I i) w
  by_cases hk : ∃ k, w (X (Φ I k)) ≠ 1
  · rw [eq_of_place_lem_4 hk]
    by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
    · obtain ⟨k, hk⟩ := hk
      rcases k with j | q
      · rw [hX₁] at hk
        exact absurd (hg j (hz j j.2)) hk
      · rw [hX₂] at hk
        have h1 := eq_of_place_lem_30 (x := x q.1) hg hk
        have h2 : placeDef_36 z (x q.1) (I q.1) w ≤ ∑ i, placeDef_36 z (x i) (I i) w :=
          Finset.single_le_sum (fun i _ => le_of_place_lem_84 z (x i) (I i) w) (Finset.mem_univ q.1)
        linarith [le_of_place_lem_20 z w]
    · rw [eq_of_place_lem_83 hg]
      linarith
  · rw [eq_zero_of_place_lem_10 hk]
    linarith [le_of_place_lem_20 z w]

theorem sum_le_of_place_prod_lem (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2))
    (aux_sym_5952 : ∀ I, matrixDetDef_2 X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, matrixDetDef_2 (x i) (v i) (I i))
    (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν)
    (ha : ∀ i w, matrixDetDef_2 (x i) (v i) (a i w) ≠ 0) (hb : ∀ i w, matrixDetDef_2 (x i) (v i) (b i w) ≠ 0) :
    ∑ i, placeLogSumDef_2 z (x i) (v i) (a i) (b i) ≤ aux_sym_5267 (matrixDetDef_2 X V) (fun K s => X (K s))
      (fun w => Φ fun i => a i w) (fun w => Φ fun i => b i w) + 2 * ∑ j, logHeight₁ (z j) := by
  obtain ⟨c, h_step_12036⟩ : ∃ c : F, c = ∏ j : U, z j := ⟨_, rfl⟩
  have hc : c ≠ 0 := h_step_12036 ▸ Finset.prod_ne_zero_iff.2 fun j _ => hz j j.2
  have hJ' : ∀ I, matrixDetDef_2 X V (Φ I) = c⁻¹ * ∏ i, matrixDetDef_2 (x i) (v i) (I i) := fun I => by
    rw [aux_sym_5952, Finset.prod_inv_distrib, h_step_12036]
  obtain ⟨s, hs⟩ : ∃ s : Finset (FinitePlace F), ∀ w ∉ s, w c = 1 ∧ (∀ j, z j ≠ 0 → w (z j) = 1) ∧
      (∀ i l, x i l ≠ 0 → w (x i l) = 1) ∧
        ∀ i I, matrixDetDef_2 (x i) (v i) I ≠ 0 → w (matrixDetDef_2 (x i) (v i) I) = 1 := by
    have hfin := ((place_ne_zero_lem_2 c).union (Set.finite_iUnion fun j => place_ne_zero_lem_2 (z j))).union
      ((Set.finite_iUnion fun p : Fin r × (σ ⊕ ν) => place_ne_zero_lem_2 (x p.1 p.2)).union
        (Set.finite_iUnion fun p : Fin r × (σ → σ ⊕ ν) => place_ne_zero_lem_2 (matrixDetDef_2 (x p.1) (v p.1) p.2)))
    refine ⟨hfin.toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
      not_and, not_not, Prod.forall] at hw
    exact ⟨hw.1.1 hc, hw.1.2, hw.2.1, hw.2.2⟩
  rw [log_sum_eq_of_place_lem_3]
  unfold placeLogSumDef_2
  refine sum_le_of_place_log_lem hc s _ _ _ _ (placeDef_30 z) _ ?_ ?_ ?_ (sum_le_of_place_finset_lem_5 z s)
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (matrixDetDef_2 (x i) (v i) (a i w)) ≠ 0 := fun i => by simpa using ha i w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i), ← Finset.mul_sum]
    ring
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (matrixDetDef_2 (x i) (v i) (b i w)) ≠ 0 := fun i => by simpa using hb i w
    have h_step_7159 := sum_le_of_place_lem_4 hz hX₁ hX₂ (fun i => b i w) w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i),
      Finset.sum_sub_distrib]
    linarith
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hs w hw
    have hx : ∀ i s, w (x i (b i w s)) = 1 := fun i s =>
      h3 i _ (aux_ne_zero_lem_411 (hb i w) s)
    refine ⟨fun i => ?_, ?_, h1⟩
    · rw [h4 i _ (hb i w), Real.log_one, eq_zero_of_place_lem_11 (hx i), sub_zero]
    · rw [hJ', map_mul, map_inv₀, h1, map_prod, Finset.prod_eq_one fun i _ => h4 i _ (hb i w), inv_one, one_mul,
        Real.log_one, eq_zero_of_place_lem_10, sub_zero]
      rintro ⟨k, hk⟩
      rcases k with j | q
      · rw [hX₁] at hk
        exact hk (h2 j (hz j j.2))
      · rw [hX₂] at hk
        exact hk (hx q.1 q.2)

end Product

theorem exists_of_place_sum_lem {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {r : ℕ}
    (hr : 0 < r) (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F) (E : Fin r → ℝ)
    (h : ∀ (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν),
      (∀ i w, matrixDetDef_2 (x i) (v i) (a i w) ≠ 0) → (∀ i w, matrixDetDef_2 (x i) (v i) (b i w) ≠ 0) →
        ∑ i, placeLogSumDef_2 z (x i) (v i) (a i) (b i) ≤ ∑ i, E i) :
    ∃ i, numberFieldDef_32 z (x i) (v i) (E i) := by
  by_contra aux_sym_8036
  have hi : ∀ i, ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, matrixDetDef_2 (x i) (v i) (a w) ≠ 0) ∧ (∀ w, matrixDetDef_2 (x i) (v i) (b w) ≠ 0) ∧
        E i < placeLogSumDef_2 z (x i) (v i) a b := by
    intro i
    have hs : ¬ numberFieldDef_32 z (x i) (v i) (E i) := fun hs => aux_sym_8036 ⟨i, hs⟩
    rw [place_iff_lem_2] at hs
    push Not at hs
    exact hs
  choose a b ha hb hlt using hi
  have hsum := h a b ha hb
  have hlt' : ∑ i, E i < ∑ i, placeLogSumDef_2 z (x i) (v i) (a i) (b i) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ => hlt i
  linarith

end NumberFieldPlaceNs7

end AuxNs3019.aux_sym_2892
