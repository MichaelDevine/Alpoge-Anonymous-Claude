module

public import Proofs.Valuation.ValuationPolyTraceEq
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1922
open Polynomial
open scoped NNReal

variable {N : Type*} [Field N] (w : Valuation N ℝ≥0)

abbrev aux_sym_5890 := IsLocalRing.ResidueField ↥w.valuationSubring

def reduce (x : N) : aux_sym_5890 w :=
  if h : w x ≤ 1 then IsLocalRing.residue _ ⟨x, (w.mem_valuationSubring_iff x).2 h⟩ else 0

variable {w}

theorem aux_eq_lem_16068 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x + y) = reduce w x + reduce w y := by
  unfold reduce
  rw [dite_eq_left (w.map_add_le hx hy), dite_eq_left hx, dite_eq_left hy, ← map_add]
  rfl

theorem aux_lem_17956 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x * y) = reduce w x * reduce w y := by
  have hxy : w (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  unfold reduce
  rw [dite_eq_left hxy, dite_eq_left hx, dite_eq_left hy, ← map_mul]
  rfl

theorem aux_eq_lem_12068 : reduce w (1 : N) = 1 := by
  unfold reduce
  rw [dite_eq_left (by simp), ← map_one (IsLocalRing.residue w.valuationSubring)]
  rfl

theorem sum_eq_of_finset_lem_125 {ι : Type*} (s : Finset ι) (f : ι → N) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    reduce w (∑ i ∈ s, f i) = ∑ i ∈ s, reduce w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold reduce
    rw [Finset.sum_empty, Finset.sum_empty, dite_eq_left (by simp)]
    exact map_zero (IsLocalRing.residue w.valuationSubring)
  | insert a s aux_sym_10975 ih =>
    have hs : ∀ i ∈ s, w (f i) ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert aux_sym_10975, Finset.sum_insert aux_sym_10975,
      aux_eq_lem_16068 (h a (Finset.mem_insert_self a s)) (w.map_sum_le hs), ih hs]

theorem aux_iff_lem_1298 {x : N} (hx : w x ≤ 1) : reduce w x = 0 ↔ w x < 1 := by
  unfold reduce
  rw [dite_eq_left hx, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem aux_eq_lem_11917 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x - y) = reduce w x - reduce w y := by
  rw [eq_sub_iff_add_eq, ← aux_eq_lem_16068 (w.map_sub_le hx hy) hy, sub_add_cancel]

theorem aux_iff_lem_982 {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w x = reduce w y ↔ w (x - y) < 1 := by
  rw [← sub_eq_zero, ← aux_eq_lem_11917 hx hy, aux_iff_lem_1298 (w.map_sub_le hx hy)]

variable {E : Type*} [Field E] [Algebra E N]

variable (E w) in
private def submonoidDef_13 : Submonoid N where
  carrier := {x | w x ≤ 1 ∧ ∀ ι ∈ aux_sym_10690 E w, ι x = x}
  one_mem' := ⟨by simp, fun ι _ => map_one ι⟩
  mul_mem' {x y} hx hy := by
    refine ⟨?_, fun ι hι => ?_⟩
    · rw [map_mul]; exact mul_le_one' hx.1 hy.1
    · rw [map_mul, hx.2 ι hι, hy.2 ι hι]

private def submonoidDef_4 (q : auxDef_8294 E w) : submonoidDef_13 (E := E) (w := w) →* aux_sym_5890 w where
  toFun x := reduce w (algHomDef_79 E w q x)
  map_one' := by simp only [OneMemClass.coe_one, map_one]; exact aux_eq_lem_12068
  map_mul' x y := by
    simp only [Submonoid.coe_mul, map_mul]
    rw [aux_lem_17956] <;> rw [aux_mem_lem_1240 q]
    exacts [x.2.1, y.2.1]

variable [FiniteDimensional E N]

private theorem aux_injective_lem_177 :
    Function.Injective (submonoidDef_4 (E := E) (w := w)) := by
  intro q q' h_step_55426
  set σ := algHomDef_79 E w q
  set σ' := algHomDef_79 E w q'
  have hσ : σ ∈ aux_decl_758 E w := aux_mem_lem_1240 q
  have hσ' : σ' ∈ aux_decl_758 E w := aux_mem_lem_1240 q'
  have hτ : σ⁻¹ * σ' ∈ aux_sym_10690 E w := by
    refine mem_of_alg_hom_lem_28 (mul_mem (inv_mem hσ) hσ') fun x hx hxI => ?_
    have h_step_23599 : reduce w (σ x) = reduce w (σ' x) :=
      DFunLike.congr_fun h_step_55426 ⟨x, hx, hxI⟩
    rw [aux_iff_lem_982 (by rw [hσ]; exact hx) (by rw [hσ']; exact hx)] at h_step_23599
    have hx' : x = σ⁻¹ (σ x) := (AlgEquiv.symm_apply_apply σ x).symm
    calc w ((σ⁻¹ * σ') x - x) = w (σ⁻¹ (σ' x - σ x)) := by
          congr 1
          rw [map_sub σ⁻¹, AlgEquiv.mul_apply, ← hx']
      _ = w (σ x - σ' x) := by rw [inv_mem hσ, Valuation.map_sub_swap]
      _ < 1 := h_step_23599
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  exact hτ


theorem sum_ne_zero_lem_8 (t : auxDef_8294 E w → aux_sym_5890 w) (ht : t ≠ 0) :
    ∃ x, w x ≤ 1 ∧ (∀ ι ∈ aux_sym_10690 E w, ι x = x) ∧
      ∑ q, t q * reduce w (algHomDef_79 E w q x) ≠ 0 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hind := (linearIndependent_monoidHom (submonoidDef_13 (E := E) (w := w)) (aux_sym_5890 w)).comp _
    aux_injective_lem_177
  refine ht (funext fun q => Fintype.linearIndependent_iff.1 hind t (funext fun x => ?_) q)
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact aux_sym_8036 x.1 x.2.1 x.2.2

theorem aux_eq_lem_6051 {y : N} (hy : ∀ ι ∈ aux_sym_10690 E w, ι y = y) :
    ∃ z, (∀ ρ ∈ aux_decl_758 E w, ρ z = z) ∧ w z = w y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, fun ρ _ => map_zero ρ, rfl⟩
  have hwy : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy0
  have aux_sym_1515 : ∀ q, w (algHomDef_79 E w q y / y) = 1 := fun q => by
    rw [map_div₀, aux_mem_lem_1240 q, div_self hwy]
  set t : auxDef_8294 E w → aux_sym_5890 w := fun q => reduce w (algHomDef_79 E w q y / y)
  have ht : t ≠ 0 := fun h => by
    have h1 := congr_fun h (QuotientGroup.mk 1)
    simp only [t, Pi.zero_apply] at h1
    rw [aux_iff_lem_1298 (aux_sym_1515 _).le, aux_sym_1515 _] at h1
    exact lt_irrefl _ h1
  obtain ⟨x, hx, hxI, hsum⟩ := sum_ne_zero_lem_8 t ht
  have hyx : ∀ ι ∈ aux_sym_10690 E w, ι (y * x) = y * x := fun ι hι => by
    rw [map_mul, hy ι hι, hxI ι hι]
  refine ⟨trace E w (y * x), fun ρ hρ => trace_eq_of_alg_hom_lem hyx hρ, ?_⟩
  have h_step_12338 : ∀ q ∈ (Finset.univ : Finset (auxDef_8294 E w)),
      w (algHomDef_79 E w q y / y * algHomDef_79 E w q x) ≤ 1 := fun q _ => by
    rw [map_mul, aux_sym_1515 q, one_mul, aux_mem_lem_1240 q]; exact hx
  have aux_sym_2075 : trace E w (y * x) / y = ∑ q, algHomDef_79 E w q y / y * algHomDef_79 E w q x := by
    simp only [trace, map_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hle : w (trace E w (y * x) / y) ≤ 1 := by rw [aux_sym_2075]; exact w.map_sum_le h_step_12338
  have h_step_23599 : reduce w (trace E w (y * x) / y) ≠ 0 := by
    rw [aux_sym_2075, sum_eq_of_finset_lem_125 _ _ h_step_12338]
    refine fun h => hsum ?_
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [aux_lem_17956 (aux_sym_1515 q).le (by rw [aux_mem_lem_1240 q]; exact hx)]
  have aux_sym_3753 : w (trace E w (y * x) / y) = 1 :=
    le_antisymm hle (not_lt.1 fun h => h_step_23599 ((aux_iff_lem_1298 hle).2 h))
  rwa [map_div₀, div_eq_one_iff_eq hwy] at aux_sym_3753

theorem aux_lem_31849 {c : N} (h_step_51065 : ∀ ι ∈ aux_sym_10690 E w, ι c = c)
    (h_step_36264 : ∀ ρ ∈ aux_decl_758 E w, w (ρ c - c) < 1) :
    ∃ z, (∀ ρ ∈ aux_decl_758 E w, ρ z = z) ∧ w (z - c) < 1 := by
  have ht : (fun _ => 1 : auxDef_8294 E w → aux_sym_5890 w) ≠ 0 := fun h => by
    simpa using congr_fun h (QuotientGroup.mk 1)
  obtain ⟨u, hu, h_step_31596, hsum⟩ := sum_ne_zero_lem_8 _ ht
  have h_step_12338 : ∀ q ∈ (Finset.univ : Finset (auxDef_8294 E w)), w (algHomDef_79 E w q u) ≤ 1 :=
    fun q _ => by rw [aux_mem_lem_1240 q]; exact hu
  have hle : w (trace E w u) ≤ 1 := w.map_sum_le h_step_12338
  have h_step_23599 : reduce w (trace E w u) ≠ 0 := by
    rw [trace, sum_eq_of_finset_lem_125 _ _ h_step_12338]
    simpa only [one_mul] using hsum
  have aux_sym_3753 : w (trace E w u) = 1 :=
    le_antisymm hle (not_lt.1 fun h => h_step_23599 ((aux_iff_lem_1298 hle).2 h))
  have hT : trace E w u ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [aux_sym_3753]; exact one_ne_zero)
  have hcu : ∀ ι ∈ aux_sym_10690 E w, ι (c * u) = c * u := fun ι hι => by
    rw [map_mul, h_step_51065 ι hι, h_step_31596 ι hι]
  refine ⟨trace E w (c * u) / trace E w u, fun ρ hρ => ?_, ?_⟩
  · rw [map_div₀, trace_eq_of_alg_hom_lem hcu hρ, trace_eq_of_alg_hom_lem h_step_31596 hρ]
  have hdiff : trace E w (c * u) / trace E w u - c =
      (∑ q, (algHomDef_79 E w q c - c) * algHomDef_79 E w q u) / trace E w u := by
    have hsum' : ∑ q, (algHomDef_79 E w q c - c) * algHomDef_79 E w q u =
        trace E w (c * u) - c * trace E w u := by
      simp only [trace, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum', sub_div, mul_div_assoc, div_self hT, mul_one]
  rw [hdiff, map_div₀, aux_sym_3753, div_one]
  refine w.map_sum_lt one_ne_zero fun q _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (by rw [aux_mem_lem_1240 q]; exact hu)).trans_lt
    (h_step_36264 _ (aux_mem_lem_1240 q))

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1922
