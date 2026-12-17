module
public import Proofs.Measure.MeasureZmodPrimeMem5
public import Proofs.Measure.MeasurableMeasureIntegrable91

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4040
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_4249.aux_sym_1256.AuxNs5099

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M)

theorem integral_sum_mem_of_zmod_lem {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, AuxNs11 B γ (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => (ω v • AuxNs5099.aux_sym_378 B γ v ⊞₂ β v • AuxNs5099.V B γ) ⊞₂ y v) s) ^ 2 =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (aux_sym_3839 N ω : ℝ) ^ 2 / 2) *
          ∫ μ, (γ μ * γ μ : ℝ) ∂B.m + aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  rw [AuxNs4040.sum_mem_of_zmod_nnreal_lem_2 B hγ hI N ω β hy s]
  have hV : aux_sym_6440.aux_sym_9799 (V B γ) (V' B γ) := aux_lem_27520 B hγ
  set Y := aux_sym_312 p N y s with h_step_47949
  set u := zmodNnrealFinsetDef_21 N ω s
  set δ := aux_sym_3839 N ω
  set c := ∑ v ∈ N, (ω v * (1 / 2) + β v) with hc
  obtain ⟨h_step_5914, h_step_25392, h_step_13732, h_step_45886⟩ := AuxNs4040.eq_zero_of_zmod_lem_23 B hγ hy s u
  obtain ⟨t, ht⟩ := AuxNs4040.aux_lem_345 hγ u
  obtain ⟨h_step_10406, h_step_24362, -, -⟩ := AuxNs4040.eq_zero_of_zmod_lem_23 B hγ hy s t
  have h_step_44003 : aux_sym_6129 Y (aux_sym_9018 B γ u) = 0 := AuxNs4040.aux_eq_zero_lem_183 B hγ ht h_step_5914 h_step_25392 h_step_10406 h_step_24362
  obtain ⟨h_step_47016, h_step_19408⟩ := AuxNs4040.aux_eq_zero_lem_525 B hγ u
  have h_step_25419 : aux_sym_10020.aux_sym_5591 (V B γ) (V' B γ) (δ • aux_sym_9018 B γ u ⊞₂ Y) :=
    AuxNs4040.aux_lem_29598 hV (AuxNs4040.aux_lem_26832 (aux_lem_25996 B hγ hγ u).1 _) (aux_lem_31573 N s hV fun v aux_sym_6589 => AuxNs11.aux_lem_25996 hγ (hy v aux_sym_6589))
  have hWV : aux_sym_6129 (δ • aux_sym_9018 B γ u ⊞₂ Y) (V B γ) = 0 := by
    have h1 := aux_lem_27896 (V B γ) (δ • aux_sym_9018 B γ u) Y
    have h2 := aux_lem_27896 (V' B γ) (δ • aux_sym_9018 B γ u) Y
    rw [aux_sym_876 (V B γ) (δ • aux_sym_9018 B γ u), aux_sym_876 (V B γ) Y, aux_sym_876 (V B γ) (_ ⊞₂ _), aux_sym_1725, h_step_47016, h_step_13732] at h1
    rw [aux_sym_876 (V' B γ) (δ • aux_sym_9018 B γ u), aux_sym_876 (V' B γ) Y, aux_sym_876 (V' B γ) (_ ⊞₂ _), aux_sym_1725, h_step_19408, h_step_45886] at h2
    unfold aux_sym_10020.aux_sym_5591 at h_step_25419
    linarith
  have aux_sym_8036 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h_step_29830 : aux_sym_2804 (V B γ) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    rw [(aux_eq_lem_14929 B hγ aux_sym_8036).1, aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604, integral_eq_lem_20 B hγ hγ, integral_eq_lem_20 B hγ hγ,
      integral_eq_lem_20 B hγ hγ, if_pos rfl, if_pos rfl, if_neg aux_sym_8036]
    ring
  have h_step_14446 : aux_sym_2804 (aux_sym_9018 B γ u) ^ 2 = (1 / 2) * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    have h := congrArg (fun x => aux_sym_2804 x ^ 2) (nnreal_eq_lem_35 B hγ u).1
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, h_step_47016, ← aux_sym_2604 (AuxNs5099.aux_sym_378 B γ u), integral_eq_lem_20 B hγ hγ,
      if_pos rfl] at h
    rw [mul_pow, h_step_29830] at h
    push_cast at h
    linarith
  rw [aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_14871, aux_eq_lem_14871, eq_of_nnreal_lem_359, hWV, aux_sym_1725, aux_sym_876 (aux_sym_9018 B γ u) Y, h_step_44003,
    mul_pow, mul_pow, h_step_29830, h_step_14446, hc]
  push_cast [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring


theorem sum_mem_of_nnreal_finset_lem_2 {ι : Type} (γ : ι → ℝ → ℝ≥0) (hγ : ∀ i, aux_sym_5666 p (γ i)) (a : ι → ℝ≥0) (S : Finset ι) :
    aux_sym_5666 p (∑ i ∈ S, a i • γ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact aux_sym_5666.const 0
  | insert i S _ ih =>
    rw [Finset.sum_insert ‹_›]
    exact ((hγ i).smul (a i)).add ih

theorem sum_eq_zero_of_nnreal_finset_lem {ι : Type} (γ : ι → ℝ → ℝ≥0) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a : ι → ℝ≥0) {S : Finset ι} {i : ι} (hi : i ∉ S) (μ : ℝ) : γ i μ * (∑ j ∈ S, a j • γ j) μ = 0 := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, hdisj i j hij μ, mul_zero]

theorem aux_sym_10124 : V B 0 = 0 := by
  have aux_sym_3145 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h0 : aux_sym_5666 p (0 : ℝ → ℝ≥0) := aux_sym_5666.const 0
  rw [(aux_eq_lem_14929 B h0 aux_sym_3145).1]
  have hz : ∀ t, B.F 0 (zmodDef_275 t) = 0 := fun t => aux_eq_zero_lem_1164 B h0 (ne_zero_of_zmod_lem_21 t) (fun _ _ => rfl)
  show B.F 0 (zmodDef_275 _) ⊞₂ B.F 0 (zmodDef_275 _) = 0
  rw [hz, hz, aux_sym_4274]

theorem nnreal_eq_zero_of_zmod_finset_lem (N : Finset (OnePoint (ZMod p))) (μ : ℝ) :
    nnrealDef_95 N (fun _ => (0 : ℝ → ℝ≥0)) (fun _ => 0) μ = 0 := by
  simp [nnrealDef_95, eq_zero_of_zmod_finset_lem_2]

theorem integral_sum_mem_of_zmod_lem_2 {ι : Type} [DecidableEq ι] (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ∀ γ, aux_sym_5666 p γ → AuxNs11 B γ (y v))
    (γ : ι → ℝ → ℝ≥0) (I : ι → Set ℝ) (hI : ∀ i, γ i = (I i).indicator Real.toNNReal)
    (hγ : ∀ i, aux_sym_5666 p (γ i)) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a b : OnePoint (ZMod p) → ι → ℝ≥0) (S : Finset ι) :
    aux_sym_2804 (aux_sym_312 p N (fun v => (aux_sym_378 B (∑ i ∈ S, a v i • γ i) v ⊞₂ V B (∑ i ∈ S, b v i • γ i)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, nnrealDef_95 N (fun v => ∑ i ∈ S, a v i • γ i) (fun v => ∑ i ∈ S, b v i • γ i) μ ∂B.m +
        aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have e : ∀ v ∈ N, (aux_sym_378 B (0 : ℝ → ℝ≥0) v ⊞₂ V B 0) ⊞₂ y v = y v := by
      intro v _
      show (B.F 0 (zmodDef_275 v) ⊞₂ V B 0) ⊞₂ y v = y v
      have h0 : aux_sym_5666 p (0 : ℝ → ℝ≥0) := aux_sym_5666.const 0
      rw [aux_eq_zero_lem_1164 B h0 (ne_zero_of_zmod_lem_21 v) (fun _ _ => rfl), aux_sym_10124, aux_sym_4274, aux_sym_7494,
        aux_sym_4274]
    rw [aux_eq_lem_16612 N s e]
    simp only [nnreal_eq_zero_of_zmod_finset_lem, integral_zero, zero_add]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have h_step_49188 : ∀ v, aux_sym_5666 p (∑ j ∈ S, a v j • γ j) := fun v => sum_mem_of_nnreal_finset_lem_2 γ hγ (a v) S
    have h_step_43592 : ∀ v, aux_sym_5666 p (∑ j ∈ S, b v j • γ j) := fun v => sum_mem_of_nnreal_finset_lem_2 γ hγ (b v) S
    have e1 : aux_sym_312 p N (fun v => (aux_sym_378 B (a v i • γ i + ∑ j ∈ S, a v j • γ j) v ⊞₂
        V B (b v i • γ i + ∑ j ∈ S, b v j • γ j)) ⊞₂ y v) s =
        aux_sym_312 p N (fun v => (a v i • aux_sym_378 B (γ i) v ⊞₂ b v i • V B (γ i)) ⊞₂
          ((aux_sym_378 B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v)) s :=
      aux_eq_lem_16612 N s fun v aux_sym_6589 => aux_sym_2044 B (hγ i) (hγ i) (h_step_49188 v) (h_step_43592 v) _ _ (hy v aux_sym_6589) v
    have hy' : ∀ v ∈ N, AuxNs11 B (γ i) ((aux_sym_378 B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v) :=
      fun v aux_sym_6589 => of_zmod_nnreal_lem_30 B (hγ i) (h_step_49188 v) (h_step_43592 v) (sum_eq_zero_of_nnreal_finset_lem γ hdisj (a v) hi)
        (sum_eq_zero_of_nnreal_finset_lem γ hdisj (b v) hi) (hy v aux_sym_6589) v
    have h2 := integral_sum_mem_of_zmod_lem B (hγ i) (hI i) N (fun v => a v i) (fun v => b v i) hy' s
    beta_reduce at h2
    rw [e1, h2, ih]
    have aux_sym_7858 : ∫ μ, nnrealDef_95 N (fun v => a v i • γ i + ∑ j ∈ S, a v j • γ j)
        (fun v => b v i • γ i + ∑ j ∈ S, b v j • γ j) μ ∂B.m =
        (2 * ((∑ v ∈ N, (a v i : ℝ)) / 2 + ∑ v ∈ N, (b v i : ℝ)) ^ 2 + (aux_sym_3839 N (fun v => a v i) : ℝ) ^ 2 / 2) *
          ∫ μ, (γ i μ * γ i μ : ℝ) ∂B.m +
        ∫ μ, nnrealDef_95 N (fun v => ∑ j ∈ S, a v j • γ j) (fun v => ∑ j ∈ S, b v j • γ j) μ ∂B.m := by
      rw [← integral_const_mul, ← integral_add ((aux_sym_75 (hγ i) (hγ i) B.aux_eq_zero_lem_292).const_mul _)
        (integrable_of_zmod_nnreal_lem B N h_step_49188 h_step_43592)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun μ =>
        sum_mem_of_zmod_nnreal_lem_3 N (hI i) (fun v => a v i) (fun v => b v i) _ _
          (fun v μ => sum_eq_zero_of_nnreal_finset_lem γ hdisj (a v) hi μ) (fun v μ => sum_eq_zero_of_nnreal_finset_lem γ hdisj (b v) hi μ) μ)
    rw [aux_sym_7858]
    ring

end aux_sym_9833.Cone.AuxNs4040
