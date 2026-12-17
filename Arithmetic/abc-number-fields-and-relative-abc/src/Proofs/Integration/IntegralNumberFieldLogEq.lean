import Proofs.Measure.MeasureIntegralNumberField10

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3510
open aux_sym_4249 aux_sym_10020 aux_sym_5167.aux_sym_10058.AuxNs4887

private theorem finset_sum_eq_lem_36 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem finset_sum_eq_lem_113 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem nnreal_le_lem_40 {A : AuxStruct6} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [AuxNs1028.AuxNs6111.aux_le_lem_1785]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem aux_lem_13977 : integralNnrealFinsetDef_4 := by
  intro A y R hy a L χ h₀ h₁
  have h_step_9341 : aux_sym_10033.AuxNs2652 y (R + L + a.natAbs) := hy.aux_sym_224 (by omega)
  have hrM : aux_sym_10033.AuxNs2652 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (AuxNs1028.AuxNs6111.aux_lem_33046 a L hy).aux_sym_224 (by omega)
  have hyI := h_step_9341.integral_lem_8 χ h₀ h₁
  have h_step_3302 : ∫ c, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.integral_lem_8 χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI h_step_3302
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high h_step_14193
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.aux_sym_7862.high _ hj', h₀]
    have hyS := finset_sum_eq_lem_36 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have h_step_38462 := finset_sum_eq_lem_36 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have h_step_6738 := finset_sum_eq_lem_36 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := finset_sum_eq_lem_36 (fun i =>
        χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have h_step_45126 := finset_sum_eq_lem_113 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [nnreal_le_lem_40, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [nnreal_le_lem_40, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) h_step_3302).symm

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3510

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4296

theorem aux_le_lem_2155 (A : AuxStruct6) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.auxDef_9267 ℓ S T) : 0 ≤ A.B.logDef_89 q S T := by
  have h' : Real.log q * A.B.auxDef_9267 q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.auxDef_9267 ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold AuxNs4244.logDef_89 AuxNs4244.aux_decl_345
  linarith

end AuxNs4296

theorem aux_lem_32120 (deg : AuxNs3510.auxDef_3589) (summable : AuxNs3510.AuxNs3717)
    (h_step_48624 : AuxNs3510.auxDef_10929) : auxDef_13165 := by
  intro A q n S T hS hT
  refine ⟨AuxNs4296.aux_le_lem_2155 A q (summable A S T hS hT), ?_⟩
  have aux_sym_8921 := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (h_step_48624 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold AuxStruct6.AuxNs3026 AuxNs4244.logDef_89
  linarith [hb, aux_sym_8921]

end aux_sym_5167.aux_sym_10058.AuxNs263

end

end
