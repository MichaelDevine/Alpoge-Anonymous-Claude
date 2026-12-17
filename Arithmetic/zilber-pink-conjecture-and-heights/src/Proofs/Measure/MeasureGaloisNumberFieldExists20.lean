module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldLe384
public import Proofs.Measure.MeasureGaloisNumberFieldLe345
public import Proofs.Matrix.MatrixDetLogEq4
public import Proofs.Finset.FinsetSumEq25

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs6195
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_exists_lem_114 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.logSumDef_2 aux_sym_9065 := by
  classical
  obtain ⟨cF, hcF, hG⟩ := AuxNs4158.log_finset_le_lem_49 (h := h)
  obtain ⟨aux_sym_2847, hcR, hR⟩ := AuxNs4158.log_finset_le_lem_56 (h := h)
  refine ⟨5 * aux_sym_2847 + 8 * cF + 1, fun aux_sym_9065 aux_sym_10160 => ?_⟩
  intro k E hk h₀ s W hW m hm
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have h_step_51692 : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, aux_sym_10033.AuxNs2652 (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.aux_sym_347 (0, 1) with hF
  have aux_sym_5389 : h.AuxNs1526 F := AuxNs4158.aux_lem_2775 E h₀
  have h_step_43354 : aux_sym_10033.AuxNs2652 F (m * sg) := AuxNs4158.sum_lem_106 E h₀ hm
  set g : ℤ → ℝ := fun j => h.auxDef_6549 (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => h.auxDef_6549 (AuxNs4158.iInfDef_7 E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => h.auxDef_6549 (AuxNs4158.iInfDef_7 E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), h.auxDef_6549 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with aux_sym_5944
  set w : ℤ → ℝ := fun j => aux_sym_3844.aux_sym_6360 (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set h_step_27871 := Real.log (24 * (sg : ℝ)) with h_step_52977
  have h_step_24349 : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - cF * c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := AuxNs4158.log_finset_le_lem_6 hG E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - aux_sym_2847 * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - aux_sym_2847 * sg * h_step_27871 ≤
      a (n + 1) := fun n => hR hk E h₀ hW n
  have hD : h.aux_decl_136 F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j :=
    AuxNs4158.finset_sum_eq_lem_76 aux_sym_5389 h_step_43354
  have h_step_1782 : ∑ t ∈ Finset.range (2 * m + 4), ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
      ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    have h1 : ∀ t : ℕ, ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
        ∑ i ∈ Finset.range sg, g (-((m : ℤ) + 3) * sg + t * sg + i) := by
      intro t
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, sum_lem_23, finset_sum_eq_lem_55, finset_eq_lem_74]
    symm
    apply finset_sum_eq_lem_67
    · push_cast; nlinarith
    · push_cast; nlinarith
    · intro x hx
      exact AuxNs4158.aux_eq_zero_lem_1728 h_step_43354 x (by push_cast at hx ⊢; omega)
  have h_step_12894 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, h.aux_decl_136 (E.z v) := by
    simp only [aux_sym_5944]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [AuxNs4158.finset_sum_eq_lem_76 (E.fin v) (hm v), neg_neg]
    set aux_sym_6865 : ℤ → ℝ := fun x => h.auxDef_6549 ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        h.auxDef_6549 ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
        ∑ i ∈ Finset.range (s v), aux_sym_6865 (-((m : ℤ) * s v) + 1 + t * s v + i) := by
      intro t
      rw [← Finset.sum_range_reflect (fun i : ℕ => aux_sym_6865 (-((m : ℤ) * s v) + 1 + t * s v + i)) (s v)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hfv]
      congr 2
      push_cast [Nat.cast_sub (show i ≤ s v - 1 by omega), Nat.cast_sub (show 1 ≤ s v by omega)]
      ring
    rw [Finset.sum_congr rfl fun t _ => hrefl t, sum_lem_23, finset_sum_eq_lem_55, finset_eq_lem_74]
    symm
    apply finset_sum_eq_lem_67
    · push_cast; omega
    · push_cast; nlinarith [hW.pos v]
    · intro x hx
      exact AuxNs4158.aux_eq_zero_lem_1728 (hm v) x (by push_cast at hx ⊢; omega)
  have h_step_24092 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) =
      a (-(m : ℤ)) - b ((m + 3 : ℕ) : ℤ) +
        ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun t : ℕ => a (-(m : ℤ) + t)),
      Finset.sum_range_succ (fun t : ℕ => b (-(m : ℤ) + t))]
    have e1 : ∀ t : ℕ, a (-(m : ℤ) + (t + 1 : ℕ)) = a (-(m : ℤ) + t + 1) := by
      intro t; congr 1; push_cast; ring
    have e2 : b (-(m : ℤ) + ((2 * m + 3 : ℕ) : ℤ)) = b ((m + 3 : ℕ) : ℤ) := by congr 1; push_cast; ring
    simp only [e1, e2, Nat.cast_zero, add_zero]
    ring
  have ha0 : a (-(m : ℤ)) = 0 := by
    simp only [ha]
    rw [AuxNs4158.aux_eq_lem_11992 E hm, h.aux_eq_zero_lem_958]
  have aux_sym_989 : b ((m + 3 : ℕ) : ℤ) ≤ 0 := h.aux_le_lem_6387 _ (AuxNs4158.aux_lem_23224 E s _ _)
  have h_step_41441 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * (cF * c1) ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← h_step_1782]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - cF * c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := h_step_24349 (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have h_step_5805 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      aux_sym_2847 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (aux_sym_2847 * sg * h_step_27871) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        aux_sym_2847 * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - aux_sym_2847 * sg * h_step_27871 ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have h_step_35085 : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h5 := finset_sum_le_lem_59 w (fun j => aux_sym_3844.aux_le_lem_9167 _) (fun j => AuxNs4158.aux_le_lem_9969 _) (-(m : ℤ) - 3)
      (2 * m + 3)
    calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
          apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
      _ ≤ 5 := h5
  have hL2 : 0 ≤ L2 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have h_step_52977 : 0 ≤ h_step_27871 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast h_step_51692
    linarith
  have hc1 : c1 ≤ 4 * sg * h_step_27871 := log_le_lem_388 h_step_51692
  have h_step_9152 : 0 ≤ (sg : ℝ) * h_step_27871 := mul_nonneg (Nat.cast_nonneg _) h_step_52977
  have hsq : 0 ≤ (sg : ℝ) ^ 2 * L2 := by positivity
  have h_step_22717 : ((2 * m + 4 : ℕ) : ℝ) * (cF * c1) ≤ ((2 * m + 4 : ℕ) : ℝ) * (cF * (4 * sg * h_step_27871)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 hcF) (Nat.cast_nonneg _)
  have h_step_47335 : aux_sym_2847 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ aux_sym_2847 * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left h_step_35085 (by positivity)
  have aux_sym_3668 : (0 : ℝ) ≤ (m + 2) * ((sg : ℝ) * h_step_27871) := mul_nonneg (by positivity) h_step_9152
  have h_step_9736 : 5 * aux_sym_2847 * ((sg : ℝ) ^ 2 * L2) ≤ aux_sym_9065 * ((sg : ℝ) ^ 2 * L2) :=
    mul_le_mul_of_nonneg_right (by linarith) hsq
  have aux_sym_446 : (2 * aux_sym_2847 + 8 * cF) * ((m + 2) * ((sg : ℝ) * h_step_27871)) ≤ aux_sym_9065 * ((m + 2) * ((sg : ℝ) * h_step_27871)) :=
    mul_le_mul_of_nonneg_right (by linarith) aux_sym_3668
  rw [hD]
  push_cast at h_step_22717 h_step_41441 h_step_5805 ⊢
  nlinarith [h_step_41441, h_step_5805, h_step_24092, ha0, aux_sym_989, h_step_12894, h_step_22717, h_step_47335, h_step_9152, h_step_9736, aux_sym_446]

end AuxNs6195
end aux_sym_9833.Field
