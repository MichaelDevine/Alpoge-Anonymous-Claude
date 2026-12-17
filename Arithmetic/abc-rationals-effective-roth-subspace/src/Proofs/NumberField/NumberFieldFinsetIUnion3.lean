import Proofs.NumberField.NumberFieldFinrankPrime3
import Proofs.NumberField.NumberFieldPadicMatrix3
import Proofs.NumberField.NumberFieldPrimeCoprimeMem
import Proofs.NumberField.NumberFieldFinrankPrime6
import Proofs.Galois.GaloisIntermediateFieldNumberField39
import Proofs.NumberField.NumberFieldFinrankPrimeLe6

section

namespace aux_sym_4781.aux_sym_2335.AuxNs239
open AuxNs5023
open _root_.NumberField Module

theorem aux_lem_14835 {S T : Set SubfieldsInternal} {x y : ℝ} (hT : AtMostInternal T x) (hsub : S ⊆ T)
    (hxy : x ≤ y) : AtMostInternal S y :=
  ⟨hT.1.subset hsub, ((Nat.cast_le.2 (Set.ncard_le_ncard hsub hT.1)).trans hT.2).trans hxy⟩

theorem of_finset_i_union_lem_2 {S : Set SubfieldsInternal} {T : ℕ → Set SubfieldsInternal} {C ε X Y : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hT : ∀ m : ℕ, 0 < m → AtMostInternal (T m) (C * (m : ℝ) ^ ε)) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (hsub : S ⊆ ⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m) : AtMostInternal S (Y * (C * X ^ ε)) := by
  have hX : 0 ≤ X := hY.trans hYX
  have hfin : (⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).Finite :=
    (Finset.Icc 1 ⌊Y⌋₊).finite_toSet.biUnion fun m hm => (hT m (Finset.mem_Icc.1 hm).1).1
  have h_step_12338 : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) ≤ C * X ^ ε := fun m hm => by
    have h_step_16289 : (m : ℝ) ≤ X := ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
        (Nat.floor_le hY)).trans hYX
    exact (hT m (Finset.mem_Icc.1 hm).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h_step_16289 hε) hC)
  refine aux_lem_14835 ⟨hfin, le_rfl⟩ hsub ?_
  calc ((⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, C * X ^ ε := Finset.sum_le_sum h_step_12338
    _ = (⌊Y⌋₊ : ℝ) * (C * X ^ ε) := by simp
    _ ≤ Y * (C * X ^ ε) := mul_le_mul_of_nonneg_right (Nat.floor_le hY)
        (mul_nonneg hC (by positivity))

theorem aux_decl_942 {C : ℕ → ℕ} (core : finrankPrimeDef C) : finrankPrimeDef_4
    (auxDef_4400 C) := by
  intro g d hd m hm
  have hg : g ≤ (g + 1) ^ 3 := (Nat.le_succ g).trans (Nat.le_self_pow (by norm_num) _)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine aux_lem_14835 (core ((g + 1) ^ 3) d (hd.trans hg) m (m ^ (g ^ 2 + 1)) hm
    (Nat.le_self_pow (Nat.succ_ne_zero _) m)) ?_ ?_
  · rintro K ⟨hK, hp⟩
    refine ⟨hK, (AuxNs2405.AuxNs247.AuxNs6271.aux_le_lem_7196
        AuxNs2405.AuxNs247.aux_lem_14424 K.1 m hm hp).trans ?_, hp⟩
    exact Nat.pow_le_pow_right hm (Nat.succ_le_succ (Nat.pow_le_pow_left (hK.le.trans hd) 2))
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_pow m, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (g : ℝ)]

theorem aux_lem_16693 {C : ℕ → ℕ} (h : finrankPrimeDef_4 C) :
    finrankDef_57 C :=
  fun g d hd D hD => aux_lem_14835 (h g d hd D hD)
      (AuxNs2405.AuxNs247.AuxNs6514.aux_subset_lem_20 d D) le_rfl

theorem aux_lem_6232 {C : ℕ → ℕ} (h : finrankPrimeDef_4 C) : finrankDef_14 C := by
  intro g d hd X hX
  have h_step_54353 : 0 < X := by linarith
  refine aux_lem_14835 (of_finset_i_union_lem_2 (T := AuxNs2405.AuxNs247.AuxNs6514.finrankDef_62 d)
      (Nat.cast_nonneg (C g))
      (by positivity)
    (aux_lem_16693 h g d hd) h_step_54353.le le_rfl
        (AuxNs2405.AuxNs247.AuxNs6514.finrank_finset_le_lem d X))
        subset_rfl (le_of_eq ?_)
  rw [Real.rpow_add h_step_54353, Real.rpow_one]
  ring

theorem aux_lem_867 {C : ℕ → ℕ} (index : AuxNs2405.AuxNs247.primeDef_108) (h :
    finrankPrimeDef_4 C) :
    finrankDef_74 C := by
  intro g d a hd ha X hX
  have h_step_54353 : 0 < X := by linarith
  have hY : X ^ (1 / (a : ℝ)) ≤ X := by
    calc X ^ (1 / (a : ℝ)) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by
          rw [div_le_one (by exact_mod_cast ha)]; exact_mod_cast ha)
      _ = X := Real.rpow_one X
  refine aux_lem_14835 (of_finset_i_union_lem_2 (T :=
      AuxNs2405.AuxNs247.AuxNs6514.aux_decl_942 d)
      (Nat.cast_nonneg (C g))
    (by positivity) (h g d hd) (by positivity) hY subset_rfl) ?_ (le_of_eq ?_)
  · rintro K ⟨hK, aux_sym_568, hidx⟩
    obtain ⟨hm0, h_step_23288, hprimes⟩ := AuxNs2405.AuxNs247.AuxNs6386.prime_prod_le_lem index
        K hidx
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, hK, hprimes⟩
    refine AuxNs2405.AuxNs247.AuxNs6386.aux_le_lem_5327 ha (le_trans ?_ aux_sym_568)
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h_step_23288
  · rw [Real.rpow_add h_step_54353]
    ring

end aux_sym_4781.aux_sym_2335.AuxNs239
