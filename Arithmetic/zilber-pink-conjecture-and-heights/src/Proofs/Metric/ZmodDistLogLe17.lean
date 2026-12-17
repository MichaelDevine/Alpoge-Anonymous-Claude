module
public import Proofs.Metric.ZmodDistLog15
public import Proofs.ZMod.ZmodNnrealCard3
public import Proofs.Measure.MeasureZmodNnrealLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
namespace AuxNs1673
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem zmod_log_le_of_dist_lem (w : AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] {N aux_sym_9753 : ℕ} [NeZero aux_sym_9753]
    (Ω : σ → ℕ) (h_step_38558 : ∀ α, Ω α ∣ aux_sym_9753) (h_step_12600 : ∀ α, 1 ≤ Ω α) {T z : ℝ} (hT : 100 ≤ T)
    (h_step_25988 : ∀ α, T ^ 41 ≤ (Ω α : ℝ)) (Ps : Finset Nat.Primes) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T)
    (h_step_9512 : Real.log aux_sym_9753 ≤ z) (h_step_36618 : z ≤ T)
    (aux_sym_9593 : σ × Fin N → aux_sym_1797 → ZMod aux_sym_9753) (h_step_29163 : AuxNs2909 fun ω k => aux_sym_9593 k ω) (S : σ → (aux_sym_1797 → ZMod aux_sym_9753) → w.A.M.F)
    (h_step_4236 : ∀ α, Eqv (S α)) (h_step_47938 : ∀ α X, AuxNs2909 X → (S α X).aux_sym_181 = 0)
    (hnorm : ∀ α X, AuxNs2909 X → aux_sym_2804 (S α X) ≤ 2 * Real.sqrt (2 * T))
    (hshift : ∀ α X, AuxNs2909 X → ∀ (Δ : Type) [Fintype Δ] (Z : aux_sym_1797 → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ T) →
        dist (S α (aux_sym_76 X (κ ∘ Z)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) (S α X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 Z) ≤ (T ^ 20)⁻¹)
    (hpos : ∀ α X, AuxNs2909 X → ∀ (Δ : Type) (Z : aux_sym_1797 → Δ), Loc Z → H Z ≤ T ^ 10 →
        -(T ^ 20)⁻¹ ≤ aux_sym_6129 (S α X) (aux_sym_9505 w.A.toAuxStruct53 Z))
    (h_step_19489 : ∀ α X, AuxNs2909 X → aux_sym_6129 (S α X) (aux_sym_9505 w.A.toAuxStruct53 (fun ω => (X ω).val / Ω α)) ≤ (T ^ 20)⁻¹)
    (s : σ → Nat.Primes → ℝ) (aux_sym_3442 : Nat.Primes → ℝ) (hs0 : ∀ α P, 0 ≤ s α P)
    (h_step_10875 : ∀ α P, s α P ≤ aux_sym_3442 P) (h_step_15372 : ∀ P, 0 ≤ aux_sym_3442 P) :
    aux_sym_2836 (finsetDef_274 Ps (fun P => aux_sym_4518 Finset.univ fun k : σ × Fin N =>
             (s k.1 P).toNNReal • aux_sym_9505 w.A.toAuxStruct53
               (fun ω => (((aux_sym_9593 k ω).val : ZMod (P : ℕ)), (aux_sym_9593 k ω).val / Ω k.1, (0 : Fin 1)))))
        (aux_sym_4518 Finset.univ (fun k : σ × Fin N => S k.1 (aux_sym_9593 k)) ⊞₂
          (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => (aux_sym_9593 k ω).val / Ω k.1)) -
      2 * aux_sym_2836 (finsetDef_274 Ps (fun P => aux_sym_4518 Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • aux_sym_9505 w.A.toAuxStruct53
            (fun ω => (((aux_sym_9593 k ω).val : ZMod (P : ℕ)), (aux_sym_9593 k ω).val / Ω k.1, (0 : Fin 1)))))
        ((⌈T ^ 3⌉₊ : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => (aux_sym_9593 k ω).val / Ω k.1)) ≤
      ∑ P ∈ Ps, Real.log P *
        (∑ aux_sym_2730 : σ × Fin N, s aux_sym_2730.1 P * Real.log P + aux_sym_3442 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * aux_sym_2300 (2 * (T ^ 40)⁻¹) (2 * T)))) +
          2 * aux_sym_2804 (aux_sym_4518 Finset.univ (fun k : σ × Fin N => S k.1 (aux_sym_9593 k)) ⊞₂
            (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • aux_sym_9505 w.A.toAuxStruct53
              (fun ω (k : σ × Fin N) => (aux_sym_9593 k ω).val / Ω k.1)).aux_sym_2728) ∧
    distSumDef (finsetDef_274 Ps (fun P => aux_sym_4518 Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • aux_sym_9505 w.A.toAuxStruct53
            (fun ω => (((aux_sym_9593 k ω).val : ZMod (P : ℕ)), (aux_sym_9593 k ω).val / Ω k.1, (0 : Fin 1))))) ≤
      ∑ P ∈ Ps, Real.log P * (aux_sym_3442 P * Real.sqrt (Fintype.card (σ × Fin N) * z)) := by
  have h_step_41466 : (0 : ℝ) < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have hqv : ∀ k : σ × Fin N, aux_sym_9753 = Ω k.1 * (aux_sym_9753 / Ω k.1) := fun k => (Nat.mul_div_cancel' (h_step_38558 k.1)).symm
  have aux_sym_10642 : ∀ k : σ × Fin N, NeZero (aux_sym_9753 / Ω k.1) := fun k =>
    ⟨Nat.pos_iff_ne_zero.mp (Nat.div_pos (Nat.le_of_dvd (NeZero.pos aux_sym_9753) (h_step_38558 k.1)) (h_step_12600 k.1))⟩
  have h_step_41280 : finsetDef_274 Ps (fun P => aux_sym_4518 Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => (((aux_sym_9593 k ω).val : ZMod (P : ℕ)), (aux_sym_9593 k ω).val / Ω k.1, (0 : Fin 1)))) =
      zmodNnrealFinsetDef_5 w (Ω := fun k : σ × Fin N => Ω k.1) (v := fun k => aux_sym_9753 / Ω k.1) Ps aux_sym_9593
        (fun P k => (s k.1 P).toNNReal) := by
    simp only [zmodNnrealFinsetDef_5, aux_sym_4646]
    congr 1
    funext P
    congr 1
    funext k
    congr 1
    exact zmod_eq_lem_194 _ _ (hqv k) (aux_sym_9593 k)
  have hlt : ∀ (α : σ) (x : ZMod aux_sym_9753), x.val / Ω α < aux_sym_9753 / Ω α := fun α x =>
    Nat.div_lt_div_of_lt_of_dvd (h_step_38558 α) (ZMod.val_lt x)
  have h_step_11551 : ∀ (X : aux_sym_1797 → ZMod aux_sym_9753) (α : σ), aux_sym_9505 w.A.toAuxStruct53 (fun ω => (X ω).val / Ω α) =
      aux_sym_9505 w.A.toAuxStruct53 (zmodDef_211 (Ω α) (aux_sym_9753 / Ω α) X) := by
    intro X α
    apply aux_eq_lem_12077
    · intro ω ω' h
      simp only [zmodDef_211] at h
      have := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hlt α (X ω)), ZMod.val_cast_of_lt (hlt α (X ω'))] at this
    · intro ω ω' h
      simp only [zmodDef_211, h]
  have h_step_44367 : aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => (aux_sym_9593 k ω).val / Ω k.1) =
      aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => zmodDef_211 (Ω k.1) (aux_sym_9753 / Ω k.1) (aux_sym_9593 k) ω) := by
    apply aux_eq_lem_12077
    · intro ω ω' h
      funext k
      have h' := congrFun h k
      simp only [zmodDef_211] at h'
      have := congrArg ZMod.val h'
      rwa [ZMod.val_cast_of_lt (hlt k.1 (aux_sym_9593 k ω)), ZMod.val_cast_of_lt (hlt k.1 (aux_sym_9593 k ω'))] at this
    · intro ω ω' h
      funext k
      simp only [zmodDef_211, congrFun h k]
  refine ⟨?_, ?_⟩
  · have hr1 : 1 ≤ ⌈T ^ 3⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h_step_660 : ∀ P ∈ Ps, Real.log (P : ℕ) ≤ T := fun P hP => by
      have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      linarith [Real.log_le_sub_one_of_pos hP0, hPs P hP]
    have h_step_3808 : ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ) * T ≤ T ^ 10 := by
      push_cast
      have aux_sym_9278 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ aux_sym_9572
      have h_step_48368 : (⌈T ^ 3⌉₊ : ℝ) ≤ T ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      calc 2 * (⌈T ^ 3⌉₊ : ℝ) * T ≤ 2 * (2 * T ^ 3) * T := by gcongr; linarith
        _ = 4 * T ^ 4 := by ring
        _ ≤ T * T ^ 4 := by gcongr; linarith
        _ = T ^ 5 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have aux_sym_10464 : 2 * T ≤ T ^ 10 := by
      calc 2 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) h_step_41466.le
        _ = T ^ 2 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have key := log_nnreal_le_of_zmod_lem_2 w (σ := σ × Fin N) (q := fun _ => aux_sym_9753) (Ω := fun k => Ω k.1)
      (v := fun k => aux_sym_9753 / Ω k.1) hqv (fun k => S k.1) (fun k => h_step_4236 k.1)
      (fun k X hX => h_step_47938 k.1 X hX) h_step_29163 Ps (fun P k => (s k.1 P).toNNReal)
      (fun P => (aux_sym_3442 P).toNNReal) (fun P k => Real.toNNReal_le_toNNReal (h_step_10875 k.1 P)) ⌈T ^ 3⌉₊ hr1
      (T := 2 * T) (τ := (T ^ 40)⁻¹) (σ₀ := (T ^ 20)⁻¹) (κ₁ := (T ^ 20)⁻¹) (κ₂ := (T ^ 20)⁻¹)
      (fun P hP k => by
        have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
        have aux_sym_2439 : (0 : ℝ) < (aux_sym_9753 : ℝ) := by exact_mod_cast NeZero.pos aux_sym_9753
        rw [Real.log_mul hP0.ne' aux_sym_2439.ne']
        linarith [h_step_660 P hP])
      (fun P hP k => by
        rw [div_le_iff₀ (by linarith [h_step_25988 k.1, pow_pos h_step_41466 41]), ← div_eq_inv_mul,
          le_div_iff₀ (pow_pos h_step_41466 40)]
        calc (P : ℝ) * T ^ 40 ≤ T * T ^ 40 := by gcongr; exact hPs P hP
          _ = T ^ 41 := by ring
          _ ≤ _ := h_step_25988 k.1)
      (by
        rw [inv_le_comm₀ (pow_pos h_step_41466 40) (by norm_num)]
        calc (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
          _ ≤ T := by linarith
          _ ≤ T ^ 40 := le_self_pow₀ aux_sym_9572 (by norm_num))
      (fun k => hnorm k.1 (aux_sym_9593 k) (aux_lem_23252 h_step_29163 k))
      (fun P hP k Δ _ Z κ h_step_23585 h_step_46249 hH hκ => hshift k.1 (aux_sym_9593 k) (aux_lem_23252 h_step_29163 k) Δ Z κ h_step_23585 h_step_46249
        (le_trans hH (le_trans (mul_le_mul_of_nonneg_left (h_step_660 P hP) (Nat.cast_nonneg _)) h_step_3808))
        (fun d => by
          obtain ⟨h0, h1⟩ := hκ d
          have : (κ d : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
          rw [abs_of_nonneg (by exact_mod_cast h0)]
          linarith [hPs P hP]))
      (fun k Δ Z h_step_46249 hH => hpos k.1 (aux_sym_9593 k) (aux_lem_23252 h_step_29163 k) Δ Z h_step_46249 (le_trans hH aux_sym_10464))
      (fun k => by
        rw [← h_step_11551]
        exact h_step_19489 k.1 (aux_sym_9593 k) (aux_lem_23252 h_step_29163 k))
    have e1 : aux_sym_4518 Finset.univ (fun k : σ × Fin N => S k.1 (aux_sym_9593 k)) ⊞₂
        (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => (aux_sym_9593 k ω).val / Ω k.1) =
        aux_sym_4518 Finset.univ (fun k : σ × Fin N => S k.1 (aux_sym_9593 k)) ⊞₂
        ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53
          (fun ω (k : σ × Fin N) => zmodDef_211 (Ω k.1) (aux_sym_9753 / Ω k.1) (aux_sym_9593 k) ω) := by
      rw [h_step_44367]
      push_cast
      rfl
    have e2 : (⌈T ^ 3⌉₊ : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => (aux_sym_9593 k ω).val / Ω k.1) =
        ((⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53
          (fun ω (k : σ × Fin N) => zmodDef_211 (Ω k.1) (aux_sym_9753 / Ω k.1) (aux_sym_9593 k) ω) := by
      rw [h_step_44367]
    rw [h_step_41280, e2, e1]
    refine key.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Real.coe_toNNReal _ (h_step_15372 P)]
    simp only [Real.coe_toNNReal _ (hs0 _ _)]
    ring
  · rw [h_step_41280]
    exact log_sqrt_le_of_zmod_lem w (σ := σ × Fin N) (q := fun _ => aux_sym_9753) (Ω := fun k => Ω k.1)
      (v := fun k => aux_sym_9753 / Ω k.1) hqv h_step_29163 Ps (fun P k => (s k.1 P).toNNReal) aux_sym_3442
      (fun P k => by rw [Real.coe_toNNReal _ (hs0 _ _)]; exact h_step_10875 k.1 P) (fun k => h_step_9512)

end AuxNs1673
end aux_sym_9833
