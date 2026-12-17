module
public import Proofs.Metric.DistNnrealFinset24
public import Proofs.ZMod.ZmodNnrealCard3
public import Proofs.Metric.DistNnrealFinset22
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Finset.LogNnrealFinsetEq4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686)

theorem dist_sqrt_le_lem_3 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {aux_sym_9753 : ℕ} [NeZero aux_sym_9753] (aux_sym_3147 : σ → ℕ)
    [∀ α, NeZero (aux_sym_3147 α)] (aux_sym_2075 : ∀ α, aux_sym_3147 α ∣ aux_sym_9753) (Ω : σ → ℕ)
    (h_step_42673 : ∀ α, (aux_sym_1797 → ZMod (aux_sym_3147 α)) → w.A.M.F) (h_step_38141 S : σ → (aux_sym_1797 → ZMod aux_sym_9753) → w.A.M.F)
    (h_step_20285 : ∀ α X, AuxNs2909 X → aux_sym_34 X (h_step_42673 α X) ∧ (h_step_42673 α X).aux_sym_181 = 0)
    (h_step_49671 : ∀ α X, AuxNs2909 X → aux_sym_34 X (h_step_38141 α X) ∧ (h_step_38141 α X).aux_sym_181 = 0)
    (hS : ∀ α X, AuxNs2909 X → aux_sym_34 X (S α X) ∧ (S α X).aux_sym_181 = 0) (r : ℝ≥0) {ρ : ℝ}
    (h_step_43767 : ∀ α (X : aux_sym_1797 → ZMod aux_sym_9753), AuxNs2909 X →
      dist ((h_step_42673 α (zmodDef_109 (aux_sym_3147 α) X) ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (X ω).val / Ω α)) ⊞₂
          (h_step_38141 α X ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (X ω).val / Ω α)))
        (S α X ⊞₂ (2 * r) • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (X ω).val / Ω α)) ≤ ρ)
    (L : σ × Fin N → aux_sym_1797 → ZMod aux_sym_9753) (hL : AuxNs2909 fun ω k => L k ω) :
    dist ((aux_sym_4518 Finset.univ (fun k : σ × Fin N => h_step_42673 k.1 (zmodDef_109 (aux_sym_3147 k.1) (L k))) ⊞₂
          r • aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ⊞₂
        (aux_sym_4518 Finset.univ (fun k : σ × Fin N => h_step_38141 k.1 (L k)) ⊞₂
          r • aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)))
      (aux_sym_4518 Finset.univ (fun k : σ × Fin N => S k.1 (L k)) ⊞₂
          (2 * r) • aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ≤
      ρ * Real.sqrt (Fintype.card σ * N) := by
  classical
  obtain ⟨h_step_8996, h_step_26368⟩ := aux_iff_lem_1763.1 hL
  haveI aux_sym_6589 : ∀ k : σ × Fin N, NeZero (aux_sym_9753 / aux_sym_3147 k.1) := fun k =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne aux_sym_9753)) (aux_sym_2075 k.1))
      (Nat.pos_of_ne_zero (NeZero.ne (aux_sym_3147 k.1)))).ne'⟩
  have h_step_9400 := (aux_iff_lem_1763.1 (of_zmod_lem_212 (fun k : σ × Fin N => aux_sym_3147 k.1) (fun k => aux_sym_9753 / aux_sym_3147 k.1)
    (fun k => Nat.mul_div_cancel' (aux_sym_2075 k.1)) L hL)).1
  have h_step_43605 : ∀ k : σ × Fin N, AuxNs2909 (zmodDef_109 (aux_sym_3147 k.1) (L k)) := fun k =>
    aux_sym_1069.aux_sym_9113 (h_step_9400 k)
  have h_step_25688 : ∀ k : σ × Fin N, Loc (fun ω => (L k ω).val / Ω k.1) := fun k => (h_step_26368.1 k).comp (fun x : ZMod aux_sym_9753 => x.val / Ω k.1)
  have h_step_11507 : ∀ k : σ × Fin N, auxDef_10189 (fun ω => (L k ω).val / Ω k.1) (L k) := fun k ω ω' h => by
    simp only [h]
  have h_step_32887 : AuxNs2970 fun k : σ × Fin N => fun ω => (L k ω).val / Ω k.1 := AuxNs2970.aux_lem_11121 h_step_26368 h_step_11507
  have h_step_41594 : aux_sym_9505 w.A.toAuxStruct53 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) =
      aux_sym_4518 Finset.univ (fun k : σ × Fin N => aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)) :=
    (finset_eq_lem_162 w.A h_step_32887 h_step_25688).symm
  have hcf : ∀ k : σ × Fin N, auxDef_10189 (zmodDef_109 (aux_sym_3147 k.1) (L k)) (L k) := fun k ω ω' h => by
    simp only [zmodDef_109, h]
  have ha : ∀ k : σ × Fin N, aux_sym_34 (L k) (h_step_42673 k.1 (zmodDef_109 (aux_sym_3147 k.1) (L k))) ∧
      (h_step_42673 k.1 (zmodDef_109 (aux_sym_3147 k.1) (L k))).aux_sym_181 = 0 := fun k =>
    ⟨((h_step_20285 k.1 _ (h_step_43605 k)).1).mono (hcf k), (h_step_20285 k.1 _ (h_step_43605 k)).2⟩
  have hb : ∀ k : σ × Fin N, aux_sym_34 (L k) (h_step_38141 k.1 (L k)) ∧ (h_step_38141 k.1 (L k)).aux_sym_181 = 0 := fun k => h_step_49671 k.1 _ (h_step_8996 k)
  have hs : ∀ k : σ × Fin N, aux_sym_34 (L k) (S k.1 (L k)) ∧ (S k.1 (L k)).aux_sym_181 = 0 := fun k => hS k.1 _ (h_step_8996 k)
  have hf : ∀ k : σ × Fin N, aux_sym_34 (L k) (aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)) ∧
      (aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)).aux_sym_181 = 0 := fun k =>
    ⟨(aux_sym_9660 (W := w.A.toAuxStruct53) (h_step_25688 k)).mono (h_step_11507 k), aux_eq_zero_lem_1234 _ (h_step_25688 k)⟩
  rw [h_step_41594, finset_of_nnreal_lem_7 w.A h_step_26368 _ _ _ ha hb hf r, finset_eq_of_nnreal_lem_4 w.A h_step_26368 _ _ hs hf r]
  have hcone : ∀ k : σ × Fin N, AuxNs5943 (auxDef_11741 w.A (L k)) := fun k => aux_lem_16178 w.A (L k)
  have hx : ∀ k : σ × Fin N, ((h_step_42673 k.1 (zmodDef_109 (aux_sym_3147 k.1) (L k)) ⊞₂
      r • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (h_step_38141 k.1 (L k) ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1))) ∈ auxDef_11741 w.A (L k) := fun k =>
    (hcone k).box _ ((hcone k).box _ (ha k) _ ((hcone k).smul r _ (hf k)))
      _ ((hcone k).box _ (hb k) _ ((hcone k).smul r _ (hf k)))
  have hx' : ∀ k : σ × Fin N, (S k.1 (L k) ⊞₂ (2 * r) • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)) ∈
      auxDef_11741 w.A (L k) := fun k => (hcone k).box _ (hs k) _ ((hcone k).smul _ _ (hf k))
  have hsq := dist_finset_eq_lem_8 w.A h_step_26368 _ _ hx hx'
  have hk : ∀ k : σ × Fin N, dist ((h_step_42673 k.1 (zmodDef_109 (aux_sym_3147 k.1) (L k)) ⊞₂
      r • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (h_step_38141 k.1 (L k) ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)))
      (S k.1 (L k) ⊞₂ (2 * r) • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)) ≤ ρ := fun k =>
    h_step_43767 k.1 (L k) (h_step_8996 k)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  rcases isEmpty_or_nonempty (σ × Fin N) with he | aux_sym_8036
  · have : dist (aux_sym_4518 Finset.univ fun k : σ × Fin N => ((h_step_42673 k.1 (zmodDef_109 (aux_sym_3147 k.1) (L k)) ⊞₂
        r • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (h_step_38141 k.1 (L k) ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1))))
        (aux_sym_4518 Finset.univ fun k : σ × Fin N =>
          S k.1 (L k) ⊞₂ (2 * r) • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)) ^ 2 = 0 := by
      rw [hsq]; simp
    have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [h0]; simp
  · obtain ⟨k₀⟩ := aux_sym_8036
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle : ∑ k : σ × Fin N, dist ((h_step_42673 k.1 (zmodDef_109 (aux_sym_3147 k.1) (L k)) ⊞₂
        r • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (h_step_38141 k.1 (L k) ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)))
        (S k.1 (L k) ⊞₂ (2 * r) • aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L k ω).val / Ω k.1)) ^ 2 ≤
        Fintype.card (σ × Fin N) * ρ ^ 2 := by
      calc _ ≤ ∑ _k : σ × Fin N, ρ ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
        _ = _ := by simp
    rw [← hsq] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card (σ × Fin N) * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card (σ × Fin N)) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end aux_sym_9833
