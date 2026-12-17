module

public import Proofs.Measure.MeasureZmodFilter12
public import Proofs.Measure.MeasureMatrixDetLe8
public import Proofs.Measure.MeasureMatrixZmodLe8
public import Proofs.Measure.MeasureMatrixZmod13
public import Proofs.Measure.MeasureZmodFilter42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureZmodNs66

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111 aux_sym_10207.Pair

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem aux_le_lem_2960 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 8 := by
  have aux_sym_6595 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [aux_sym_6595]
  have aux_sym_8407 := aux_lem_16462 (c := 16) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

private theorem aux_le_lem_711 {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 3)) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have aux_sym_7858 : -((1 / 3 : ℝ) ^ 3) = -(1 / 27) := by norm_num
  rw [aux_sym_7858]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add aux_sym_4786, Real.rpow_sub aux_sym_4786, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le, mul_assoc, ← Real.rpow_add aux_sym_4786]
    norm_num
  have aux_sym_8407 := aux_lem_16462 (c := 3) hT (u := -(1 / 2)) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have aux_sym_6691 := aux_lem_16462 (c := 9) hT (u := 2 / 1000 - 1) (v := -(1 / 27)) (by norm_num) (by norm_num)
  have aux_sym_5404 := aux_lem_16462 (c := 48) hT (u := 3 / 1000 - 21) (v := -(1 / 27)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

theorem zmod_dist_le_of_log_lem_7 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (Q α) (g α))
    (hst : ∀ α, AuxNs5949 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (aux_sym_5417 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (h_step_27813 : AuxNs2909 (aux_sym_352 X A)) :
    sc.ω.AuxNs6603 (aux_sym_7357.aux_decl_302 sc 5 / 8) fun P =>
      ∀ E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
        (∀ α, aux_sym_297 (fun o => E o α ≠ aux_sym_4713 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (w.A.auxDef_6224 P (zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A)))
          ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A)) ≤ aux_sym_7357.aux_decl_302 sc 3 := by
  classical
  obtain ⟨aux_sym_8951, h_step_55190, h_step_50953⟩ := aux_sym_9897
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_8951
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_step_50861
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_step_39045
  have aux_sym_4153 : 1 ≤ a := Real.one_le_rpow (le_trans (one_le_pow₀ (by norm_num)) aux_sym_8951) (by norm_num)
  have h_step_55367 : (N : ℝ) ≤ a := hnm
  have hwt : ∀ α : Φ × Fin (r + 1), (aux_sym_10207.Pair.wt ρ₀ α : ℝ) ≤ a := fun α => by
    refine le_trans ?_ hρ
    simp only [aux_sym_10207.Pair.wt, NNReal.coe_add, NNReal.coe_natCast]
    gcongr
    exact_mod_cast Nat.sub_le r α.2
  have hr1 : (r : ℝ) + 1 ≤ 2 * a := by
    have : (r : ℝ) ≤ a := le_trans (by simp) hρ
    linarith
  have h_step_31128 := sc.aux_sym_3445
  have h_step_43370 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ a := fun P hP => by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 (sc.aux_sym_7862 P hP).2
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ a := h_step_55190
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω
    (dist_finset_le_of_zmod_lem_5 ⟨aux_sym_8951, h_step_55190, h_step_50953⟩ v ρ₀ hρ J aux_sym_5417 hnm X A h_step_27813)
    (zmod_dist_le_of_nnreal_lem_4 ⟨aux_sym_8951, h_step_55190, h_step_50953⟩ v J hnm X A h_step_27813)) (by simpa [aux_sym_7357.aux_decl_302] using aux_le_lem_2960 aux_sym_8951) ?_
  rintro P h_step_32314 ⟨aux_sym_9197, aux_sym_2752⟩ E hE h_step_37732
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P h_step_32314
  obtain ⟨E₁, h_step_31769, h_step_34240, h_step_53553⟩ := zmod_lem_126 X A h_step_27813 E hE h_step_37732
  obtain ⟨h_step_20940, hA, -⟩ := aux_sym_3104.1 h_step_31769
  have h_step_44322 := aux_lem_18355 v h_step_31769
  obtain ⟨hI, hU⟩ := of_zmod_lem_133 h_step_44322
  let κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ sc.n) := fun α z => (((z.val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  let E' : Φ × Fin (r + 1) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n) := fun α o => zmodDef_77 v (E₁ o) α + κ α (A o α)
  have h_step_44198 : ∀ α, AuxNs2909 (E' α) := fun α => by
    obtain ⟨hF, -, hi⟩ := aux_sym_3104.1 (hU α)
    exact (Indep.aux_sym_4519 hF hi fun c => Equiv.addRight (κ α c)).1
  have h_step_46314 : ∀ α, aux_sym_297 (fun o => E' α o ≠ aux_sym_4713 _ (aux_sym_1850 fun o' => zmodDef_66 (A o') (aux_decl_980 v (lift (X o'))) α) o) ≤
      3 * (sc.T ^ 4)⁻¹ := fun α => by
    have h := le_of_zmod_lem_74 v aux_sym_6589 X A h_step_27813 E₁ (q₀ := ∑ β, (Q' β : ℝ))
      (fun β => Finset.single_le_sum (fun β _ => Nat.cast_nonneg (Q' β)) (Finset.mem_univ β)) h_step_53553 α
    refine le_trans h (aux_le_lem_8252 aux_sym_8951 h_step_39045 h_step_50953 sc.aux_sym_1729 sc.fld_2523 ?_ ?_)
    · have h_step_53543 : 0 ≤ sc.τ / sc.T := by positivity
      exact mul_le_mul hr1 (mul_le_mul_of_nonneg_right h_step_55367 h_step_53543) (by positivity) (by positivity)
    · have h_step_17494 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hsum : ((r : ℝ) + 1) * 3 ^     r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by
        rw [Finset.mul_sum]
        calc ∑ β, ((r : ℝ) + 1) * 3 ^ r * (Q' β : ℝ) ≤ ∑ _β : Φ × Fin (r + 1), Q α * (sc.T ^ (10 : ℕ))⁻¹ := by
              refine Finset.sum_le_sum fun β _ => ?_
              rw [le_mul_inv_iff₀ (by positivity)]
              nlinarith [hQ α β]
          _ = N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by simp [h_step_50861]
      have h_step_42554 : (sc.T ^ (10 : ℕ))⁻¹ = sc.T ^ (-(10 : ℝ)) := by
        rw [Real.rpow_neg aux_sym_4786.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [div_le_iff₀ h_step_17494]
      calc ((r : ℝ) + 1) * 3 ^ r * ∑ β, (Q' β : ℝ) ≤ N * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := hsum
        _ ≤ a * (Q α * (sc.T ^ (10 : ℕ))⁻¹) := by gcongr
        _ = a * sc.T ^ (-(10 : ℝ)) * Q α := by rw [h_step_42554]; ring
  have aux_sym_4271 : ∀ α, dist (w.A.auxDef_6224 P ((J α).Y fun o => zmodDef_66 (A o) (aux_decl_980 v (lift (X o))) α))
      (w.aux_decl_194 P sc.n (g α) (E' α)) ≤ 3 / sc.T := fun α => aux_sym_2752 α (E' α) (h_step_44198 α) (h_step_46314 α)
  have h_step_30459 := (aux_iff_lem_1763 (E := fun α o => A o α)).1 hA
  have hA' : ∀ α, Loc fun o => A o α := fun α => (h_step_30459.1 α).1
  have h_step_19831 : aux_sym_4518 Finset.univ (fun α => aux_sym_10207.Pair.wt ρ₀ α • w.aux_decl_194 P sc.n (g α) (E' α)) ⊞₂
        aux_sym_4646 (w.A.res P) (fun α o => A o α) (aux_sym_10207.Pair.wt ρ₀) =
      (w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (fun α => zmodPrimeNnrealDef_6 (w.sys P h7) sc.n (aux_sym_10207.Pair.wt ρ₀ α • g α) (E' α)) ⊞₂
        aux_sym_4646 (w.core P).W' (fun α o => A o α) (aux_sym_10207.Pair.wt ρ₀)) := by
    rw [Core.aux_eq_lem_1073, aux_sym_9833.eq_of_finset_lem_235 (w.core P), aux_sym_9833.eq_of_nnreal_lem_73 _ (w.core P) hA']
    congr 1
    congr 1
    funext α
    simp only [AuxNs1686.aux_decl_194, h7, ↓reduceDIte]
    rw [Cone.aux_lem_17964 (w.sys P h7) (hst α) _ (h_step_44198 α), Core.eq_of_nnreal_lem_250]
  have h_step_33420 := finset_of_zmod_nnreal_lem_7 (w := w) P h7 sc.n ρ₀ hst hg (fun o => zmodDef_77 v (E₁ o)) A hI hU κ
  have h_step_49326 := finset_of_zmod_nnreal_lem (w := w) P h7 sc.n v ρ₀ hst E₁ h_step_20940 A hA
  have ht' : ((r : ℝ) + 1) * (2 * N * (sc.τ / sc.T)) ≤ sc.T ^ (-(84 : ℝ)) := by
    have h_step_53543 : 0 ≤ sc.τ / sc.T := by positivity
    refine le_trans ?_ (aux_le_lem_3600 aux_sym_8951 h_step_39045 h_step_50953 sc.aux_sym_1729 sc.fld_2523 h_step_31128)
    have : 2 * (N : ℝ) * (sc.τ / sc.T) ≤ 2 * a * (sc.τ / sc.T) := by gcongr
    exact mul_le_mul hr1 this (by positivity) (by positivity)
  have h_step_19734 : sc.T ^ (-(84 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (le_trans (one_le_pow₀ (by norm_num)) aux_sym_8951) (by norm_num)
  have hD := dist_log_le_of_zmod_lem_17 (w := w) P sc.n v (nnrealDef_48 ρ₀ g) (fun φ i => of_nnreal_lem_244 (hst (φ, i)) _)
    (ϱ := a) (fun φ i m μ => by
      simp only [nnrealDef_48, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      have h1 : ((g (φ, i) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hg (φ, i) m μ
      have h2 := hwt (φ, i)
      simp only [aux_sym_10207.Pair.wt] at h2
      have h3 : (0 : ℝ) ≤ ((g (φ, i) m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith [NNReal.coe_nonneg ((((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀))])
    E₁ E h_step_20940 hE (t := 2 * N * (sc.τ / sc.T)) (by positivity) (le_trans ht' h_step_19734) h_step_34240
  have h12 : dist (aux_sym_4518 Finset.univ (fun α => aux_sym_10207.Pair.wt ρ₀ α •
        w.A.auxDef_6224 P ((J α).Y fun o => zmodDef_66 (A o) (aux_decl_980 v (lift (X o))) α)) ⊞₂
          aux_sym_4646 (w.A.res P) (fun α o => A o α) (aux_sym_10207.Pair.wt ρ₀))
      (aux_sym_4518 Finset.univ (fun α => aux_sym_10207.Pair.wt ρ₀ α • w.aux_decl_194 P sc.n (g α) (E' α)) ⊞₂
        aux_sym_4646 (w.A.res P) (fun α o => A o α) (aux_sym_10207.Pair.wt ρ₀)) ≤ a * a * 3 / sc.T := by
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
    calc ∑ α ∈ Finset.univ, dist (aux_sym_10207.Pair.wt ρ₀ α •
            w.A.auxDef_6224 P ((J α).Y fun o => zmodDef_66 (A o) (aux_decl_980 v (lift (X o))) α))
            (aux_sym_10207.Pair.wt ρ₀ α • w.aux_decl_194 P sc.n (g α) (E' α))
        ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), a * (3 / sc.T) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [aux_sym_10020.dist_eq_of_nnreal_lem]
          exact mul_le_mul (hwt α) (aux_sym_4271 α) dist_nonneg (by linarith)
      _ = N * (a * (3 / sc.T)) := by simp [h_step_50861]
      _ ≤ a * (a * (3 / sc.T)) := by gcongr
      _ = a * a * 3 / sc.T := by ring
  have h_step_27729 : dist ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E₁ v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A))
      ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A)) ≤
      dist ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E₁ v))
        ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v)) := by
    rw [Core.aux_eq_lem_1073, Core.aux_eq_lem_1073]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have h_step_35462 : aux_sym_4518 Finset.univ (fun α => aux_sym_10207.Pair.wt ρ₀ α • w.aux_decl_194 P sc.n (g α) (E' α)) ⊞₂
        aux_sym_4646 (w.A.res P) (fun α o => A o α) (aux_sym_10207.Pair.wt ρ₀) =
      (w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E₁ v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A) :=
    h_step_19831.trans ((congrArg (w.core P).aux_decl_62 h_step_33420).trans (congrArg (w.core P).aux_decl_62 h_step_49326.symm))
  have h_step_660 : 0 ≤ (sc.n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have hk := aux_le_lem_3633 aux_sym_8951 h_step_39045 (by positivity) ht' h_step_660 (h_step_43370 P h_step_32314)
  have h_step_33511 : (Fintype.card Φ : ℝ) ≤ a := by
    refine le_trans ?_ h_step_55367
    rw [h_step_50861, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith [show (0 : ℝ) ≤ Fintype.card Φ from Nat.cast_nonneg _, show (0 : ℝ) ≤ r from Nat.cast_nonneg _]
  have hz : (Fintype.card Φ : ℝ) * (4 * a * (r + 1) *
      aux_sym_406 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P)) ≤ 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by
    have h_step_18868 : 0 ≤ aux_sym_406 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P) := Real.sqrt_nonneg _
    calc (Fintype.card Φ : ℝ) * (4 * a * (r + 1) * aux_sym_406 ((r + 1) * (2 * N * (sc.τ / sc.T))) (sc.n * Real.log P))
        ≤ a * (4 * a * (2 * a) * (2 * sc.T ^ (-(21 : ℝ)))) := by gcongr
      _ = 16 * a ^ 3 * sc.T ^ (-(21 : ℝ)) := by ring
  rw [h_step_35462] at h12
  have hfin := aux_le_lem_711 aux_sym_8951 h_step_39045 aux_sym_9197 h12 (le_trans (le_trans h_step_27729 hD) hz)
  have h_step_35581 := dist_triangle4 (w.A.auxDef_6224 P (zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A)))
    (aux_sym_4518 Finset.univ (fun α => aux_sym_10207.Pair.wt ρ₀ α •
        w.A.auxDef_6224 P ((J α).Y fun o => zmodDef_66 (A o) (aux_decl_980 v (lift (X o))) α)) ⊞₂
          aux_sym_4646 (w.A.res P) (fun α o => A o α) (aux_sym_10207.Pair.wt ρ₀))
    (aux_sym_4518 Finset.univ (fun α => aux_sym_10207.Pair.wt ρ₀ α • w.aux_decl_194 P sc.n (g α) (E' α)) ⊞₂
        aux_sym_4646 (w.A.res P) (fun α o => A o α) (aux_sym_10207.Pair.wt ρ₀))
    ((w.core P).aux_decl_62 (zmodFinsetDef_11 P sc.n (nnrealDef_48 ρ₀ g) E v ⊞₂ zmodNnrealFinsetDef_23 P ρ₀ A))
  rw [h_step_35462] at h_step_35581
  have aux_sym_7858 : aux_sym_7357.aux_decl_302 sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [aux_sym_7858]
  exact h_step_35581.trans hfin


end aux_sym_10207.aux_sym_86.MeasureZmodNs66
