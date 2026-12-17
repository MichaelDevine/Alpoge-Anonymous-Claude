import Proofs.General.AuxLemmas1378
import Proofs.Topology.ZmodPrimeFilter16

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs430.aux_sym_8188.AuxNs3238
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs430

theorem sum_eq_lem_372 {A : aux_sym_279} (d : AuxNs273 A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263}
    {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.aux_eq_lem_5493 (F.g v)⁻¹ (F.E.fin v)
    rw [F.aux_sym_5829 v] at e ⊢
    have back : A.toAuxStruct53.aux_sym_192 (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]

theorem aux_eq_lem_12023 {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') :
    (F.E.aux_sym_5734 : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]

theorem aux_lem_5033 : auxDef_1386 := by
  intro _hV hW h_step_21272 h_step_41735 h_step_32289
  obtain ⟨-, -, -, -, -, -, -, -, -, aux_sym_5815, -, -, aux_sym_1263, aux_sym_3036, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T h_step_6258 hH hT
  obtain ⟨-, aux_sym_4074, aux_sym_10268⟩ := h_step_6258
  obtain ⟨aux_sym_3986, h_step_55707, h_step_6164, aux_sym_10411⟩ := S.hA.goodReduction F.E
  have h_step_10213 : (F.E.aux_sym_5734 : ℝ) = k * ρ := aux_eq_lem_12023 F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, aux_sym_3986 P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * F.aux_decl_350 S := by
    intro t
    refine (h_step_6164 t).trans (le_of_eq ?_)
    rw [h_step_10213, sum_eq_lem_372 d F, F.aux_sym_7207]
    unfold aux_sym_2482.aux_decl_350
    ring
  have m1 := aux_sym_1263 S aux_sym_3986 (2 * ((k : ℝ) * ρ) * F.aux_decl_350 S) S.η h_step_55707 S.fld_2681 hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 aux_sym_4074) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have aux_sym_5417 : 0 ≤ Real.log ((H : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have h_step_34140 : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul h_step_34140 e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have aux_sym_6438 := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have aux_sym_1112 := aux_sym_3036 S s.2 T aux_sym_4074 (by push_cast; exact hb2)
  have aux_sym_9946 := aux_sym_5815 S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧
        IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => aux_sym_3036 S (s.1 - N v * s.2) T (sub_ne_zero.2 (aux_sym_10268 v))
        (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨aux_sym_10729, c1, h1⟩ := m1
  obtain ⟨aux_sym_7296, c2, h2⟩ := aux_sym_1112
  obtain ⟨aux_sym_1455, aux_sym_10146, h3⟩ := aux_sym_9946
  refine ⟨aux_sym_10729 ∪ aux_sym_7296 ∪ aux_sym_1455, ?_, ?_⟩
  · have u1 := Finset.card_union_le (aux_sym_10729 ∪ aux_sym_7296) aux_sym_1455
    have aux_sym_8753 := Finset.card_union_le aux_sym_10729 aux_sym_7296
    have hc : ((aux_sym_10729 ∪ aux_sym_7296 ∪ aux_sym_1455).card : ℝ) ≤ aux_sym_10729.card + aux_sym_7296.card + aux_sym_1455.card := by
      have : (aux_sym_10729 ∪ aux_sym_7296 ∪ aux_sym_1455).card ≤ aux_sym_10729.card + aux_sym_7296.card + aux_sym_1455.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at aux_sym_10146
    calc ((aux_sym_10729 ∪ aux_sym_7296 ∪ aux_sym_1455).card : ℝ) ≤ aux_sym_10729.card + aux_sym_7296.card + aux_sym_1455.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.aux_decl_350 S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, aux_sym_4104⟩, aux_sym_8842⟩ := hB
    have aux_sym_1323 : aux_sym_3986 P ≤ S.η := h1 P hP hB1
    obtain ⟨aux_sym_1492, -⟩ := h2 P hP aux_sym_4104
    have aux_sym_4257 := h3 P hP aux_sym_8842
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 :=
        fun e => aux_sym_1492 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (aux_sym_4257 v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨aux_sym_8407, aux_sym_6691⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have aux_sym_3679 := AuxNs2799.zmod_dist_le_lem_17 F.E F.aux_sym_9587 P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((aux_sym_10411 P E' red).2 s off).trans (by
        rw [h_step_10213]
        exact mul_le_mul_of_nonneg_left aux_sym_1323 (by positivity))) hinj hP2 hP1
    exact ⟨aux_sym_1492, hinj, hP1, Real.le_sqrt_of_sq_le aux_sym_3679⟩

end aux_sym_5167.E.AuxNs430.aux_sym_8188.AuxNs3238
