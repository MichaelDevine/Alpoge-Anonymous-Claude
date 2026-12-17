module

public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Measure.MeasureFilterDistLe14

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs5013
open aux_sym_10020

variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F}

theorem dist_le_of_nnreal_lem_53 (aux_sym_10730 : A.AuxNs1526 y) {r : ℝ} (hy : y.AuxNs381 r) (t : ℝ≥0) :
    ∃ y', A.AuxNs1526 y' ∧ aux_sym_10033.AuxNs2652 y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧
      dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.aux_lem_9704 (aux_sym_10730.smul t) one_pos
  set w := (t • y).aux_decl_82 1 θ one_pos
  refine ⟨w.aux_sym_366 (-θ), ((aux_sym_10730.smul t).aux_decl_82 θ one_pos).aux_sym_366 _,
    AuxNs2793.aux_lem_31817 (hy.smul t) hθ, ?_, ?_⟩
  · rw [AuxNs2793.aux_eq_lem_9841, ← d.aux_sym_2338 t 0 y, aux_sym_6440.aux_eq_lem_6083]
    exact hD
  · have hm := AuxNs2793.aux_sym_1852 A
    have e₁ : dist (w.aux_sym_366 (-θ)) w ≤ 1 := by
      rw [aux_sym_6440.dist_eq_lem_42 hm, abs_neg, abs_of_nonneg hθ.1]
      exact hθ.2.le
    have e₂ : dist w (t • y) ≤ 1 := by
      simpa [hm, dist_comm] using aux_sym_6440.dist_le_lem_299 (θ := θ) one_pos (t • y)
    linarith [dist_triangle (w.aux_sym_366 (-θ)) w (t • y)]

theorem log_sum_le_of_finset_lem_18 {C : ℝ} (hA : d.aux_decl_646 C) {r : ℕ} (hr : 1 ≤ r) (aux_sym_10730 : A.AuxNs1526 y)
    (aux_sym_403 : A.AuxNs1526 z) (hy : aux_sym_10033.AuxNs2652 y r) (hz : aux_sym_10033.AuxNs2652 z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.aux_sym_139 P y z * Real.log P ≤
      d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := aux_iff_lem_984.2 hy
  have aux_sym_7331 := aux_iff_lem_984.2 hz
  have box := hA.box y z 1 r one_pos hr' aux_sym_10730 aux_sym_403 my aux_sym_7331
  have part := (d.log_lem_53 one_pos aux_sym_10730 aux_sym_403 my aux_sym_7331).sum_le_tsum T fun P _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (aux_sym_279.aux_le_lem_7000 P y z)
  have aux_sym_5417 : Real.log (2 * r / 1) ≤ 2 * r := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hC := mul_le_mul_of_nonneg_left aux_sym_5417 (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [AuxNs273.logSumDef_11] at box
  simp only [mul_comm (A.aux_sym_139 _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure AuxNs3724 (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.AuxNs1526 Y
  mean : Y.aux_sym_181 = ∑ l ∈ s, (y l).aux_sym_181
  aux_sym_4207 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤
      ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W),
    f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.auxDef_6224 P Y) (f (∑ l ∈ s, a l)) ≤
      ∑ l ∈ s, dist (A.auxDef_6224 P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem card_exists_of_finset_lem {C : ℝ} (hA : d.aux_decl_646 C) {r ρ : ℕ} (hρ : 1 ≤ ρ)
    (fin : ∀ l, A.AuxNs1526 (y l)) (aux_sym_5829 : ∀ l, aux_sym_10033.AuxNs2652 (y l) r) (s : Finset ι)
    (hs : s.card * r ≤ ρ) :
    ∃ Y err, aux_sym_10033.AuxNs2652 Y (s.card * r) ∧ AuxNs3724 d y C ρ s Y err := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, by simpa using aux_sym_10033.AuxNs2652.aux_sym_256,
      ⟨aux_sym_279.AuxNs1526.aux_sym_256, by simp [aux_sym_6440.aux_sym_8397], fun _ => le_rfl, fun T => by simp [d.aux_lem_13119], ?_⟩⟩
    intro P W _ f a h0 _
    have h : A.auxDef_6224 P 0 = 0 := aux_sym_6440.aux_eq_zero_lem_473 _ _ _
    simp [h, h0]
  | @insert l s hl ih =>
    rw [Finset.card_insert_of_notMem hl] at hs ⊢
    have hs' : s.card * r ≤ ρ := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hs
    obtain ⟨Y, err, aux_sym_4378, hY⟩ := ih hs'
    have ly : aux_sym_10033.AuxNs2652 (y l) ρ := (aux_sym_5829 l).mono (le_trans (by nlinarith) hs)
    have h_step_21430 : aux_sym_10033.AuxNs2652 Y ρ := aux_sym_4378.mono hs'
    refine ⟨y l ⊞₂ Y, fun P => A.aux_sym_139 P (y l) Y + err P, ?_,
      ⟨(fin l).box hY.fin, ?_, fun P => add_nonneg (aux_sym_279.aux_le_lem_7000 P _ _) (hY.aux_sym_4207 P),
        ?_, ?_⟩⟩
    · simpa [add_mul, add_comm] using (aux_sym_5829 l).box aux_sym_4378
    · rw [aux_sym_6440.aux_eq_lem_2289, hY.mean, Finset.sum_insert hl]
    · intro T
      have k := log_sum_le_of_finset_lem_18 d hA hρ (fin l) hY.fin ly h_step_21430 T
      have h := hY.height T
      rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      push_cast
      simp only [add_mul, one_mul, Finset.sum_add_distrib]
      linarith
    · intro P W _ f a h0 hf
      simp only [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      rw [hf]
      have c0 := aux_sym_279.aux_le_lem_7000 P (y l) Y
      have e0 := hY.aux_sym_4207 P
      have s1 := Real.abs_le_sqrt ((d.dist_le_lem_179 one_pos (fin l) hY.fin (aux_iff_lem_984.2 ly)
        (aux_iff_lem_984.2 h_step_21430) P).1.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
            _ ≤ 8 * (ρ : ℝ) * (A.aux_sym_139 P (y l) Y + err P)))
      have s2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
        8 * (ρ : ℝ) * err P ≤ 8 * ρ * (A.aux_sym_139 P (y l) Y + err P))
      rw [abs_of_nonneg dist_nonneg] at s1
      have := mul_le_mul_of_nonneg_left s2 s.card.cast_nonneg
      push_cast
      linarith [hY.red P f a h0 hf,
        dist_lem_19 (A.auxDef_6224 P (y l)) (A.auxDef_6224 P Y) (f (a l)) (f (∑ l ∈ s, a l)),
        dist_triangle (A.auxDef_6224 P (y l ⊞₂ Y)) (A.auxDef_6224 P (y l) ⊞₂ A.auxDef_6224 P Y)
          (f (a l) ⊞₂ f (∑ l ∈ s, a l))]
end aux_sym_4249.AuxNs1028.AuxNs5013
