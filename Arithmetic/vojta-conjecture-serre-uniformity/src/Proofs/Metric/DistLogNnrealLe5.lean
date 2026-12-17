module

public import Proofs.Measure.MeasureIntegrableIntegral25
public import Proofs.Measure.MeasureFilterDistLe2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs5013
open aux_sym_10020

variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F}

theorem dist_le_of_nnreal_lem_53 (aux_sym_10730 : A.AuxNs1526 y) {r : ℝ} (hy : y.AuxNs381 r) (t : ℝ≥0) :
    ∃ y', A.AuxNs1526 y' ∧ aux_sym_10033.AuxNs2652 y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.aux_lem_9704 (aux_sym_10730.smul t) one_pos
  refine ⟨((t • y).aux_decl_82 1 θ one_pos).aux_sym_366 (-θ), ((aux_sym_10730.smul t).aux_decl_82 θ one_pos).aux_sym_366 _,
    AuxNs2793.aux_lem_31817 (hy.smul t) hθ, ?_, ?_⟩
  · rw [AuxNs2793.aux_eq_lem_9841, ← d.aux_sym_2338 t 0 y, aux_sym_6440.aux_eq_lem_6083]
    exact hD
  · have shift := aux_sym_6440.dist_eq_lem_42 (AuxNs2793.aux_sym_1852 A) ((t • y).aux_decl_82 1 θ one_pos) (-θ)
    have round := aux_sym_6440.dist_le_lem_299 (θ := θ) one_pos (t • y)
    rw [AuxNs2793.aux_sym_1852, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).aux_decl_82 1 θ one_pos).aux_sym_366 (-θ)) ((t • y).aux_decl_82 1 θ one_pos) (t • y), hθ.2]

theorem log_sum_le_of_finset_lem_18 {C : ℝ} (hA : d.aux_decl_646 C) {r : ℕ} (hr : 1 ≤ r) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z)
    (hy : aux_sym_10033.AuxNs2652 y r) (hz : aux_sym_10033.AuxNs2652 z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.aux_sym_139 P y z * Real.log P ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := aux_iff_lem_984.2 hy
  have aux_sym_7331 := aux_iff_lem_984.2 hz
  have box := hA.box y z 1 r one_pos hr' aux_sym_10730 aux_sym_403 my aux_sym_7331
  have part := (d.log_lem_53 one_pos aux_sym_10730 aux_sym_403 my aux_sym_7331).sum_le_tsum T fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (aux_sym_279.aux_le_lem_7000 ℓ y z)
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have aux_sym_2476 := mul_le_mul_of_nonneg_left log (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [AuxNs273.logSumDef_11, div_one] at box
  simp only [mul_comm (A.aux_sym_139 _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure AuxNs3724 (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.AuxNs1526 Y
  mean : Y.aux_sym_181 = ∑ l ∈ s, (y l).aux_sym_181
  aux_sym_4207 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤ ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W), f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.auxDef_6224 P Y) (f (∑ l ∈ s, a l)) ≤ ∑ l ∈ s, dist (A.auxDef_6224 P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem card_exists_of_finset_lem {C : ℝ} (hA : d.aux_decl_646 C) {r ρ : ℕ} (hρ : 1 ≤ ρ) (fin : ∀ l, A.AuxNs1526 (y l))
    (aux_sym_5829 : ∀ l, aux_sym_10033.AuxNs2652 (y l) r) (s : Finset ι) (hs : s.card * r ≤ ρ) :
    ∃ Y err, aux_sym_10033.AuxNs2652 Y (s.card * r) ∧ AuxNs3724 d y C ρ s Y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, 0, aux_sym_10033.AuxNs2652.aux_sym_256.aux_sym_224 (Nat.zero_le _), .aux_sym_256, by simp [aux_sym_6440.aux_sym_8397], fun _ => le_rfl,
      fun T => by simp [d.aux_lem_13119], fun P W _ f a f₀ _ => ?_⟩
    have : A.auxDef_6224 P 0 = 0 := by simpa using aux_sym_279.eq_of_nnreal_lem_449 P 0 (0 : A.M.F)
    simp [this, f₀]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨Y, err, aux_sym_1053, h⟩ := ih (by omega)
    have h_step_18501 : aux_sym_10033.AuxNs2652 (y l) ρ := (aux_sym_5829 l).aux_sym_224 (by omega)
    have h_step_25575 : aux_sym_10033.AuxNs2652 Y ρ := aux_sym_1053.aux_sym_224 (by omega)
    have col := fun P => aux_sym_279.aux_le_lem_7000 P (y l) Y
    refine ⟨y l ⊞₂ Y, fun P => A.aux_sym_139 P (y l) Y + err P, ((aux_sym_5829 l).aux_lem_26659 aux_sym_1053).aux_sym_224 ?_, (fin l).box h.fin, ?_,
      fun P => add_nonneg (col P) (h.aux_sym_4207 P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [aux_sym_6440.aux_eq_lem_2289, h.mean, Finset.sum_cons]
    · have step := log_sum_le_of_finset_lem_18 d hA hρ (fin l) h.fin h_step_18501 h_step_25575 T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := (d.dist_le_lem_179 one_pos (fin l) h.fin (aux_iff_lem_984.2 h_step_18501) (aux_iff_lem_984.2 h_step_25575) P).1
      have mono : ∀ {e : ℝ}, e ≤ A.aux_sym_139 P (y l) Y + err P → √(8 * ρ * e) ≤ √(8 * ρ * (A.aux_sym_139 P (y l) Y + err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.aux_sym_4207 P)))
      have aux_sym_6542 := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := dist_lem_19 (A.auxDef_6224 P (y l)) (A.auxDef_6224 P Y) (f (a l)) (f (∑ l ∈ s, a l))
      have aux_sym_9805 := dist_triangle (A.auxDef_6224 P (y l ⊞₂ Y)) (A.auxDef_6224 P (y l) ⊞₂ A.auxDef_6224 P Y) (f (a l) ⊞₂ f (∑ l ∈ s, a l))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]

end aux_sym_4249.AuxNs1028.AuxNs5013
