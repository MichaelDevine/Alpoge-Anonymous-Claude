module

public import Proofs.Measure.MeasureIntegralEventuallyIff
public import Proofs.General.AuxModule39
import Proofs.Measure.MeasureFilterDistEqZero
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

variable {A : aux_sym_279}

abbrev aux_decl_646 (d : AuxNs273 A) (C : ℝ) : Prop := d.aux_decl_646 C

structure IsRat (d : AuxNs273 A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.AuxNs1526 y
  mean : y.aux_sym_181 = 0
  range : aux_sym_740 y R
  ht : d.D y ≤ B

theorem aux_lem_33451 (A : aux_sym_279) : A.toAuxStruct53.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall (A.dense ι), 2, by norm_num, by norm_num⟩
instance : A.toAuxStruct53.IsDense := aux_lem_33451 A

theorem aux_eq_lem_4943 (A : aux_sym_279) : aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
theorem aux_eq_lem_8263 (P) (g : auxDef_4947) (y : A.M.F) : A.auxDef_6224 P (g • y) = g • A.auxDef_6224 P y := aux_sym_279.aux_lem_31005 P g y
theorem aux_eq_lem_3563 (P) (y : A.M.F) : (A.auxDef_6224 P y).aux_sym_181 = y.aux_sym_181 ∧ aux_sym_2804 (A.auxDef_6224 P y) = aux_sym_2804 y :=
  ⟨aux_sym_279.aux_eq_lem_3563 P y, aux_sym_279.aux_eq_lem_7953 P y⟩
theorem aux_lem_20003 (P) (y z : A.M.F) : dist (A.auxDef_6224 P y) (A.auxDef_6224 P z) ≤ dist y z := by
  simpa using (aux_sym_279.aux_lem_20003 P).dist_le_mul y z
theorem aux_lem_19495 (P) {y : A.M.F} {δ R : ℝ} :
    (aux_sym_740 y R → aux_sym_740 (A.auxDef_6224 P y) R) ∧ (auxDef_4865 y δ R → auxDef_4865 (A.auxDef_6224 P y) δ R) :=
  aux_lem_23010 _ (A.aux_sym_9838 P) (A.aux_eq_lem_1295 P)
theorem aux_eq_lem_6944 (P) {Γ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) : A.auxDef_6224 P (aux_sym_9505 A.toAuxStruct53 Z) = aux_sym_9505 (A.res P) Z :=
  A.aux_eq_lem_9831 P (aux_lem_15041 h)
theorem eq_of_finset_lem_141 (P) (I : Finset aux_sym_247) : A.auxDef_6224 P (finsetDef_215 A.toAuxStruct53 I) = finsetDef_215 (A.res P) I :=
  A.aux_eq_lem_9831 P (of_finset_lem_193 I)
theorem aux_exists_lem_83 {y : A.M.F} (h : A.AuxNs1526 y) : ∃ I, AuxNs6681 I y :=
  h.aux_lem_3492.imp fun I hI => of_finset_lem_191 fun t => aux_sym_3844.aux_mem_lem_2453 (hI I subset_rfl t)
theorem aux_lem_17726 {y : A.M.F} (h : y.aux_sym_181 = 0) : AuxNs3846 y := aux_lem_25551 A.prod h

variable {d : AuxNs273 A} {C : ℝ}
private theorem aux_eq_lem_9841 (y : A.M.F) (c : ℝ) : d.D (y.aux_sym_366 c) = d.D y := by simpa using d.aux_sym_2338 1 c y
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩
set_option linter.unusedVariables false
theorem aux_sym_256 (hA : aux_decl_646 d C) : IsRat d 0 0 0 :=
  ⟨.aux_sym_256, aux_sym_6440.aux_sym_8397, ⟨aux_sym_6440.aux_eq_lem_12571 (by simp), fun _ => aux_sym_6440.aux_eq_lem_3421⟩, d.aux_lem_13119.le⟩
theorem g (hA : aux_decl_646 d C) (h : IsRat d y R B) (g : auxDef_4947) : IsRat d (g • y) R B :=
  ⟨h.fin.aux_sym_192 g, (aux_eq_lem_2011 g y).2.trans h.mean, (aux_lem_28232 (δ := 0) g).1 h.range, (d.aux_eq_lem_5493 g h.fin).trans_le h.ht⟩
theorem smul (hA : aux_decl_646 d C) (h : IsRat d y R B) (c : ℝ≥0) : IsRat d (c • y) (c * R) (c * B) :=
  ⟨h.fin.smul c, by rw [aux_sym_6440.aux_sym_1080, h.mean, mul_zero], h.range.smul c, by
    rw [← aux_eq_lem_9841 _ 0, d.aux_sym_2338]
    exact mul_le_mul_of_nonneg_left h.ht c.2⟩
theorem aux_sym_2728 (hA : aux_decl_646 d C) (h : A.AuxNs1526 y) (hR : aux_sym_740 y R) : IsRat d y.aux_sym_2728 (R + |y.aux_sym_181|) (d.D y) :=
  ⟨h.aux_sym_366 _, aux_sym_6440.aux_eq_zero_lem_991 (aux_eq_lem_4943 A) y, abs_neg y.aux_sym_181 ▸ hR.aux_sym_366 _, (aux_eq_lem_9841 y _).le⟩
theorem aux_decl_133 (hA : aux_decl_646 d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.aux_decl_133 a).aux_sym_2728 (a + |(y.aux_decl_133 a).aux_sym_181|) B :=
  (aux_sym_2728 hA (h.fin.aux_decl_133 a) (of_nnreal_lem_88 a y)).mono le_rfl ((d.le_of_nnreal_lem_203 h.fin a).trans h.ht)
theorem aux_decl_82 (hA : aux_decl_646 d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.AuxNs1526 w ∧ auxDef_4865 w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.aux_sym_181| ≤ 2 * δ := by
  obtain ⟨θ, ⟨aux_sym_10320, θ₁⟩, hD⟩ := d.aux_lem_9704 h.fin hδ
  have step : ∀ a, ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  have aux_sym_3679 : dist ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) y ≤ 2 * δ := by
    have shift := aux_sym_6440.dist_eq_lem_42 (aux_eq_lem_4943 A) (y.aux_decl_82 δ θ hδ) (-θ)
    have round := aux_sym_6440.dist_le_lem_299 (θ := θ) hδ y
    rw [aux_eq_lem_4943 A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg aux_sym_10320] at shift
    linarith [dist_triangle ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)) (y.aux_decl_82 δ θ hδ) y]
  refine ⟨_, (h.fin.aux_decl_82 θ hδ).aux_sym_366 _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩, ?_, aux_sym_3679,
    (dist_le_lem_184 (aux_eq_lem_4943 A) _ h.mean).2.trans aux_sym_3679⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-R' / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    exact top_le_iff.1 (h.range.1.ge.trans ((y.anti (by linarith)).trans (step _).ge))
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact (step a).trans (h.range.2 _ (by linarith))
  · exact (aux_eq_lem_9841 _ _).trans_le (hD.trans h.ht)
end IsRat
set_option linter.unusedVariables false in
theorem sum_eq_lem_898 (hA : aux_decl_646 d C) {z : A.M.F} (h : A.AuxNs1526 z) {ϑ : ℝ} (aux_sym_4395 : 0 < ϑ) {r : ℕ} (hz : auxDef_4865 z ϑ (r * ϑ)) :
    (∀ a, A.AuxNs1526 (aux_sym_6440.aux_sym_294 (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (aux_sym_6440.aux_sym_294 (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .aux_sym_294 (h.2 a), ?_⟩
  rw [AuxNs273.D, AuxNs3783.integral_lem_8 aux_sym_4395 hz d.deg d.aux_lem_32774 d.aux_eq_zero_lem_858 le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.aux_eq_lem_1792]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

theorem dist_log_le_lem_22 (hA : aux_decl_646 d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.AuxNs1526 (y' ⊞₂ z') ∧ aux_sym_740 (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.auxDef_6224 P (y' ⊞₂ z')) (A.auxDef_6224 P y' ⊞₂ A.auxDef_6224 P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.auxDef_6224 P y') (A.auxDef_6224 P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', aux_sym_10730, my, aux_sym_2073, ny, -⟩ := hy.aux_decl_82 hA hδ le_rfl
  obtain ⟨z', aux_sym_403, aux_sym_7331, aux_sym_1382, nz, -⟩ := hz.aux_decl_82 hA hδ le_rfl
  have h_step_470 : AuxNs3783 y' δ S := ⟨my.1, my.2.mono hR⟩
  have aux_sym_2529 : AuxNs3783 z' δ S := ⟨aux_sym_7331.1, aux_sym_7331.2.mono hR'⟩
  have hS : δ ≤ S := by linarith [hy.range.aux_le_lem_111 (aux_eq_lem_4943 A)]
  have h_step_11691 : 0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS aux_sym_10730 aux_sym_403 h_step_470 aux_sym_2529
  have log : C * S * Real.log (2 * S / δ) ≤ C * S * (2 * S / δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (mul_nonneg hA.nonneg h_step_11691)
  have part : ∀ T : Finset Nat.Primes, ∑ P ∈ T, A.aux_sym_139 P y' z' * Real.log (P : ℕ) + d.D (y' ⊞₂ z') ≤
      B + B' + C * S * (2 * S / δ) := fun T => by
    have := (d.log_lem_53 hδ aux_sym_10730 aux_sym_403 h_step_470 aux_sym_2529).sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (aux_sym_279.aux_le_lem_7000 ℓ y' z')
    simp only [AuxNs273.logSumDef_11] at box
    simp only [mul_comm (A.aux_sym_139 _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.aux_sym_139 P y' z', ny, nz, aux_sym_10730.box aux_sym_403, (my.2.box aux_sym_7331.2).mono (by linarith),
    by simpa using part ∅, fun P => aux_sym_279.aux_le_lem_7000 P y' z',
    fun T => by linarith [part T, d.aux_sym_3481 (aux_sym_10730.box aux_sym_403)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.dist_le_lem_179 hδ aux_sym_10730 aux_sym_403 h_step_470 aux_sym_2529 P
  refine ⟨gp, ?_⟩
  rw [dist_lem, dist_lem, aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953]
  linarith

end aux_sym_4249.aux_sym_1256
