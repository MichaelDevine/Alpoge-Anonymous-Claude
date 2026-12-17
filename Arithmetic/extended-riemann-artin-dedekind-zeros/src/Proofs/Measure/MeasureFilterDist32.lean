module
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.General.AuxModule39
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem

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
  ⟨fun ι _ => Set.eq_univ_of_forall fun S ε hε => A.dense ι S ε hε,
    ⟨2, by norm_num, by norm_num⟩⟩

instance : A.toAuxStruct53.IsDense := aux_lem_33451 A

theorem aux_eq_lem_4943 (A : aux_sym_279) : aux_sym_127 (A.M.Sub Unit) = 1 := aux_sym_3844.aux_sym_10508.trans A.mass

theorem aux_eq_lem_8263 (P) (g : auxDef_4947) (y : A.M.F) : A.auxDef_6224 P (g • y) = g • A.auxDef_6224 P y :=
  aux_sym_279.aux_lem_31005 P g y

theorem aux_eq_lem_3563 (P) (y : A.M.F) : (A.auxDef_6224 P y).aux_sym_181 = y.aux_sym_181 ∧ aux_sym_2804 (A.auxDef_6224 P y) = aux_sym_2804 y :=
  ⟨aux_sym_279.aux_eq_lem_3563 P y, aux_sym_279.aux_eq_lem_7953 P y⟩

theorem aux_lem_20003 (P) (y z : A.M.F) : dist (A.auxDef_6224 P y) (A.auxDef_6224 P z) ≤ dist y z := by
  simpa using (aux_sym_279.aux_lem_20003 P).dist_le_mul y z

theorem aux_lem_19495 (P) {y : A.M.F} {δ R : ℝ} :
    (aux_sym_740 y R → aux_sym_740 (A.auxDef_6224 P y) R) ∧ (auxDef_4865 y δ R → auxDef_4865 (A.auxDef_6224 P y) δ R) :=
  aux_lem_23010 (A.red P) (A.aux_sym_9838 P) (A.aux_eq_lem_1295 P)

theorem aux_eq_lem_6944 (P) {Γ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) :
    A.auxDef_6224 P (aux_sym_9505 A.toAuxStruct53 Z) = aux_sym_9505 (A.res P) Z :=
  aux_sym_279.aux_eq_lem_1852 P (aux_lem_15041 h)

theorem eq_of_finset_lem_141 (P) (I : Finset aux_sym_247) : A.auxDef_6224 P (finsetDef_215 A.toAuxStruct53 I) = finsetDef_215 (A.res P) I :=
  aux_sym_279.aux_eq_lem_1852 P (of_finset_lem_193 I)

theorem aux_exists_lem_83 {y : A.M.F} (h : A.AuxNs1526 y) : ∃ I, AuxNs6681 I y := by
  obtain ⟨I, hI⟩ := h.aux_lem_3492
  refine ⟨I, fun g I' hg hd => aux_sym_6440.ext (funext fun a => ?_)⟩
  exact AuxStruct26.Hom.aux_eq_lem_9532 _ (ψ := AuxStruct26.Hom.aux_decl_6 _)
    (fun U hU => eq_of_finset_lem_263 hg hd.symm hU) (hI I le_rfl a)

theorem aux_lem_17726 {y : A.M.F} (h : y.aux_sym_181 = 0) : AuxNs3846 y := fun p hp => by
  have e := aux_sym_6440.aux_eq_lem_6867 (aux_eq_lem_4943 A) y p
  rw [A.aux_eq_zero_lem_467 p hp, aux_eq_zero_lem_235, h, zero_mul] at e
  linarith

variable {d : AuxNs273 A} {C : ℝ}
private theorem aux_eq_lem_9841 (y : A.M.F) (c : ℝ) : d.D (y.aux_sym_366 c) = d.D y := by
  simpa using d.aux_sym_2338 1 c y

private theorem dist_le_lem_382 (w y : A.M.F) (hy : y.aux_sym_181 = 0) : |w.aux_sym_181| ≤ dist w y := by
  have e := aux_sym_6440.dist_eq_lem_100 (aux_eq_lem_4943 A) w y
  rw [hy, sub_zero] at e
  exact abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist w.aux_sym_2728 y.aux_sym_2728)]) dist_nonneg)

namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩

theorem aux_sym_256 (hA : aux_decl_646 d C) : IsRat d 0 0 0 := by
  have e := aux_sym_6440.aux_sym_1080 0 (0 : A.M.F)
  rw [aux_sym_10020.zero_smul'] at e
  refine ⟨aux_sym_279.AuxNs1526.aux_sym_256, by simpa using e, ⟨?_, fun a ha => ?_⟩, d.aux_lem_13119.le⟩ <;>
    simp [aux_sym_6440.aux_sym_8603, *]

theorem g (hA : aux_decl_646 d C) (h : IsRat d y R B) (g : auxDef_4947) : IsRat d (g • y) R B :=
  ⟨h.fin.aux_sym_192 g, (A.toAuxStruct53.aux_eq_lem_14757 g y).trans h.mean,
    (aux_lem_28232 (δ := 0) g).1 h.range, (d.aux_eq_lem_5493 g h.fin).trans_le h.ht⟩

theorem smul (hA : aux_decl_646 d C) (h : IsRat d y R B) (c : ℝ≥0) :
    IsRat d (c • y) (c * R) (c * B) := by
  refine ⟨h.fin.smul c, by rw [aux_sym_6440.aux_sym_1080, h.mean, mul_zero], h.range.smul c, ?_⟩
  simpa using mul_le_mul_of_nonneg_left h.ht c.2 |>.trans_eq' (d.aux_sym_2338 c 0 y).symm

theorem aux_sym_2728 (hA : aux_decl_646 d C) (h : A.AuxNs1526 y) (hR : aux_sym_740 y R) :
    IsRat d y.aux_sym_2728 (R + |y.aux_sym_181|) (d.D y) :=
  ⟨h.aux_sym_366 _, aux_sym_6440.aux_eq_zero_lem_991 (aux_eq_lem_4943 A) y,
    by have e := hR.aux_sym_366 (-y.aux_sym_181); rwa [abs_neg] at e, (aux_eq_lem_9841 y _).le⟩

theorem aux_decl_133 (hA : aux_decl_646 d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.aux_decl_133 a).aux_sym_2728 (a + |(y.aux_decl_133 a).aux_sym_181|) B :=
  ⟨(h.fin.aux_decl_133 a).aux_sym_366 _, aux_sym_6440.aux_eq_zero_lem_991 (aux_eq_lem_4943 A) _,
    by have e := (of_nnreal_lem_88 a y).aux_sym_366 (-(y.aux_decl_133 a).aux_sym_181); rwa [abs_neg] at e,
    (aux_eq_lem_9841 _ _).trans_le ((d.le_of_nnreal_lem_203 h.fin a).trans h.ht)⟩

theorem aux_decl_82 (hA : aux_decl_646 d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ)
    (hR : R + 2 * δ ≤ R') :
    ∃ w, A.AuxNs1526 w ∧ auxDef_4865 w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧
      |w.aux_sym_181| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hD⟩ := d.aux_lem_9704 h.fin hδ
  have hm := aux_eq_lem_4943 A
  have st : ∀ a, ((y.aux_decl_82 δ θ hδ).aux_sym_366 (-θ)).step a =
    y.step (θ + δ * ⌈a / δ⌉) := by simp
  have hl := Int.ceil_lt_add_one (-R' / δ)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at hl
  have d₁ := aux_sym_6440.dist_eq_lem_42 hm (y.aux_decl_82 δ θ hδ) (-θ)
  have d₂ := aux_sym_6440.dist_le_lem_299 (θ := θ) hδ y
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at d₂
  rw [abs_neg, abs_of_nonneg hθ.1] at d₁
  have aux_sym_3679 := (dist_triangle _ _ y).trans (add_le_add d₁.le d₂)
  refine ⟨_, (h.fin.aux_decl_82 θ hδ).aux_sym_366 _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩,
    (aux_eq_lem_9841 _ _).trans_le (hD.trans h.ht), by linarith [hθ.2],
    (dist_le_lem_382 _ y h.mean).trans (by linarith [hθ.2])⟩
  · rw [st, st, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · exact (st _).trans (top_unique (h.range.1 ▸ y.anti (by linarith [hθ.2])))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (st a).trans (h.range.2 _ (by linarith [hθ.1]))

end IsRat
theorem sum_eq_lem_898 (hA : aux_decl_646 d C) {z : A.M.F} (h : A.AuxNs1526 z) {ϑ : ℝ} (aux_sym_4395 : 0 < ϑ) {r : ℕ}
    (hz : auxDef_4865 z ϑ (r * ϑ)) :
    (∀ a, A.AuxNs1526 (aux_sym_6440.aux_sym_294 (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (aux_sym_6440.aux_sym_294 (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => aux_sym_279.AuxNs1526.aux_sym_294 (h.2 a), ?_⟩
  simp only [AuxNs273.aux_eq_lem_1792, Finset.sum_neg_distrib, mul_neg]
  rw [AuxNs273.D, (show AuxNs3783 z ϑ (r * ϑ) from ⟨hz.1, hz.2⟩).integral_lem_8 aux_sym_4395 d.deg d.aux_lem_32774
    d.aux_eq_zero_lem_858 le_rfl, neg_inj]
  congr 1
  refine Finset.sum_bij (fun v _ => ((v : ℕ) : ℤ) + 1 - r) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) (fun v _ => by push_cast; ring_nf) <;> (try simp only [Finset.mem_Ioc] at *)
  · omega
  · exact Fin.ext (by omega)
  · exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩

theorem dist_log_le_lem_22 (hA : aux_decl_646 d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B)
    (hz : IsRat d z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.AuxNs1526 (y' ⊞₂ z') ∧
      aux_sym_740 (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes,
        ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.auxDef_6224 P (y' ⊞₂ z')) (A.auxDef_6224 P y' ⊞₂ A.auxDef_6224 P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.auxDef_6224 P y') (A.auxDef_6224 P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', aux_sym_10730, my, aux_sym_2073, aux_sym_8322, -⟩ := hy.aux_decl_82 hA hδ le_rfl
  obtain ⟨z', aux_sym_403, aux_sym_7331, aux_sym_1382, aux_sym_9322, -⟩ := hz.aux_decl_82 hA hδ le_rfl
  have h_step_1536 : AuxNs3783 y' δ S := ⟨my.1, my.2.mono hR⟩
  have aux_sym_10239 : AuxNs3783 z' δ S := ⟨aux_sym_7331.1, aux_sym_7331.2.mono hR'⟩
  have h_step_12408 := hy.range.aux_le_lem_111 (aux_eq_lem_4943 A)
  have box := hA.box y' z' δ S hδ (by linarith) aux_sym_10730 aux_sym_403 h_step_1536 aux_sym_10239
  have hS : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have aux_sym_5417 := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hS).trans
    (sub_le_self _ one_pos.le)) (mul_nonneg hA.nonneg (by linarith : 0 ≤ S))
  have col := fun ℓ : Nat.Primes =>
    mul_nonneg (Real.log_natCast_nonneg ℓ) (aux_sym_279.aux_le_lem_7000 ℓ y' z')
  have hT := fun T => (d.log_lem_53 hδ aux_sym_10730 aux_sym_403 h_step_1536 aux_sym_10239).sum_le_tsum T fun ℓ _ => col ℓ
  have h0 := hT ∅
  rw [Finset.sum_empty] at h0
  simp only [AuxNs273.logSumDef_11] at box
  refine ⟨y', z', fun P => A.aux_sym_139 P y' z', aux_sym_8322, aux_sym_9322, aux_sym_10730.box aux_sym_403, (my.2.box aux_sym_7331.2).mono (by linarith),
    by linarith, fun P => aux_sym_279.aux_le_lem_7000 P _ _, fun T => ?_, fun P => ?_⟩
  · simp only [mul_comm (A.aux_sym_139 _ y' z')]
    linarith [hT T, d.aux_sym_3481 (aux_sym_10730.box aux_sym_403)]
  · obtain ⟨h₁, h₂⟩ := d.dist_le_lem_179 hδ aux_sym_10730 aux_sym_403 h_step_1536 aux_sym_10239 P
    refine ⟨h₁, ?_⟩
    rw [dist_lem, dist_lem, aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953]
    linarith

end aux_sym_4249.aux_sym_1256
