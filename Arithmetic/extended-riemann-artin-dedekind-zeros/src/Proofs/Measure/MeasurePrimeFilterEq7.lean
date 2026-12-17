module
public import Proofs.Measure.MeasurePrimeFilterLt2
public import Proofs.Measure.MeasurePolyPrime4
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Topology.PrimeTendstoEventuallyLe3
public import Proofs.Measure.MeasurePolyTendstoLe3
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.LinearMap.LinearMapZmodPrimeEq3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs5758.AuxNs5848
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 M}

theorem aux_eq_lem_11361 {a b K : ℝ} (h : ∀ D : ℕ, |a - b| ≤ K / (p : ℝ) ^ D) : a = b := by
  have lim := aux_sym_10207.AuxNs2450.AuxNs3848.aux_sym_7972 p K
  have h0 : |a - b| ≤ 0 := ge_of_tendsto' lim h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

theorem aux_eq_lem_16156 {L : Type*} [aux_sym_7861 L] (e : AuxNs723 L) (x : aux_sym_6440 L) : aux_sym_2804 (e • x) = aux_sym_2804 x := by
  have h := AuxNs723.aux_sym_3973 e x x
  rw [aux_sym_2604, aux_sym_2604] at h
  exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 h

theorem aux_lem_11219 (aux_sym_6054 : ∀ a, N.up.aux_decl_3 {a} = 0) (h_step_3933 : N.up.aux_sym_181 = 0) (h_step_3918 : N.aux_sym_9054.aux_sym_181 = 0)
    {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥)
    {C : ℝ≥0} (h_step_9145 : 0 < C)
    (h_step_42453 : ∀ s : (aux_sym_7932 p)ˣ, (s : aux_sym_7932 p) ≠ 1 → ∀ D : ℕ,
      aux_sym_4249.AuxNs4096.aux_sym_7087 ((aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up (C⁻¹ • y) N.aux_sym_9054)).aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
        (auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D)) :
    aux_sym_2804 (aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up (C⁻¹ • y) N.aux_sym_9054)) = aux_sym_2804 (C⁻¹ • y) ∧
      aux_sym_6129 (AuxNs4528.aux_sym_2745 _ N.up) (aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up (C⁻¹ • y) N.aux_sym_9054)) = aux_sym_6129 N.up (C⁻¹ • y) ∧
      aux_sym_6129 (AuxNs4528.aux_sym_2745 _ N.aux_sym_9054) (aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up (C⁻¹ • y) N.aux_sym_9054)) = aux_sym_6129 N.aux_sym_9054 (C⁻¹ • y) := by
  classical
  set w : M.F := C⁻¹ • y with hw
  set h := aux_sym_48 p (aux_sym_4249.AuxNs4096.auxDef_8627 p) (aux_sym_4249.AuxNs4096.aux_sym_8347 N.up w N.aux_sym_9054) with hh
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_step_5827 : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by linarith) D
  obtain ⟨m, -, hdist⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ s : (aux_sym_7932 p)ˣ, (s : aux_sym_7932 p) ≠ 1 → ∀ D : ℕ,
      dist (h.aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) (auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D s))⁻¹ • w)
        ≤ 3 / (p : ℝ) ^ D * m :=
    ⟨_, Real.sqrt_nonneg _, fun s hs D =>
      aux_sym_10207.AuxNs2450.AuxNs3848.dist_le_lem_74 (div_nonneg (by norm_num) (h_step_5827 D).le) (h_step_42453 s hs D)⟩
  have key : ∀ s : (aux_sym_7932 p)ˣ, (s : aux_sym_7932 p) ≠ 1 → ∀ z : M.F, N.AuxNs5301 z →
      aux_sym_6129 z (h.aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) = aux_sym_6129 z w := by
    intro s hs z hz
    refine aux_eq_lem_11361 (p := p) (K := aux_sym_2804 z * 3 * m) fun D => ?_
    have h1 := aux_le_lem_3977 z (h.aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
      (auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D s))⁻¹ • w)
    have h2 : aux_sym_6129 z (auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D s))⁻¹ • w) = aux_sym_6129 z w := by
      have := AuxNs723.aux_sym_3973 (auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D s))⁻¹) z w
      rwa [AuxNs2871.aux_eq_lem_3495 hz] at this
    rw [h2] at h1
    calc |aux_sym_6129 z (h.aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) - aux_sym_6129 z w|
        ≤ aux_sym_2804 z * dist (h.aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
          (auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D s))⁻¹ • w) := h1
      _ ≤ aux_sym_2804 z * (3 / (p : ℝ) ^ D * m) := mul_le_mul_of_nonneg_left (hdist s hs D) (aux_sym_6881 z)
      _ = aux_sym_2804 z * 3 * m / (p : ℝ) ^ D := by ring
  have h_step_14260 : aux_sym_2804 h = aux_sym_2804 w := by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7932 p))
    have aux_sym_6142 : k ≠ 0 := fun e => hk (by simp [e])
    have aux_sym_6640 : k ≠ 1 := fun e => hk (by simp [e])
    have hs : ((Units.mk0 k aux_sym_6142 : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) ≠ 1 := by rw [Units.val_mk0]; exact aux_sym_6640
    refine aux_eq_lem_11361 (p := p) (K := 3 * m) fun D => ?_
    rw [← AuxNs4528.aux_eq_lem_8989 h (((Units.mk0 k aux_sym_6142 : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)),
      ← aux_eq_lem_16156 (auxDef_4375 (N.tor p D (aux_sym_10207.AuxNs2450.auxDef_10369 D (Units.mk0 k aux_sym_6142)))⁻¹) w]
    calc _ ≤ dist _ _ := abs_dist_sub_le _ _ 0
      _ ≤ 3 / (p : ℝ) ^ D * m := hdist _ hs D
      _ = 3 * m / (p : ℝ) ^ D := by ring
  haveI : Infinite (OnePoint (aux_sym_7932 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hip : ∀ z : M.F, N.AuxNs5301 z → aux_sym_6129 (AuxNs4528.aux_sym_2745 _ z) h = aux_sym_6129 z w := by
    intro z hz
    have hfin : ({OnePoint.infty, ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))} :
        Set (OnePoint (aux_sym_7932 p))).Finite := Set.toFinite _
    have hT := AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 _ z) h
    refine (tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_))
    · filter_upwards [hfin.compl_mem_cofinite] with s hs
      induction s using OnePoint.rec with
      | infty => simp at hs
      | coe k =>
        have aux_sym_6142 : k ≠ 0 := by rintro rfl; simp at hs
        have aux_sym_6640 : k ≠ 1 := by rintro rfl; simp at hs
        have hs1 : ((Units.mk0 k aux_sym_6142 : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) ≠ 1 := by rw [Units.val_mk0]; exact aux_sym_6640
        have := key (Units.mk0 k aux_sym_6142) hs1 z hz
        rw [Units.val_mk0] at this
        rw [AuxNs4528.aux_eq_lem_12057]
        exact this.symm
  exact ⟨h_step_14260, hip N.up (aux_sym_6440.aux_sym_9799.aux_sym_5519 N.aux_sym_2786), hip N.aux_sym_9054 (aux_sym_6440.aux_sym_9799.aux_lem_6816 N.aux_sym_2786)⟩

end aux_sym_10207.AuxNs829.AuxNs5758.AuxNs5848
