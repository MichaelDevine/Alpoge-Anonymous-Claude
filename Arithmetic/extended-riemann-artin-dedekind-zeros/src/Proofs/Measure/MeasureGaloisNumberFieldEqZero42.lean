module

public import Proofs.Measure.MeasureGaloisNumberField210
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Galois.GaloisNumberFieldAlgHomLe19
public import Proofs.Measure.MeasureGaloisNumberFieldLe190
public import Proofs.Measure.MeasureFilterDistLe23
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4305.AuxNs6825
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_eq_zero_lem_8 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    F.B.aux_sym_181 = 0 ∧ aux_sym_2804 F.B ≤ E.Z ∧ (aux_sym_9505 E.w.W F.X.V).aux_sym_181 = 0 ∧ aux_sym_2804 (aux_sym_9505 E.w.W F.X.V) ≤ E.Z ^ 3 ∧
      dist (E.S.aux_sym_344 F.auxDef_5833) AuxNs423.o ≤ E.g.β * E.Z ^ 6 ∧ -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 F.B (aux_sym_9505 E.w.W F.X.V) := by
  obtain ⟨c₀, hc₀⟩ := aux_le_lem_8427 (L := L)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_step_35869 : E.AuxNs149 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.aux_sym_2847 := (le_max_right _ _).trans hE.1
  have aux_sym_5944 := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) aux_sym_5944
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ aux_sym_1266 (le_max_right c₀ 3)).trans hE.2.1
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_step_54948 : ∀ n : ℕ, √(E.Z ^ (2 * n)) = E.Z ^ n := fun n => by
    rw [pow_mul', Real.sqrt_sq (pow_nonneg h_step_1054.le n)]
  have h_step_1304 : AuxNs2909 (aux_sym_352 F.X.aux_sym_1535 F.X.V) := by
    let f : aux_sym_8728 E.w.D F.S.Ω × aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) →+ aux_sym_8728 E.w.D F.S.Ω × aux_sym_8728 E.w.D F.S.aux_sym_2654 :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact AuxNs2909.comp F.X.aux_sym_4795 (aux_lem_30302 f hf)
  have h_step_51372 : AuxNs2909 F.X.aux_sym_1535 := (aux_sym_3104.mp h_step_1304).1
  have hV : AuxNs2909 F.X.V := (aux_sym_3104.mp h_step_1304).2.1
  have h_step_54353 : AuxNs2909 (F.X.X 0) := by
    have h := F.X.aux_lem_18355 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → aux_sym_8728 E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) →+
        aux_sym_8728 E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact AuxNs2909.comp h (aux_lem_30302 g hg)
  have hmem : (F.B, F.B) ∈ auxDef_2511 E.ℛ E.g :=
    ⟨F.m, F.S.N 0, inferInstance, _, _, F.X.X 0, F.aux_sym_10919.1, F.aux_sym_10919.2.1, F.aux_sym_10919.2.2.2.1,
      F.aux_sym_10919.2.2.2.1, F.aux_sym_10919.2.2.2.2, h_step_54353, rfl⟩
  have aux_sym_6184 : F.B.aux_sym_181 = 0 := (E.indep.size _ _ hmem).1.1
  have h_step_6099 : aux_sym_2804 F.B ≤ E.Z :=
    sq_le (aux_sym_6881 _) h_step_1054.le (hc₀ E h_step_35869 F.m (F.S.N 0) (E.aux_sym_8338 F.v) (F.X.X 0) F.aux_sym_10919 h_step_54353)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.aux_sym_10850
  have h_step_42762 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_step_55398 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_step_1054
  have h_step_34532 : 0 ≤ Real.log E.Z := Real.log_nonneg aux_sym_1266
  have h_step_44478 : (F.S.aux_sym_2654 : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.aux_sym_2654 ≤ F.S.N 0 := by
      rw [aux_sym_141.AuxNs5544.AuxNs6424.aux_sym_4848]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
    have h2 : F.S.N 0 ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
    exact_mod_cast h1.trans h2
  have h_step_33351 : (Fintype.card E.w.D : ℝ) * Real.log F.S.aux_sym_2654 ≤ E.Z ^ 6 := by
    have h_step_8945 : (0 : ℝ) < F.S.aux_sym_2654 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [AuxNs3964.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.aux_sym_2654 ≤ Real.log (E.top : ℝ) := Real.log_le_log h_step_8945 h_step_44478
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_step_26212 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.aux_sym_2654
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil h_step_42762 (mul_nonneg hD0 h_step_26212) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_step_55398 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ aux_sym_1266 (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have h_step_6005 : (aux_sym_9505 E.w.W F.X.V).aux_sym_181 = 0 := (E.w.W.aux_eq_zero_lem_665 (aux_lem_15041 hV.1)).1
  have hVn : aux_sym_2804 (aux_sym_9505 E.w.W F.X.V) ≤ E.Z ^ 3 := by
    have h : aux_sym_2804 (aux_sym_9505 E.w.W F.X.V) ≤ √(E.Z ^ (2 * 3)) := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs73.aux_le_lem_6676 E.w hV id h_step_33351
    rwa [h_step_54948] at h
  have aux_sym_8274 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 2 ^ Fintype.card E.w.D := Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast le_trans (by norm_num) E.aux_sym_10850) _
    have h3 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h3.trans (h2.trans E.pow_le)
  have h_step_54890 : (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z ^ (2 * 2) := by
    have h_step_12600 : (1 : ℝ) ≤ F.S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have h_step_42166 : (1 : ℝ) ≤ (E.Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have h_step_32547 : (F.S.Ω : ℝ) ≤ 2 * Real.exp (E.Z ^ 2) := le_trans (le_mul_of_one_le_right (by linarith) h_step_42166) F.fld_1643
    have aux_sym_5417 : Real.log F.S.Ω ≤ E.Z ^ 2 + 1 := by
      have h := Real.log_le_log (by linarith) h_step_32547
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have h_step_17229 : 0 ≤ Real.log F.S.Ω := Real.log_nonneg h_step_12600
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z * (E.Z ^ 2 + 1) :=
          mul_le_mul aux_sym_8274 aux_sym_5417 h_step_17229 h_step_1054.le
      _ ≤ E.Z ^ (2 * 2) := by
          have h3 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ aux_sym_1266 (by norm_num)
          have e : E.Z ^ (2 * 2) = E.Z * E.Z ^ 3 := by ring
          have e2 : E.Z * (E.Z ^ 2 + 1) = E.Z ^ 3 + E.Z := by ring
          rw [e, e2]
          nlinarith [mul_le_mul_of_nonneg_right aux_sym_5944 (pow_nonneg h_step_1054.le 3)]
  have h_step_39879 : ∀ j, aux_sym_2804 (aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) F.X.aux_sym_1535)) ≤ E.Z ^ 2 := fun j => by
    have h : aux_sym_2804 (aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) F.X.aux_sym_1535)) ≤ √(E.Z ^ (2 * 2)) :=
      aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs73.aux_le_lem_6676 E.w h_step_51372
        (fun x => zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ (j + 1)) (aux_sym_1850 (E.w.aux_decl_33 1) x)) h_step_54890
    rwa [h_step_54948] at h
  have h_step_41279 : 0 ≤ F.σ 0 := by
    have h := F.fld_670 (Nat.zero_le F.r)
    rw [F.fld_2615 F.r le_rfl] at h
    exact h
  have hPi : aux_sym_2804 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535) ≤ F.σ 0 * E.Z ^ 2 := by
    unfold AuxNs3964.finsetDef_11
    refine (aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs216.sum_le_lem_402 _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.fld_2615 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, aux_sym_2804 ((F.σ j - F.σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) F.X.aux_sym_1535))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * E.Z ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.fld_670 (Nat.le_succ j))
          rw [aux_sym_10020.aux_eq_lem_14871, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (h_step_39879 j) hdj
      _ = F.σ 0 * E.Z ^ 2 := by rw [← Finset.sum_mul, hsum]
  have h_step_32943 : aux_sym_2804 F.auxDef_5833 ≤ E.g.β * E.Z ^ 6 := by
    have h1 : aux_sym_2804 F.auxDef_5833 ≤ aux_sym_2804 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535) + aux_sym_2804 ((F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.V) :=
      aux_sym_4249.aux_sym_1256.AuxNs4126.aux_le_lem_3726 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535) ((F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.V)
    rw [aux_sym_10020.aux_eq_lem_14871, Real.coe_toNNReal _ h_step_41279] at h1
    have h_step_17872 := F.fld_1136 0
    have h_step_19331 : E.Z ^ 2 ≤ E.Z ^ 3 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    have h2 : F.σ 0 * E.Z ^ 2 + F.σ 0 * E.Z ^ 3 ≤ 2 * (E.g.β * E.Z) * E.Z ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left h_step_19331 h_step_41279, mul_le_mul_of_nonneg_right h_step_17872 (pow_nonneg h_step_1054.le 3)]
    have h3 : 2 * (E.g.β * E.Z) * E.Z ^ 3 ≤ E.g.β * E.Z ^ 6 := by
      have e : 2 * (E.g.β * E.Z) * E.Z ^ 3 = E.g.β * (2 * E.Z ^ 4) := by ring
      have aux_sym_8197 : E.Z ^ 6 = E.Z ^ 4 * E.Z ^ 2 := by ring
      rw [e, aux_sym_8197]
      apply mul_le_mul_of_nonneg_left _ h_step_45916.le
      nlinarith [pow_pos h_step_1054 4]
    linarith [mul_le_mul_of_nonneg_left hVn h_step_41279]
  have hno : dist (E.S.aux_sym_195.aux_sym_344 F.auxDef_5833) AuxNs423.o ≤ aux_sym_2804 F.auxDef_5833 := by
    have h1 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem F.auxDef_5833 0).1
    rw [E.S.aux_sym_195.aux_lem_1131] at h1
    exact h1.trans (aux_sym_6440.dist_le_lem_184 E.S.aux_sym_195.aux_sym_1852 _ _)
  have h_step_47160 : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg h_step_1054.le 3) hZT 2
  have aux_sym_8532 : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    linarith
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hcR
  have h_step_32598 : aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.aux_sym_10919.1, F.aux_sym_10919.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.aux_sym_10919.2.2.2.1⟩
  have hip : -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 F.B (aux_sym_9505 E.w.W F.X.V) :=
    aux_sym_10207.AuxNs205.aux_le_lem_8864 E.ℛ hc1 h_step_32598 F.aux_sym_10919.2.2.2.2 h_step_54353 hV.1 aux_sym_8532
  exact ⟨aux_sym_6184, h_step_6099, h_step_6005, hVn, hno.trans h_step_32943, hip⟩

end aux_sym_10207.AuxNs3964.AuxNs4305.AuxNs6825

end
