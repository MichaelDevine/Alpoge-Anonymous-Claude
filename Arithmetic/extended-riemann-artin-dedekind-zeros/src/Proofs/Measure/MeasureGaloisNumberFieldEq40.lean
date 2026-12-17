module

public import Proofs.Measure.MeasureGaloisNumberField210
public import Proofs.Measure.MeasureGaloisNumberFieldLe169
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
namespace aux_sym_10207.AuxNs3964.AuxNs4305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_3133 (E : AuxNs3964 L) (F : E.AuxNs1635) (o : aux_sym_1797) :
    E.w.algHomDef_175 1 (F.X.X 0) o = 1 * E.w.algHomDef_175 1 F.X.aux_sym_1535 o + (F.S.Ω : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (F.X.V o) := by
  have aux_sym_1515 : ∀ c, (((F.X.X 0 o c).val : ℕ) : ℤ) =
      (F.S.Ω : ℤ) * ((F.X.V o c).val : ℤ) + ((F.X.aux_sym_1535 o c).val : ℤ) := by
    intro c
    have h_step_51372 : (F.X.aux_sym_1535 o c).val < F.S.Ω := ZMod.val_lt _
    have hV : (F.X.V o c).val < F.S.aux_sym_2654 := ZMod.val_lt _
    have hlt : F.S.Ω * (F.X.V o c).val + (F.X.aux_sym_1535 o c).val < F.S.N 0 := by
      rw [aux_sym_141.AuxNs5544.AuxNs6424.aux_sym_4848]
      nlinarith
    have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.aux_sym_1535 o c).val : ℕ) : ZMod (F.S.N 0)) := by
      simp [aux_sym_141.AuxNs5544.AuxNs4832.X, aux_sym_141.AuxNs5544.AuxNs4832.aux_sym_7132, aux_sym_141.AuxNs5544.AuxNs4832.T,
        aux_sym_141.AuxNs5544.aux_sym_6061]
    rw [hX, ZMod.val_natCast_of_lt hlt]
    push_cast
    ring
  show (∑ c, (((F.X.X 0 o c).val : ℕ) : ℤ) • E.w.aux_decl_33 1 c) =
    1 * (∑ c, (((F.X.aux_sym_1535 o c).val : ℕ) : ℤ) • E.w.aux_decl_33 1 c) +
      (F.S.Ω : 𝓞 L) * ∑ c, (((F.X.V o c).val : ℕ) : ℤ) • E.w.aux_decl_33 1 c
  rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [aux_sym_1515 c]
  simp only [add_smul, mul_smul, zsmul_eq_mul, Int.cast_natCast]
  ring

theorem aux_le_lem_1964 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b (F.B ⊞₂ aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_344 F.auxDef_5833) ≤
        E.S.b (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_344 F.auxDef_5833) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, k + 5, fun E hE F _ => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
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
  have h_step_29937 := F.aux_sym_10919.2.2.2.2
  have h_step_48349 := F.fld_2063.2.2.2.2
  have h_step_33351 : (Fintype.card E.w.D : ℝ) * Real.log F.S.aux_sym_2654 ≤ E.sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h_step_29937.2
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
    rw [aux_sym_141.AuxNs5544.AuxNs6424.aux_sym_4848]
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have aux_sym_8532 : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    nlinarith
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hcR
  have h_step_32598 : aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.aux_sym_10919.1, F.aux_sym_10919.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.aux_sym_10919.2.2.2.1⟩
  have hpr : aux_sym_297 (fun o => E.w.algHomDef_175 1 (F.X.X 0) o ≠
      1 * E.w.algHomDef_175 1 F.X.aux_sym_1535 o + (F.S.Ω : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (F.X.V o)) ≤ E.sc.τ / 8 := by
    have h0 : (fun o => E.w.algHomDef_175 1 (F.X.X 0) o ≠
        1 * E.w.algHomDef_175 1 F.X.aux_sym_1535 o + (F.S.Ω : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (F.X.V o)) = fun _ => False :=
      funext fun o => by rw [aux_eq_lem_3133 E F o]; simp
    rw [h0]
    have hp0 : aux_sym_297 (fun _ : aux_sym_1797 => False) = 0 := by simp [aux_sym_297]
    rw [hp0]
    exact div_nonneg E.sc.aux_sym_3445.le (by norm_num)
  have hd : dist (F.B ⊞₂ aux_sym_9505 E.w.W F.X.V) (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V) ≤ E.sc.e * E.sc.T ^ 2 :=
    aux_sym_10207.AuxNs205.dist_le_lem_210 E.ℛ hc1 h_step_32598 h_step_48349 h_step_29937 h_step_1304 h_step_54353 aux_sym_8532 1 (Or.inl rfl)
      (fun v => (F.S.Ω : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) v) hpr
  have hvol : E.S.aux_sym_195.aux_sym_10069 (E.S.aux_sym_195.aux_sym_344 F.auxDef_5833) = 0 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem F.auxDef_5833 F.auxDef_5833).2.1
  have hlip := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem (F.B ⊞₂ aux_sym_9505 E.w.W F.X.V) (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V)).2.2.2.2
    (E.S.aux_sym_195.aux_sym_344 F.auxDef_5833) AuxNs423.o hvol E.S.aux_sym_195.aux_eq_zero_lem_1065
  rw [E.S.aux_sym_195.aux_eq_zero_lem_492, E.S.aux_sym_195.aux_eq_zero_lem_492, sub_self, sub_zero] at hlip
  have hno : dist (E.S.aux_sym_195.aux_sym_344 F.auxDef_5833) AuxNs423.o ≤ aux_sym_2804 F.auxDef_5833 := by
    have h1 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem F.auxDef_5833 0).1
    rw [E.S.aux_sym_195.aux_lem_1131] at h1
    exact h1.trans (aux_sym_6440.dist_le_lem_184 E.S.aux_sym_195.aux_sym_1852 _ _)
  have h_step_46732 := aux_sym_6440.dist_le_lem_184 E.S.aux_sym_195.aux_sym_1852 (F.B ⊞₂ aux_sym_9505 E.w.W F.X.V) (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V)
  have key : E.S.aux_sym_195.b (F.B ⊞₂ aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_195.aux_sym_344 F.auxDef_5833) -
      E.S.aux_sym_195.b (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_195.aux_sym_344 F.auxDef_5833) ≤
      dist (F.B ⊞₂ aux_sym_9505 E.w.W F.X.V) (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V) * aux_sym_2804 F.auxDef_5833 :=
    (le_abs_self _).trans (hlip.trans (mul_le_mul h_step_46732 hno dist_nonneg (dist_nonneg.trans h_step_46732)))
  have h_step_41279 : 0 ≤ F.σ 0 := by
    have h := F.fld_670 (Nat.zero_le F.r)
    rw [F.fld_2615 F.r le_rfl] at h
    exact h
  have h_step_39879 : ∀ j, aux_sym_2804 (aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) F.X.aux_sym_1535)) ≤ √E.sc.T := fun j =>
    aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs73.aux_le_lem_6676 E.w h_step_51372
      (fun x => zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ (j + 1)) (aux_sym_1850 (E.w.aux_decl_33 1) x)) h_step_48349.2
  have hPi : aux_sym_2804 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535) ≤ F.σ 0 * √E.sc.T := by
    unfold AuxNs3964.finsetDef_11
    refine (aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs216.sum_le_lem_402 _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.fld_2615 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, aux_sym_2804 ((F.σ j - F.σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) F.X.aux_sym_1535))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * √E.sc.T := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.fld_670 (Nat.le_succ j))
          rw [aux_sym_10020.aux_eq_lem_14871, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (h_step_39879 j) hdj
      _ = F.σ 0 * √E.sc.T := by rw [← Finset.sum_mul, hsum]
  have hsq : √E.sc.T ≤ E.sc.T := by
    calc √E.sc.T ≤ √(E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq aux_sym_4786.le
  have h_step_32943 : aux_sym_2804 F.auxDef_5833 ≤ 2 * (E.g.β * E.Z) * E.sc.T := by
    have hVn : aux_sym_2804 (aux_sym_9505 E.w.W F.X.V) ≤ √E.sc.T := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs73.aux_le_lem_6676 E.w hV id h_step_33351
    have h1 : aux_sym_2804 F.auxDef_5833 ≤ aux_sym_2804 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535) + aux_sym_2804 ((F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.V) :=
      aux_sym_4249.aux_sym_1256.AuxNs4126.aux_le_lem_3726 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535) ((F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.V)
    rw [aux_sym_10020.aux_eq_lem_14871, Real.coe_toNNReal _ h_step_41279] at h1
    have h_step_17872 := F.fld_1136 0
    have h_step_53037 := Real.sqrt_nonneg E.sc.T
    nlinarith [mul_le_mul_of_nonneg_left hVn h_step_41279, mul_le_mul_of_nonneg_right h_step_17872 h_step_53037,
      mul_le_mul_of_nonneg_left hsq (mul_nonneg h_step_45916.le h_step_1054.le)]
  have he : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
    le_trans E.aux_sym_7415.1.1.1 (inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 hcR))
  have h_step_14050 : E.sc.e * E.sc.T ^ (k + 5) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_nonneg aux_sym_4786.le (k + 5))
    rwa [inv_mul_cancel₀ (pow_pos aux_sym_4786 _).ne'] at h
  have he0 : 0 ≤ E.sc.e := E.sc.aux_sym_1729.le
  have h_step_20411 : 0 < E.Z ^ k := pow_pos h_step_1054 k
  have h_step_41176 : E.Z ^ k * E.Z ≤ E.sc.T := by
    calc E.Z ^ k * E.Z = E.Z ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ E.Z ^ (k + 5) := pow_le_pow_right₀ aux_sym_1266 (by omega)
      _ ≤ E.sc.T := hZT
  have aux_sym_8951 : 2 * E.sc.T ^ 4 ≤ E.sc.T ^ (k + 5) := by
    calc 2 * E.sc.T ^ 4 ≤ E.sc.T * E.sc.T ^ 4 := by nlinarith [pow_pos aux_sym_4786 4, E.sc.aux_sym_5686]
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ (k + 5) := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have aux_sym_8200 : dist (F.B ⊞₂ aux_sym_9505 E.w.W F.X.V) (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V) * aux_sym_2804 F.auxDef_5833 ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    have h1 : dist (F.B ⊞₂ aux_sym_9505 E.w.W F.X.V) (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V) * aux_sym_2804 F.auxDef_5833 ≤
        (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) :=
      mul_le_mul hd h_step_32943 (aux_sym_6881 _) (mul_nonneg he0 (sq_nonneg _))
    have h3 : 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 1 := by
      calc 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 2 * E.sc.T ^ 3 * E.sc.e * E.sc.T :=
            mul_le_mul_of_nonneg_left h_step_41176 (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg aux_sym_4786.le 3)) he0)
        _ = E.sc.e * (2 * E.sc.T ^ 4) := by ring
        _ ≤ E.sc.e * E.sc.T ^ (k + 5) := mul_le_mul_of_nonneg_left aux_sym_8951 he0
        _ ≤ 1 := h_step_14050
    have h2 : (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k ≤ E.g.β := by
      calc (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k
          = E.g.β * (2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z)) := by ring
        _ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left h3 h_step_45916.le
        _ = E.g.β := mul_one _
    rw [← div_eq_mul_inv, le_div_iff₀ h_step_20411]
    exact (mul_le_mul_of_nonneg_right h1 h_step_20411.le).trans h2
  show E.S.aux_sym_195.b (F.B ⊞₂ aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_195.aux_sym_344 F.auxDef_5833) ≤
    E.S.aux_sym_195.b (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_195.aux_sym_344 F.auxDef_5833) + E.g.β * (E.Z ^ k)⁻¹
  linarith [key, aux_sym_8200]

end aux_sym_10207.AuxNs3964.AuxNs4305

end
