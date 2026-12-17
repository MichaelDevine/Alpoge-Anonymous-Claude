module
public import Proofs.Measure.MeasureGaloisNumberField23
public import Proofs.General.CardEq
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460.AuxNs6324
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs5515

theorem aux_le_lem_5302 {a s x ε : ℝ} (ha0 : 0 ≤ a) (aux_sym_10975 : a ≤ s) (hx : -ε ≤ x) (hε : 0 ≤ ε) :
    -(s * ε) ≤ a * x := by
  nlinarith [mul_le_mul_of_nonneg_left hx ha0, mul_le_mul_of_nonneg_right aux_sym_10975 hε]

theorem aux_le_lem_339 (S : aux_sym_141.AuxNs5544.AuxNs6424) (j : ℕ) : S.N j ≤ S.N 0 := by
  unfold aux_sym_141.AuxNs5544.AuxNs6424.N
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne S.P))
  have := Nat.mul_le_mul_right (S.υ + 1) (Nat.sub_le S.r j)
  simp only [Nat.sub_zero]
  omega

theorem log_card_le_lem_120 (E : AuxNs3964 L) {q : ℕ} (aux_sym_2439 : 0 < q) (hq : q ≤ E.top) :
    (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 6 := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.aux_sym_10850
  have h_step_42762 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_step_55398 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_step_1054
  have h_step_34532 : 0 ≤ Real.log E.Z := Real.log_nonneg aux_sym_1266
  have h_step_20504 : (0 : ℝ) < q := by exact_mod_cast aux_sym_2439
  have hqt : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hq
  have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
    rw [AuxNs3964.top, Nat.cast_pow, Real.log_pow]
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl : Real.log q ≤ Real.log (E.top : ℝ) := Real.log_le_log h_step_20504 hqt
  have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_step_26212 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z := mul_le_mul hceil h_step_42762 (mul_nonneg hD0 h_step_26212) (by positivity)
    _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_step_55398 (by positivity)
    _ ≤ E.Z ^ 6 := by
        have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ aux_sym_1266 (by norm_num)
        have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
        rw [e]; linarith

theorem aux_sym_3816 {r β Z T e : ℝ} (k : ℕ) (hβ : 0 < β) (aux_sym_5944 : 1 ≤ Z) (hr : r ≤ Z) (hT : 100 ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ (k + 8) ≤ 1) (hZT : Z ^ (k + 8) ≤ T) :
    (r + 1) * (β * Z * (e * T ^ 2)) ≤ β * (Z ^ k)⁻¹ := by
  have h_step_1054 : 0 < Z := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_45489 : 0 < Z ^ k := pow_pos h_step_1054 k
  have hZ2 : Z ^ (k + 2) ≤ T := le_trans (pow_le_pow_right₀ aux_sym_5944 (by omega)) hZT
  have h_step_11900 : e * T ^ 3 * 100 ≤ 1 := by
    have h1 : T ^ 3 * 100 ≤ T ^ (k + 8) := by
      calc T ^ 3 * 100 ≤ T ^ 3 * T := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = T ^ 4 := by ring
        _ ≤ T ^ (k + 8) := pow_le_pow_right₀ (by linarith) (by omega)
    calc e * T ^ 3 * 100 = e * (T ^ 3 * 100) := by ring
      _ ≤ e * T ^ (k + 8) := mul_le_mul_of_nonneg_left h1 he0
      _ ≤ 1 := he
  have h_step_7688 : (r + 1) * (Z * (e * T ^ 2)) * Z ^ k ≤ 1 := by
    have hr1 : r + 1 ≤ 2 * Z := by linarith
    have hA : 0 ≤ Z * (e * T ^ 2) * Z ^ k := by positivity
    calc (r + 1) * (Z * (e * T ^ 2)) * Z ^ k = (r + 1) * (Z * (e * T ^ 2) * Z ^ k) := by ring
      _ ≤ 2 * Z * (Z * (e * T ^ 2) * Z ^ k) := mul_le_mul_of_nonneg_right hr1 hA
      _ = 2 * Z ^ (k + 2) * (e * T ^ 2) := by ring
      _ ≤ 2 * T * (e * T ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = 2 * (e * T ^ 3) := by ring
      _ ≤ 1 := by linarith
  have e1 : (r + 1) * (β * Z * (e * T ^ 2)) = β * ((r + 1) * (Z * (e * T ^ 2))) := by ring
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  have e2 : (r + 1) * (Z * (e * T ^ 2)) = (r + 1) * (Z * (e * T ^ 2)) * Z ^ k * (Z ^ k)⁻¹ := by
    rw [mul_assoc _ (Z ^ k), mul_inv_cancel₀ h_step_45489.ne', mul_one]
  rw [e2]
  exact mul_le_of_le_one_left (inv_nonneg.2 h_step_45489.le) h_step_7688

end AuxNs5515

theorem aux_le_lem_10376 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      ∀ {m : ℕ} (C : aux_sym_1797 → Fin m), AuxNs2909 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      auxDef_10189 C (fun ω => (F.X.V ω, F.X.A ω)) →
      auxDef_10189 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ aux_sym_6129 F.B (finsetDef_405 F C) := by
  intro k
  refine ⟨0, k + 8, ?_⟩
  intro E hE F _ m C hU hC _
  have aux_sym_5944 := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have hcR : k + 8 ≤ E.aux_sym_2847 := hE.1
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have h_step_49552 : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ E.sc.e := E.sc.aux_sym_1729.le
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have h_step_14050 : E.sc.e * E.sc.T ^ (k + 8) ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
      E.aux_sym_7415.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hcR))
    calc E.sc.e * E.sc.T ^ (k + 8) ≤ (E.sc.T ^ (k + 8))⁻¹ * E.sc.T ^ (k + 8) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_step_5835 : E.Z ^ 4 ≤ E.sc.T := le_trans (pow_le_pow_right₀ aux_sym_1266 (by omega)) hZT
  have h_step_33594 : E.Z ^ 8 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 8 = (E.Z ^ 4) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) h_step_5835 2
  have h_step_27783 : E.Z ^ 6 ≤ E.Z ^ 8 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
  have h_step_25315 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.fld_2145
  have h_step_473 : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_47282 : F.S.N 0 ≤ E.top :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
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
  obtain ⟨h_step_49496, h_step_44638, -⟩ := aux_sym_3104.mp hU
  have h_step_38515 : ∀ j : Fin F.S.r, AuxNs2909 (F.X.H j) := fun j => (aux_iff_lem_1763.mp h_step_49496).1 j
  have h_step_31946 : ∀ j : Fin F.S.r, H (F.X.H j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(h_step_38515 j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h_step_3066 : F.S.aux_sym_11007 j ≤ E.top := by
      have h1 : F.S.aux_sym_11007 j ≤ F.S.N j := by
        rw [aux_sym_141.AuxNs5544.AuxNs6424.aux_eq_lem_5057]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans ((AuxNs5515.aux_le_lem_339 F.S j).trans h_step_47282)
    have := AuxNs5515.log_card_le_lem_120 E (Nat.pos_of_ne_zero (NeZero.ne _)) h_step_3066
    linarith
  have h_step_17920 : AuxNs2909 (fun ω => (F.X.V ω, F.X.A ω)) := by
    let f : aux_sym_8728 E.w.D F.S.Ω × aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) →+ aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1))) :=
      ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)).comp (AddMonoidHom.snd _ _)
    have hf : Function.Surjective f := by
      rintro ⟨v, a⟩
      exact ⟨(0, v, a, 0), rfl⟩
    exact AuxNs2909.comp F.X.aux_sym_4795 (aux_lem_30302 f hf)
  have h_step_40539 : H (fun ω => (F.X.V ω, F.X.A ω)) ≤ E.sc.T ^ 2 := by
    have h_step_44478 : F.S.aux_sym_2654 ≤ E.top := by
      have h1 : F.S.aux_sym_2654 ≤ F.S.N 0 := by
        rw [aux_sym_141.AuxNs5544.AuxNs6424.aux_sym_4848]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans h_step_47282
    have hcard : Fintype.card (aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1)))) ≤
        E.top ^ Fintype.card E.w.D * (E.top ^ Fintype.card E.w.D) ^ F.S.r := by
      simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left h_step_44478 _) ((Finset.prod_le_prod' fun j _ =>
        Nat.pow_le_pow_left ((AuxNs5515.aux_le_lem_339 F.S _).trans h_step_47282) _).trans (le_of_eq ?_))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h_step_17920.H]
    have hpos : (0 : ℝ) < Fintype.card (aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1)))) := by
      exact_mod_cast Fintype.card_pos
    have aux_sym_3877 := AuxNs5515.log_card_le_lem_120 E h_step_473 le_rfl
    have h_step_19147 : (1 : ℝ) ≤ E.top := by exact_mod_cast h_step_473
    have hlt : 0 ≤ Real.log (E.top : ℝ) := Real.log_nonneg h_step_19147
    refine (Real.log_le_log hpos (Nat.cast_le.mpr hcard)).trans ?_
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have h1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ)) ≤ E.Z * E.Z ^ 6 :=
      mul_le_mul h_step_25315 aux_sym_3877 (mul_nonneg (Nat.cast_nonneg _) hlt) (by linarith)
    have h7 : E.Z ^ 7 * 2 ≤ E.Z ^ 8 := by
      have aux_sym_8291 : E.Z ^ 8 = E.Z ^ 7 * E.Z := by ring
      rw [aux_sym_8291]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_step_40069 : E.Z ^ 6 ≤ E.Z ^ 7 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    have h_step_33036 : E.Z * E.Z ^ 6 = E.Z ^ 7 := by ring
    nlinarith [aux_sym_3877, h1, h7, h_step_40069, h_step_33594]
  have h_step_52281 : H C ≤ E.sc.T ^ 2 := (aux_le_lem_9674 h_step_17920.1 hC).trans h_step_40539
  have hc1 : 1 ≤ E.aux_sym_2847 := by omega
  have h_step_32598 : aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.aux_sym_10919.1, F.aux_sym_10919.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.aux_sym_10919.2.2.2.1⟩
  have h_step_14186 : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 F.B (aux_sym_9505 E.w.W (F.X.H j)) := fun j =>
    aux_sym_10207.AuxNs205.aux_le_lem_8864 E.ℛ hc1 h_step_32598 F.aux_sym_10919.2.2.2.2 h_step_54353 (h_step_38515 j).1 (h_step_31946 j)
  have h_step_18375 : -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 F.B (aux_sym_9505 E.w.W C) :=
    aux_sym_10207.AuxNs205.aux_le_lem_8864 E.ℛ hc1 h_step_32598 F.aux_sym_10919.2.2.2.2 h_step_54353 h_step_44638.1 h_step_52281
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have h_step_52280 : F.σ F.r = 0 := F.fld_2615 F.r le_rfl
  have h_step_41279 : 0 ≤ F.σ 0 := h_step_52280 ▸ F.fld_670 (Nat.zero_le F.r)
  have h_step_17872 : F.σ 0 ≤ E.g.β * E.Z := F.fld_1136 0
  have h_step_12338 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤
      aux_sym_6129 F.B ((F.σ 0 - F.σ j).toNNReal • aux_sym_9505 E.w.W (F.X.H j)) := by
    intro j
    have hj : (j : ℕ) ≤ F.r := by have := j.2; have h2 := F.r_eq; omega
    have h_step_6372 : 0 ≤ F.σ j := h_step_52280 ▸ F.fld_670 hj
    rw [aux_sym_4249.aux_sym_10020.eq_of_nnreal_lem_359, Real.coe_toNNReal _ (sub_nonneg.mpr (F.fld_670 (Nat.zero_le _)))]
    exact AuxNs5515.aux_le_lem_5302 (sub_nonneg.mpr (F.fld_670 (Nat.zero_le _))) (by linarith) (h_step_14186 j) hε0
  have h_step_24294 : -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ aux_sym_6129 F.B ((F.σ 0).toNNReal • aux_sym_9505 E.w.W C) := by
    rw [aux_sym_4249.aux_sym_10020.eq_of_nnreal_lem_359, Real.coe_toNNReal _ h_step_41279]
    exact AuxNs5515.aux_le_lem_5302 h_step_41279 h_step_17872 h_step_18375 hε0
  have hsum : -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤
      aux_sym_6129 F.B (aux_sym_4518 Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • aux_sym_9505 E.w.W (F.X.H j)) := by
    refine le_trans ?_ (aux_sym_4249.aux_sym_1256.sum_lem_175 F.B Finset.univ _)
    calc -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)))
        = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => h_step_12338 j
  have aux_sym_903 := aux_sym_4249.aux_sym_10020.aux_lem_27896 F.B
    (aux_sym_4518 Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • aux_sym_9505 E.w.W (F.X.H j))
    ((F.σ 0).toNNReal • aux_sym_9505 E.w.W C)
  have h_step_27145 := AuxNs5515.aux_sym_3816 k h_step_45916 aux_sym_1266 h_step_25315 h_step_49552 he0 h_step_14050 hZT
  have aux_sym_1264 : -(((F.S.r : ℝ) + 1) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤ aux_sym_6129 F.B (finsetDef_405 F C) :=
    le_trans (by linarith) aux_sym_903
  linarith

end aux_sym_10207.AuxNs3964.AuxNs6460.AuxNs6324

end
