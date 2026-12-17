module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureExpLog20
public import Proofs.Finset.ExpLogNnrealLe10
public import Proofs.Measure.MeasureNnrealLe2
public import Proofs.Measure.MeasureZmodNnrealLe5
public import Proofs.Measure.MeasureZmodDist6
public import Proofs.Measure.MeasureDistLogEq6
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodExpLe
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Metric.ZmodDistLogEq5
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1923

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

def logSqrtCardDef_6 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q₁' : ℕ} [NeZero q] [NeZero q₁] [NeZero q₁'] {h_step_51540 : Φ × Fin (r + 1) → aux_sym_2427} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e : ℝ} {Θ z h_step_38513 US zc : ℝ},
    aux_sym_25 h η β r k₀ →
    ∀ s : AuxNs259.AuxNs5245 w sc h η β r Φ q q₁ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e,
    AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ →
    Real.log q ≤ z → (q₁' : ℝ) * sc.T ^ c ≤ q₁ → zc ≤ Real.log q₁' →
    Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) ≤ S →
    ∀ h_step_48389 : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc q₁' ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η), (∀ x, aux_sym_7357.ZmodNnrealStruct (h_step_48389 x)) →
      Le zmodDef_292 (aux_decl_291 (β := β) s.y) (AuxStruct302.aux_decl_151 fun x => (h_step_48389 x).toAuxStruct302)
        ((2 * δ₁ + C * aux_sym_7357.aux_decl_302 sc 8 + C * (aux_sym_637 β r + 1) * (e + Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S)) *
          Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))

variable {w : aux_sym_9833.AuxNs1686}

private theorem aux_le_lem_6608 {β : ℝ} {r : ℕ} (l : Fin (aux_sym_637 β r + 1)) : nnrealDef_89 β r l ≤ 1 := by
  unfold nnrealDef_89 aux_sym_3513
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private theorem aux_lem_8460 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q]
    [NeZero q] {ξ : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => Q)}
    {y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)} {δ : ℝ} (hδ : 0 ≤ δ) (h : Le zmodDef_292 ξ y δ) :
    Le zmodDef_292 (aux_decl_291 (β := β) ξ) (aux_decl_291 (β := β) y) (δ * Real.sqrt (aux_sym_637 β r + 1)) := by
  have hl : ∀ l : Fin (aux_sym_637 β r + 1), Le zmodDef_292 (ξ.smul (nnrealDef_89 β r l)) (y.smul (nnrealDef_89 β r l)) δ := by
    intro l
    refine AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_6993 h _) ?_
    have h1 : ((nnrealDef_89 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast aux_le_lem_6608 l
    have h0 : (0 : ℝ) ≤ nnrealDef_89 β r l := (nnrealDef_89 β r l).2
    nlinarith
  have hc := AuxNs207.aux_lem_17874 (AuxNs207.aux_lem_28672 (AuxNs207.sqrt_sum_lem_2 hl)
    (AuxNs207.aux_lem_18682 (auxDef_5671 (Φ := Φ) (β := β) (r := r) q))) (auxDef_5671 (Φ := Φ) (β := β) (r := r) Q)
  refine AuxNs207.aux_lem_29511 hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf

private theorem of_zmod_lem_122 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ} [NeZero Q]
    (F : Φ × Fin (r + 1) → AuxStruct302 w (ZMod Q)) :
    aux_sym_7087 (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 F)) (AuxStruct302.aux_decl_151 fun x : aux_sym_4585 Φ β r => (F x.1).smul (nnrealDef_89 β r x.2)) 0 := by
  classical
  intro X hX
  have h_step_27892 : ∀ x : aux_sym_4585 Φ β r, AuxNs2909 fun o => X o x := fun x =>
    of_zmod_lem_169 (q := fun _ => Q) (X := fun x o => X o x) hX x
  have hind : AuxNs2970 fun (x : aux_sym_4585 Φ β r) (o : aux_sym_1797) => X o x := (aux_iff_lem_1763.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hind
    (x := fun x : aux_sym_4585 Φ β r => nnrealDef_89 β r x.2 • (F x.1).Y fun o => X o x) fun x =>
      ⟨aux_lem_17726 (((F x.1).smul (nnrealDef_89 β r x.2)).mean _ (h_step_27892 x)),
        ((F x.1).smul (nnrealDef_89 β r x.2)).fix _ (h_step_27892 x)⟩
  have heq : (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 F)).Y X =
      (AuxStruct302.aux_decl_151 fun x : aux_sym_4585 Φ β r => (F x.1).smul (nnrealDef_89 β r x.2)).Y X := by
    show aux_sym_4518 Finset.univ (fun l => nnrealDef_89 β r l • aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
      aux_sym_4518 Finset.univ fun x : aux_sym_4585 Φ β r => nnrealDef_89 β r x.2 • (F x.1).Y fun o => X o x
    rw [finset_eq_lem_45 hK _ hmem]
    simp only [eq_of_nnreal_finset_lem_15]
  rw [heq, dist_self]

private theorem aux_lem_20100 {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {e : ℝ} (h : aux_sym_7087 y y' e) :
    aux_sym_7087 y' y e := fun X hX => (dist_comm _ _).trans_le (h X hX)

private theorem eq_of_nnreal_lem_324 (P : aux_sym_2427) (c : ℝ≥0) (h η : ℝ) :
    aux_sym_2427.aux_sym_3831 (fun j k => c * P j k) h η = c • P.aux_sym_3831 h η := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem of_nnreal_lem_168 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) :
    aux_sym_2427.AuxNs149 (fun j k => c * P j k) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (h1 k hab) (by positivity)
  · calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [h3 j k hj]
  · exact h4 j k fun h0 => aux_sym_8036 (by simp [h0])

private theorem of_log_nnreal_lem_18 {c₀ : ℕ}
    (hcc : ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a b : ℕ → ℝ → ℝ≥0},
      (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.AuxNs3805 sc Q a)
      (_J' : w.AuxNs3805 sc Q b) {Q₂ : ℕ} [NeZero Q₂] (h_step_11747 : w.AuxNs3805 sc Q₂ a) {ζ : ZmodDistLogStruct2 w sc q a}
      {ζ' : ZmodDistLogStruct2 w sc q' b}, aux_sym_7357.ZmodNnrealStruct ζ → aux_sym_7357.ZmodNnrealStruct ζ' →
      (q' : ℝ) * sc.T ^ c₀ ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → aux_sym_7357.auxDef_12108 sc →
      Le (aux_sym_7357.zmodDef_178 q q') ζ.toAuxStruct302 ζ'.toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 2))
    {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {h η lo U zc : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    (hS : aux_sym_5838.AuxNs2680 w sc h η m k₀ k₁ lo U zc) {P aux_sym_5800 : aux_sym_2427} (hP : P.AuxNs149 m k₀ k₁) (hPb : aux_sym_5800.AuxNs149 m k₀ k₁)
    {c : ℝ≥0} (hc : c ≤ 1) (hle : ∀ j k, c * P j k ≤ aux_sym_5800 j k)
    {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    (h_step_50983 : zc ≤ Real.log q) (h_step_51167 : Real.log q ≤ U) (hlo : lo ≤ Real.log Q) (h_step_2166 : Q ≤ Q₂)
    (h_step_375 : Real.log Q₂ ≤ U) (hUT : U ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : (q' : ℝ) * sc.T ^ c₀ ≤ q) (h_step_3981 : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (h_step_46274 : ZmodDistLogStruct2 w sc q (P.aux_sym_3831 h η)) (h_step_29215 : aux_sym_7357.ZmodNnrealStruct h_step_46274)
    (h_step_8617 : ZmodDistLogStruct2 w sc q' (aux_sym_5800.aux_sym_3831 h η)) (h_step_30632 : aux_sym_7357.ZmodNnrealStruct h_step_8617) :
    Le (aux_sym_7357.zmodDef_178 q q') (h_step_46274.toAuxStruct302.smul c) h_step_8617.toAuxStruct302 (5 * aux_sym_7357.aux_decl_302 sc 2) := by
  have hPc : aux_sym_2427.AuxNs149 (fun j k => c * P j k) m k₀ k₁ := of_nnreal_lem_168 hP hc
  have h_step_1237 : aux_sym_2427.AuxNs149 (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) m k₀ k₁ := AuxNs3428.nnreal_lem_20 hP hPc
  have aux_sym_9897 : aux_sym_2427.aux_sym_3831 (fun j k => c * P j k) h η = c • P.aux_sym_3831 h η := eq_of_nnreal_lem_324 P c h η
  have aux_sym_4595 : aux_sym_2427.aux_sym_3831 (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) h η =
      (1 / 2 : ℝ≥0) • (P.aux_sym_3831 h η + c • P.aux_sym_3831 h η) := by
    rw [AuxNs3428.nnreal_lem_54 P (fun j k => c * P j k), aux_sym_9897]
  have h_step_18664 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have hQQ' : (Q : ℝ) ≤ Q₂ := by exact_mod_cast h_step_2166
  have h_step_7095 : Real.log Q ≤ U := (Real.log_le_log h_step_18664 hQQ').trans h_step_375
  have h_step_43926 : lo ≤ Real.log Q₂ := hlo.trans (Real.log_le_log h_step_18664 hQQ')
  obtain ⟨aux_sym_2264⟩ := (hS P hP).1 Q hlo h_step_7095
  obtain ⟨aux_sym_10635⟩ := (hS aux_sym_5800 hPb).1 Q hlo h_step_7095
  have h_step_32731 := (hS _ hPc).1 Q hlo h_step_7095
  rw [aux_sym_9897] at h_step_32731
  obtain ⟨h_step_3700⟩ := h_step_32731
  have h_step_18401 := (hS _ hPc).1 Q₂ h_step_43926 h_step_375
  rw [aux_sym_9897] at h_step_18401
  obtain ⟨J₂⟩ := h_step_18401
  have h_step_45809 := (hS _ h_step_1237).1 Q hlo h_step_7095
  rw [aux_sym_4595] at h_step_45809
  obtain ⟨aux_sym_5531⟩ := h_step_45809
  have h_step_24617 := (hS _ hPc).2 q h_step_50983 h_step_51167
  rw [aux_sym_9897] at h_step_24617
  obtain ⟨h_step_25151, hca⟩ := h_step_24617
  have h_step_6966 := (hS _ h_step_1237).2 q h_step_50983 h_step_51167
  rw [aux_sym_4595] at h_step_6966
  obtain ⟨h_step_49150, hm⟩ := h_step_6966
  have h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_7095.trans hUT
  have h_step_24580 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_375.trans hUT
  have hn := aux_sym_7357.of_log_nnreal_lem_8 c h_step_3981 h_step_49029 hT aux_sym_2264 h_step_3700 aux_sym_5531 hm h_step_29215 hca
  have hab : ∀ j μ, (c • P.aux_sym_3831 h η) j μ ≤ aux_sym_5800.aux_sym_3831 h η j μ := by
    intro j μ
    simp only [aux_sym_2427.aux_sym_3831, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact hle _ _
    · simp
  have hl := hcc hab h_step_3700 aux_sym_10635 J₂ hca h_step_30632 hq' h_step_3981 hQ₂ h_step_24580 h_step_49029 hT
  refine AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_9056 hl (aux_lem_20100 hn)) ?_
  have h_step_41466 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have he : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg h_step_41466.le _
  have hc' : ((c : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  nlinarith

private theorem aux_le_lem_1946 {τ τ' S : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (hS : 0 ≤ S) :
    aux_sym_9833.aux_sym_406 τ S ≤ aux_sym_9833.aux_sym_406 τ' S := by
  unfold aux_sym_9833.aux_sym_406
  apply Real.sqrt_le_sqrt
  have h1 := Real.rpow_le_rpow h0 h (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h2 := mul_le_mul_of_nonneg_right h hS
  linarith

private theorem aux_lem_2041 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q] [NeZero q']
    (hE : ¬ Nonempty (aux_sym_4585 Φ β r)) (ξ : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q))
    (y : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q')) {δ : ℝ} (hδ : 0 ≤ δ) : Le zmodDef_292 ξ y δ := by
  have aux_sym_8526 : ∀ (a : aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q) (d : aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q'),
      zmodDef_292 a d = a := fun a d => funext fun x => (hE ⟨x⟩).elim
  refine ⟨fun d => ?_, fun A X _ => ?_⟩
  · have hf : (fun a => zmodDef_292 a d) = id := funext fun a => aux_sym_8526 a d
    rw [hf]; exact Function.bijective_id
  · have hf : (fun o => zmodDef_292 (A o) (X o)) = A := funext fun o => aux_sym_8526 _ _
    rw [hf, dist_self]
    exact hδ

private theorem zmod_bijective_lem_12 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zmodDef_292 a d := by
  have hf : (fun a : (∀ α, ZMod (Q α)) => zmodDef_292 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) :=
    rfl
  rw [hf]; exact (Equiv.addRight _).bijective

private theorem log_le_lem_170 {T lo : ℝ} (hT : 1 ≤ T) (q₁ : ℕ) [NeZero q₁] :
    ∃ Q Q₂ : ℕ, NeZero Q ∧ NeZero Q₂ ∧ Q ≤ Q₂ ∧ (q₁ : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      lo ≤ Real.log Q ∧ Real.log Q₂ ≤ Real.log q₁ + max 0 lo + 20 * Real.log T + 2 := by
  have h_step_41466 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
  have h_step_10141 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hx₁ : 0 ≤ max 0 lo + 10 * Real.log T := add_nonneg (le_max_left _ _) (by positivity)
  obtain ⟨N₁, hN₁, h_step_53033, h_step_55194⟩ := AuxNs3428.exp_log_le_lem_90 hx₁
  obtain ⟨N₂, hN₂, h_step_32896, h_step_36507⟩ := AuxNs3428.exp_log_le_lem_90 (x := 10 * Real.log T) (by positivity)
  have hq₁ : (1 : ℝ) ≤ q₁ := Nat.one_le_cast.2 (NeZero.pos q₁)
  have hN₁' : (1 : ℝ) ≤ N₁ := Nat.one_le_cast.2 hN₁
  have hN₂' : (1 : ℝ) ≤ N₂ := Nat.one_le_cast.2 hN₂
  have h_step_53901 : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have h_step_20940 : T ^ 10 ≤ (N₁ : ℝ) := by
    rw [← h_step_53901]
    exact (Real.exp_le_exp.2 (by linarith [le_max_left 0 lo])).trans h_step_53033
  have h_step_26162 : T ^ 10 ≤ (N₂ : ℝ) := by rw [← h_step_53901]; exact h_step_32896
  have hl₁ : max 0 lo + 10 * Real.log T ≤ Real.log N₁ := by
    rw [← Real.log_exp (max 0 lo + 10 * Real.log T)]
    exact Real.log_le_log (Real.exp_pos _) h_step_53033
  refine ⟨q₁ * N₁, q₁ * N₁ * N₂, ⟨Nat.mul_ne_zero (NeZero.ne q₁) (by omega)⟩,
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q₁) (by omega)) (by omega)⟩,
    Nat.le_mul_of_pos_right _ (by omega), ?_, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left h_step_20940 (by positivity)
  · push_cast
    exact mul_le_mul_of_nonneg_left h_step_26162 (by positivity)
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have := Real.log_nonneg hq₁
    linarith [le_max_right 0 lo]
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith

theorem aux_lem_13622 : logSqrtCardDef_6 := by
  obtain ⟨c₀, hcc⟩ := aux_sym_7357.MeasureZmodNs12.log_nnreal_le_lem_9
  refine ⟨c₀ + 4, 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q₁' _ _ _ h_step_51540 k₀ D R o ν lo U δ δ₁ S Λ e Θ z h_step_38513 US zc hN s hR hqz h_step_24518 aux_sym_1439
    hS h_step_48389 h_step_21185
  have hT := hR.env.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_41466 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_8625 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le h_step_41466]
    have h3 := Real.exp_one_lt_d9
    have h5 : (3 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
    linarith
  have aux_sym_5187 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg h_step_41466.le _
  have h_step_16356 : aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 8 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hS0 : 0 ≤ S := by
    refine le_trans (Real.log_nonneg ?_) hS
    rw [Finset.prod_const]
    exact one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos q))
  have aux_sym_6142 : 0 ≤ aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S := by unfold aux_sym_9833.aux_sym_406; exact Real.sqrt_nonneg _
  have hbase : 0 ≤ 2 * δ₁ + 10 * aux_sym_7357.aux_decl_302 sc 8 +
      10 * (aux_sym_637 β r + 1) * (e + Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S) := by
    have := hR.fld_2953; have := hR.aux_sym_3324; have := hR.fld_2153
    have : 0 ≤ aux_sym_7357.aux_decl_302 sc 8 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg h_step_41466.le _
    positivity
  by_cases hNe : Nonempty (aux_sym_4585 Φ β r)
  swap
  · exact aux_lem_2041 (w := w) (Φ := Φ) (β := β) (r := r) (q := q) (q' := q₁') hNe (aux_decl_291 (β := β) s.y)
      (AuxStruct302.aux_decl_151 fun x => (h_step_48389 x).toAuxStruct302) (mul_nonneg hbase (Real.sqrt_nonneg _))
  have hM1 : (1 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := by exact_mod_cast Fintype.card_pos
  have hA1 : 1 ≤ Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := Real.one_le_sqrt.2 hM1
  have h_step_38559 : (0 : ℝ) < q₁ := Nat.cast_pos.2 (NeZero.pos q₁)
  have h_step_54871 : (0 : ℝ) < q₁' := Nat.cast_pos.2 (NeZero.pos q₁')
  have h_step_13241 : (1 : ℝ) ≤ sc.T ^ (c₀ + 4) := one_le_pow₀ aux_sym_9572
  have h_step_20977 : (q₁' : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_right h_step_54871.le h_step_13241) h_step_24518
  have h_step_10218 : (q₁ : ℝ) ≤ q :=
    le_trans (le_mul_of_one_le_right h_step_38559.le (one_le_pow₀ aux_sym_9572)) s.fld_1934
  have h_step_21311 : zc ≤ Real.log q₁ := aux_sym_1439.trans (Real.log_le_log h_step_54871 h_step_20977)
  have h_step_38090 : Real.log q₁ ≤ z := (Real.log_le_log h_step_38559 h_step_10218).trans hqz
  have h_step_8394 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg h_step_41466.le _
  have h_step_11678 := hR.aux_sym_9825; have h_step_19299 := hR.log_fld_14
  have h_step_55085 : Real.log q₁ ≤ US := by linarith
  have hq₀ : (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_54871.le) h_step_24518
  obtain ⟨Q, Q₂, h_step_17208, h_step_11263, h_step_2166, h_step_3981, hQ₂, hlo, h_step_16135⟩ := log_le_lem_170 (lo := h_step_38513) aux_sym_9572 q₁
  have h_step_375 : Real.log Q₂ ≤ US := by
    have := max_le h_step_8394 hR.fld_1666
    linarith
  have hcell : ∀ α : Φ × Fin (r + 1), ∃ ζ : ZmodDistLogStruct2 w sc q₁ ((AuxNs259.auxDef_13334 r η k₀ α.2).aux_sym_3831 h η),
      aux_sym_7357.ZmodNnrealStruct ζ := fun α => (hR.aux_sym_8401 _ (AuxNs4322.aux_lem_29277 hN α.2)).2 q₁ h_step_21311 h_step_55085
  choose h_step_50171 h_step_35904 using hcell
  have h₁ := aux_lem_8460 (β := β) (mul_nonneg hR.fld_2953 (Real.sqrt_nonneg _)) (s.upper h_step_50171 h_step_35904)
  have hx : ∀ x : aux_sym_4585 Φ β r, Le (aux_sym_7357.zmodDef_178 q₁ q₁') ((h_step_50171 x.1).toAuxStruct302.smul (nnrealDef_89 β r x.2))
      (h_step_48389 x).toAuxStruct302 (5 * aux_sym_7357.aux_decl_302 sc 2) := fun x =>
    of_log_nnreal_lem_18 hcc hT hR.aux_sym_8401 (AuxNs4322.aux_lem_29277 hN x.1.2) (aux_lem_5028 hN x.1.2 (Nat.lt_succ_iff.1 x.2.2))
      (aux_le_lem_6608 x.2) (fun j k => aux_le_lem_5794 hN x.1.2 x.2 j k) h_step_21311 h_step_55085 hlo h_step_2166 h_step_375 hR.fld_2164
      hq₀ h_step_3981 hQ₂ (h_step_50171 x.1) (h_step_35904 x.1) (h_step_48389 x) (h_step_21185 x)
  have h₂ := AuxNs207.aux_lem_9056 (AuxNs207.sqrt_sum_lem_2 hx)
    (aux_lem_20100 (of_zmod_lem_122 (β := β) fun α => (h_step_50171 α).toAuxStruct302))
  have aux_sym_3024 := aux_lem_26590 (β := β) hR.fld_2153 hR.aux_sym_3324 s.mod
  have hτ := zmod_finset_le_lem_12 (σ := aux_sym_4585 Φ β r) (Q := fun _ => q) (q := fun _ => q₁) (p := fun _ => q₁')
  have h_step_31128 : (0 : ℝ) ≤ ∑ _x : aux_sym_4585 Φ β r, (q₁' : ℝ) / q₁ := by positivity
  have hsum : ∑ _x : aux_sym_4585 Φ β r, (q₁' : ℝ) / q₁ = Fintype.card (aux_sym_4585 Φ β r) * ((q₁' : ℝ) / q₁) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_28292 : (q₁' : ℝ) / q₁ ≤ (sc.T ^ (c₀ + 4))⁻¹ := by
    rw [div_le_iff₀ h_step_38559, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h_step_24518
  have h_step_55692 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T := by
    refine hR.card_le.trans ?_
    calc sc.T ^ (1 / 100000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have aux_sym_5406 : sc.T * sc.T ^ 3 ≤ sc.T ^ (c₀ + 4) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_2030 : sc.T * (sc.T ^ (c₀ + 4))⁻¹ ≤ (sc.T ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact aux_sym_5406
  have aux_sym_9278 : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
    rw [Real.rpow_neg h_step_41466.le]
    norm_cast
  have h_step_13443 : ∑ _x : aux_sym_4585 Φ β r, (q₁' : ℝ) / q₁ ≤ sc.T ^ (-3 : ℝ) := by
    rw [hsum, aux_sym_9278]
    refine le_trans ?_ h_step_2030
    exact mul_le_mul h_step_55692 h_step_28292 (by positivity) h_step_41466.le
  have hτ1 : ∑ _x : aux_sym_4585 Φ β r, (q₁' : ℝ) / q₁ ≤ 1 :=
    h_step_13443.trans (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num))
  refine AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_18612 (h_step_36454 := zmodDef_292) h₁ h₂ (fun d => zmod_bijective_lem_12 d) h_step_31128 hτ1 ?_ aux_sym_3024) ?_
  · convert hτ using 3
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · have h_step_6503 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) =
        Fintype.card (Φ × Fin (r + 1)) * ((aux_sym_637 β r : ℝ) + 1) := by
      simp only [aux_sym_4585, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have h_step_22832 : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((aux_sym_637 β r : ℝ) + 1) =
        Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
      rw [h_step_6503, Real.sqrt_mul (Nat.cast_nonneg _)]
    have h_step_39230 : Real.sqrt (∑ _x : aux_sym_4585 Φ β r, (5 * aux_sym_7357.aux_decl_302 sc 2) ^ 2) =
        5 * aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (by positivity), mul_comm]
    have h_step_29808 := aux_le_lem_1946 h_step_31128 h_step_13443 hS0
    have aux_sym_6640 : 0 ≤ aux_sym_9833.aux_sym_406 (∑ _x : aux_sym_4585 Φ β r, (q₁' : ℝ) / q₁) S := by
      unfold aux_sym_9833.aux_sym_406; exact Real.sqrt_nonneg _
    rw [mul_assoc δ₁, h_step_22832, h_step_39230]
    set A := Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))
    set b : ℝ := (aux_sym_637 β r : ℝ) + 1
    have hb : 1 ≤ b := by simp only [b]; linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ aux_sym_637 β r)]
    have he := hR.aux_sym_3324; have hΛ := hR.fld_2153
    have h1 : b * e ≤ 10 * b * e * A := by
      have hX : 0 ≤ b * e := by positivity
      calc b * e = (b * e) * 1 := by ring
        _ ≤ (b * e) * (10 * A) := mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * e * A := by ring
    have h2 : b * Λ * aux_sym_9833.aux_sym_406 (∑ _x : aux_sym_4585 Φ β r, (q₁' : ℝ) / q₁) S ≤
        10 * b * Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S * A := by
      have h_step_53302 : 0 ≤ b * Λ := by positivity
      have hX : 0 ≤ b * Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S := by positivity
      calc b * Λ * aux_sym_9833.aux_sym_406 (∑ _x : aux_sym_4585 Φ β r, (q₁' : ℝ) / q₁) S
          ≤ b * Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S := mul_le_mul_of_nonneg_left h_step_29808 h_step_53302
        _ = (b * Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S) * 1 := by ring
        _ ≤ (b * Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S) * (10 * A) :=
          mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S * A := by ring
    have h3 : 5 * aux_sym_7357.aux_decl_302 sc 2 * A ≤ 5 * aux_sym_7357.aux_decl_302 sc 8 * A := by
      have := mul_le_mul_of_nonneg_right h_step_16356 (by positivity : (0 : ℝ) ≤ 5 * A)
      linarith
    have hfin : (2 * δ₁ + 10 * aux_sym_7357.aux_decl_302 sc 8 + 10 * b * (e + Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S)) * A =
        2 * (δ₁ * A) + 2 * (5 * aux_sym_7357.aux_decl_302 sc 8 * A) + 10 * b * e * A +
          10 * b * Λ * aux_sym_9833.aux_sym_406 (sc.T ^ (-3 : ℝ)) S * A := by ring
    rw [hfin]
    linarith

end aux_sym_10207.AuxNs200.AuxNs1923
