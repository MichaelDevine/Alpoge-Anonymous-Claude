module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.General.CardEq
public import Proofs.Measure.MeasureGaloisNumberFieldLe136
public import Proofs.Measure.MeasureGaloisNumberFieldExists6
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasureZmodDistLe32
public import Proofs.Galois.GaloisNumberFieldAlgHomLe19
public import Proofs.Galois.GaloisNumberFieldAlgHom4
public import Proofs.Galois.GaloisNumberFieldAlgHomLe18
public import Proofs.Galois.GaloisNumberFieldDistEqZero
public import Proofs.Measure.MeasureIntegralEventually2
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs213
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_sum_le_of_finset_lem_10 {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  have key : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  exact key _

theorem sum_le_lem_192 {σ : ℕ → ℝ} {r : ℕ} (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) :
    ∑ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) ≤ σ 0 := by
  have h1 : ∀ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) = σ j - σ (j + 1) := fun j _ =>
    Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ j)))
  have h2 : ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) = σ 0 - σ r := Finset.sum_range_sub' σ r
  rw [Finset.sum_congr rfl h1, h2, hr r le_rfl]
  linarith

theorem sqrt_le_lem_31 (E : AuxNs3964 L) {σ : ℕ → ℝ} {r m q : ℕ} [NeZero q] {X : aux_sym_1797 → aux_sym_8728 E.w.D q} (hX : AuxNs2909 X)
    (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) (hq : aux_sym_7570 E.w E.sc m q) :
    aux_sym_2804 (E.finsetDef_11 σ r X) ≤ σ 0 * Real.sqrt E.sc.T := by
  unfold AuxNs3964.finsetDef_11
  refine (aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs129.le_of_finset_lem_146 E.w _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, aux_sym_2804 ((σ j - σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X)) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * Real.sqrt E.sc.T := by
    intro j _
    rw [aux_sym_4249.aux_sym_10020.aux_eq_lem_14871]
    exact mul_le_mul_of_nonneg_left (aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs73.aux_le_lem_6676 E.w hX
      (fun x => zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ (j + 1)) (aux_sym_1850 (E.w.aux_decl_33 1) x)) hq.2) (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_le_lem_192 hσ hr) (Real.sqrt_nonneg _)

theorem dist_le_of_log_card_lem_4 (E : AuxNs3964 L) {σ : ℕ → ℝ} {r q q' : ℕ} [NeZero q] [NeZero q'] {X : aux_sym_1797 → aux_sym_8728 E.w.D q}
    {X' : aux_sym_1797 → aux_sym_8728 E.w.D q'} (hX : AuxNs2909 X) (hX' : AuxNs2909 X') (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0)
    {x F : ℝ} (hx : aux_sym_297 (fun o => E.w.algHomDef_175 1 X o ≠ E.w.algHomDef_175 1 X' o) ≤ x) (hx2 : x ≤ 1 / 2)
    (hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ F) :
    dist (E.finsetDef_11 σ r X) (E.finsetDef_11 σ r X') ≤ σ 0 * (2 * aux_sym_2300 x F) := by
  unfold AuxNs3964.finsetDef_11
  refine (dist_sum_le_of_finset_lem_10 _ _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X))
      ((σ j - σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X')) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * (2 * aux_sym_2300 x F) := by
    intro j hj
    haveI : NeZero (E.P ^ (j + 1)) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc : Real.log (Fintype.card (aux_sym_8728 E.w.D (E.P ^ (j + 1)))) ≤ F := by
      rw [E.w.card_eq_lem_11]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hj' : ((j : ℝ) + 1) ≤ r := by exact_mod_cast Finset.mem_range.1 hj
      have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
      have h3 := mul_le_mul_of_nonneg_right hj' (mul_nonneg (Nat.cast_nonneg (Fintype.card E.w.D)) hl)
      linarith
    refine dist_le_of_log_card_lem_3 E.w.W
      (hX.1.comp (fun x => zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ (j + 1)) (aux_sym_1850 (E.w.aux_decl_33 1) x)))
      (hX'.1.comp (fun x => zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ (j + 1)) (aux_sym_1850 (E.w.aux_decl_33 1) x))) ?_ hx2 hc
    refine le_trans (aux_sym_9833.aux_le_lem_6681 (B := fun o => E.w.algHomDef_175 1 X o ≠ E.w.algHomDef_175 1 X' o) fun o h he => h ?_) hx
    show zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ (j + 1)) (E.w.algHomDef_175 1 X o) = zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ (j + 1)) (E.w.algHomDef_175 1 X' o)
    rw [he]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h0 : 0 ≤ 2 * aux_sym_2300 x F := by unfold aux_sym_2300; positivity
  exact mul_le_mul_of_nonneg_right (sum_le_lem_192 hσ hr) h0

theorem aux_eq_zero_lem_1768 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'] (a : aux_sym_4209 L) (σ : ℕ → ℝ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q)
      (X' : aux_sym_1797 → aux_sym_8728 E.w.D q'), E.AuxNs2627 m a q → E.AuxNs2627 m a q' → AuxNs2909 X → AuxNs2909 X' → (r : ℝ) ≤ E.Z →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      aux_sym_297 (fun o => E.w.algHomDef_175 1 X o ≠ E.w.algHomDef_175 1 X' o) ≤ (E.Υ : ℝ)⁻¹ →
      |E.S.b (E.ℛ.aux_sym_3555 a q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) - E.S.b (E.ℛ.aux_sym_3555 a q' X') (E.S.aux_sym_344 (E.finsetDef_11 σ r X'))| ≤
        E.g.β * (E.Z ^ (k + 1))⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := aux_sym_10207.AuxNs1799.sqrt_exists_lem (L := L)
  refine ⟨max c₀ (k + 40), ?_⟩
  intro E hE m r q q' _ _ a σ X X' h_step_34073 h_step_9430 hX hX' h_step_25315 hσ h_step_17872 h_step_52280 hpr
  have hc : k + 40 ≤ E.aux_sym_2847 := le_trans (le_max_right _ _) hE.1
  have hT : 100 ≤ E.sc.T := E.sc.aux_sym_5686
  have aux_sym_4786 : 0 < E.sc.T := by linarith
  have aux_sym_9572 : 1 ≤ E.sc.T := by linarith
  have aux_sym_1266 : 1 ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have hZT : E.Z ^ (k + 2) ≤ E.sc.T :=
    (pow_le_pow_right₀ aux_sym_1266 (by omega : k + 2 ≤ max c₀ (k + 40))).trans hE.2.1
  have h_step_43784 : E.Z ≤ E.sc.T := (le_self_pow₀ aux_sym_1266 (by omega : k + 2 ≠ 0)).trans hZT
  obtain ⟨⟨⟨he, h_step_37521⟩, hW⟩, _⟩ := E.aux_sym_7415
  obtain ⟨_, _, h_step_49283, h_step_38957, _⟩ := hW
  have h_step_10953 : 1 ≤ E.g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45916 : 0 < E.g.β := by linarith
  have h_step_17974 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have aux_sym_8118 : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.aux_sym_2847 := le_self_pow₀ h_step_17974 (by omega)
  have aux_sym_3777 : E.sc.T ^ 40 ≤ (E.g.β * E.sc.T) ^ E.aux_sym_2847 :=
    (pow_le_pow_right₀ aux_sym_9572 (by omega : 40 ≤ E.aux_sym_2847)).trans (pow_le_pow_left₀ aux_sym_4786.le (by nlinarith) _)
  have h_step_6564 : (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ (E.Υ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (E.g.β * E.sc.T) ^ E.aux_sym_2847 := one_le_pow₀ h_step_17974
    have h2 := E.fld_1571
    have h3 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by simp [AuxNs3964.Υ, AuxNs3964.P]
    have h4 : (E.g.β * E.sc.T) ^ E.aux_sym_2847 * (E.g.β * E.sc.T) ^ E.aux_sym_2847 ≤ E.sc.lo * E.sc.lo :=
      mul_le_mul h_step_38957 h_step_38957 (by positivity) (by linarith)
    rw [h3]
    nlinarith
  have h_step_48326 : 2 * E.g.β ≤ (E.Υ : ℝ) := by nlinarith
  have h_step_23405 : (E.Υ : ℝ)⁻¹ ≤ E.sc.τ / 2 := by
    calc (E.Υ : ℝ)⁻¹ ≤ (2 * E.g.β)⁻¹ := inv_anti₀ (by positivity) h_step_48326
      _ = E.g.β⁻¹ / 2 := by ring
      _ ≤ E.sc.τ / 2 := by linarith
  have h_step_18578 : (E.Υ : ℝ)⁻¹ ≤ (E.sc.T ^ 40)⁻¹ := inv_anti₀ (by positivity) (aux_sym_3777.trans h_step_6564)
  have h_step_15745 : (0 : ℝ) ≤ (E.Υ : ℝ)⁻¹ := by positivity
  have h_step_51132 : (E.Υ : ℝ)⁻¹ ≤ 1 / 2 := by
    have h_step_31637 : (2 : ℝ) ≤ E.sc.T ^ 40 := by
      have := le_self_pow₀ aux_sym_9572 (by norm_num : 40 ≠ 0)
      linarith
    refine h_step_18578.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h_step_31637
  have h_step_41279 : 0 ≤ σ 0 := by
    have := hσ (Nat.zero_le r)
    rw [h_step_52280 r le_rfl] at this
    exact this
  have h_step_4252 : σ 0 ≤ E.g.β * E.Z := h_step_17872 0
  have h_step_32598 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨h_step_34073.1, h_step_34073.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_34073.2.2.2.1⟩
  have hy : dist (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 a q' X') ≤ E.sc.e * E.sc.T ^ 2 :=
    E.ℛ.dist_le_lem_229 (by omega) h_step_32598 h_step_34073.2.2.2.2 h_step_9430.2.2.2.2 hX hX' (hpr.trans h_step_23405)
  have hy2 : dist (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 a q' X') ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 :=
    hy.trans (mul_le_mul_of_nonneg_right he (by positivity))
  obtain ⟨z', h_step_21565, h_step_50059⟩ := hc₀ E (hE.mono (le_max_left _ _)) m q' a X' h_step_9430 hX'
  have h_step_6476 : aux_sym_2804 z' ≤ Real.sqrt E.sc.T :=
    AuxNs6519.aux_le_lem_1753 E.w.W.mass (Real.sqrt_nonneg _) h_step_21565
  have hsq : Real.sqrt E.sc.T ≤ E.sc.T := by
    calc Real.sqrt E.sc.T ≤ Real.sqrt (E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq aux_sym_4786.le
  have h_step_35900 : (E.sc.T ^ 3)⁻¹ ≤ E.sc.T := by
    have : (1 : ℝ) ≤ E.sc.T ^ 3 := one_le_pow₀ aux_sym_9572
    calc (E.sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      _ ≤ E.sc.T := aux_sym_9572
  have h_step_9298 : aux_sym_2804 (E.ℛ.aux_sym_3555 a q' X') ≤ 2 * E.sc.T := by
    have h1 : aux_sym_2804 (E.ℛ.aux_sym_3555 a q' X') ≤ dist (E.ℛ.aux_sym_3555 a q' X') z' + aux_sym_2804 z' := by
      show dist _ 0 ≤ dist _ z' + dist z' 0
      exact dist_triangle _ _ _
    linarith
  have aux_sym_1930 : E.S.aux_sym_195.aux_sym_10069 (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) = 0 := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.aux_eq_zero_lem_582 E.S.aux_sym_195 _
  have h_step_8984 : E.S.aux_sym_195.aux_sym_10069 (E.S.aux_sym_344 (E.finsetDef_11 σ r X')) = 0 := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.aux_eq_zero_lem_582 E.S.aux_sym_195 _
  have hL := E.S.aux_sym_195.dist_le_lem_354 (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 a q' X') aux_sym_1930
  have hR := E.S.aux_sym_195.dist_le_lem_147 (E.ℛ.aux_sym_3555 a q' X') aux_sym_1930 h_step_8984
  have h_step_12727 : dist (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) AuxNs423.o ≤ E.g.β * E.Z * E.sc.T := by
    refine le_trans (le_of_eq (E.S.aux_sym_195.dist_eq_lem_21 _)) ?_
    refine (aux_sym_6440.aux_le_lem_2853 E.S.aux_sym_195.aux_sym_1852 _).trans ((sqrt_le_lem_31 E hX hσ h_step_52280 h_step_34073.2.2.2.2).trans ?_)
    exact mul_le_mul h_step_4252 hsq (Real.sqrt_nonneg _) (by positivity)
  have h_step_660 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP0 : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
    rw [← Real.log_pow]
    calc Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z := Real.log_le_log (by positivity) E.pow_le
      _ ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_step_1054
      _ ≤ E.Z := by linarith
  have h_step_46413 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.sc.T ^ 20 := by
    calc (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.Z * E.Z :=
          mul_le_mul h_step_25315 h_step_660 h_step_46413 h_step_1054.le
      _ ≤ E.sc.T * E.sc.T := mul_le_mul h_step_43784 h_step_43784 h_step_1054.le aux_sym_4786.le
      _ = E.sc.T ^ 2 := by ring
      _ ≤ E.sc.T ^ 20 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have hf := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs34.aux_le_lem_4853 hT h_step_15745 h_step_18578
  have hdn : dist (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) (E.S.aux_sym_344 (E.finsetDef_11 σ r X')) ≤ E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by
    refine (aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.dist_le_lem_381 E.S.aux_sym_195 _ _).trans
      ((dist_le_of_log_card_lem_4 E hX hX' hσ h_step_52280 hpr h_step_51132 hF).trans ?_)
    have h0 : 0 ≤ 2 * aux_sym_2300 (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20) := by unfold aux_sym_2300; positivity
    calc σ 0 * (2 * aux_sym_2300 (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20)) ≤ (E.g.β * E.Z) * (2 * (2 * (E.sc.T ^ 10)⁻¹)) :=
          mul_le_mul h_step_4252 (by linarith) h0 (by positivity)
      _ = E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by ring
  have h_step_37854 : 0 < E.Z ^ (k + 1) := by positivity
  have h_step_8684 : E.Z * E.Z ^ (k + 1) ≤ E.sc.T := by
    have : E.Z * E.Z ^ (k + 1) = E.Z ^ (k + 2) := by ring
    rw [this]
    exact hZT
  have aux_sym_2708 : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ E.aux_sym_2847 := by
    have h5 : E.sc.T ^ 5 ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have aux_sym_10106 : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T :=
      mul_le_mul_of_nonneg_left h_step_8684 (by positivity)
    calc 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T := aux_sym_10106
      _ = E.sc.T ^ 4 * 4 := by ring
      _ ≤ E.sc.T ^ 4 * E.sc.T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ E.aux_sym_2847 := h5
  have h_step_53901 : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ 10 := by
    have h_step_21241 : E.sc.T ≤ E.sc.T ^ 8 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have aux_sym_10106 : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T :=
      mul_le_mul_of_nonneg_left h_step_8684 (by positivity)
    calc 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T := aux_sym_10106
      _ = E.sc.T ^ 2 * 32 := by ring
      _ ≤ E.sc.T ^ 2 * E.sc.T ^ 8 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 10 := by ring
  have aux_sym_6793 : 2 * dist (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 a q' X') * dist (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) AuxNs423.o ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * dist (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 a q' X') * dist (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) AuxNs423.o
        ≤ 2 * ((E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2) * (E.g.β * E.Z * E.sc.T) := by
          gcongr
      _ = (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (E.sc.T ^ E.aux_sym_2847)⁻¹ := by ring
      _ ≤ (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) aux_sym_2708) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  have aux_sym_4295 : 2 * aux_sym_2804 (E.ℛ.aux_sym_3555 a q' X') * dist (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) (E.S.aux_sym_344 (E.finsetDef_11 σ r X')) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * aux_sym_2804 (E.ℛ.aux_sym_3555 a q' X') * dist (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) (E.S.aux_sym_344 (E.finsetDef_11 σ r X'))
        ≤ 2 * (2 * E.sc.T) * (E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹)) := by
          gcongr
      _ = (16 * E.sc.T * E.Z * E.g.β) * (E.sc.T ^ 10)⁻¹ := by ring
      _ ≤ (16 * E.sc.T * E.Z * E.g.β) * (32 * E.sc.T * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h_step_53901) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  calc |E.S.b (E.ℛ.aux_sym_3555 a q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) - E.S.b (E.ℛ.aux_sym_3555 a q' X') (E.S.aux_sym_344 (E.finsetDef_11 σ r X'))|
      ≤ |E.S.b (E.ℛ.aux_sym_3555 a q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) - E.S.b (E.ℛ.aux_sym_3555 a q' X') (E.S.aux_sym_344 (E.finsetDef_11 σ r X))| +
        |E.S.b (E.ℛ.aux_sym_3555 a q' X') (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) - E.S.b (E.ℛ.aux_sym_3555 a q' X') (E.S.aux_sym_344 (E.finsetDef_11 σ r X'))| :=
        abs_sub_le _ _ _
    _ ≤ 2 * dist (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 a q' X') * dist (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) AuxNs423.o +
        2 * aux_sym_2804 (E.ℛ.aux_sym_3555 a q' X') * dist (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) (E.S.aux_sym_344 (E.finsetDef_11 σ r X')) := add_le_add hL hR
    _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 + E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := add_le_add aux_sym_6793 aux_sym_4295
    _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by ring

end aux_sym_10207.AuxNs3964.MeasureGaloisNs213

end
