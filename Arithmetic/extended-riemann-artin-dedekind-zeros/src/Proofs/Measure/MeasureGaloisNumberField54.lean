module

public import Proofs.Measure.MeasureGaloisNumberField121
public import Proofs.Measure.MeasureGaloisNumberField39
public import Proofs.Measure.MeasureNumberFieldDist
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq36
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_19081 {E : AuxNs3964 L} (F : E.AuxNs1635) : AuxNs2909 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  AuxNs2909.aux_decl_90 (F.X.aux_lem_18355 F.S.r le_rfl)

theorem aux_lem_25228 {E : AuxNs3964 L} (F : E.AuxNs1635) :
    AuxNs2909 fun ω (j : Fin F.S.r) => (aux_sym_9732 F j ω, F.X.U ω j) := by
  have h := F.X.aux_lem_18355 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → aux_sym_8728 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) ≃
      ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N j) × aux_sym_8728 E.w.D F.S.aux_sym_3030) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → aux_sym_8728 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : AuxNs2909 (aux_sym_352 (fun ω (j : Fin F.S.r) => (aux_sym_9732 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    aux_sym_1069.aux_lem_17925 h e
  exact AuxNs2909.aux_decl_90 h2

theorem aux_sym_233 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    -(E.Z ^ k)⁻¹ ≤ aux_sym_6129 (u₀ F) (aux_sym_6227 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := aux_sym_10207.AuxNs3964.AuxNs1842.AuxNs5876.aux_le_lem_9489 (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_step_35869 : E.AuxNs149 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.aux_sym_2847 := (le_max_right _ _).trans hE.1
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by norm_num) hcR
  have hr := F.r_eq
  have aux_sym_5944 := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) aux_sym_5944
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.aux_sym_5686]
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [AuxNs3964.A, Real.coe_toNNReal _ (mul_nonneg h_step_45916.le h_step_1054.le)]
  have h_step_37854 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hm1 : 1 ≤ F.m' := F.fld_1701.trans F.aux_sym_2600
  have h_step_32598 : ∀ j, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, AuxNs2764.AuxNs1879.aux_lem_20776 F j⟩
  have h_step_12497 : ∀ i : Fin F.S.r, aux_sym_7570 E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have hUX' : ∀ i : Fin F.S.r, AuxNs2909 (F.X.X' i) := fun i => (aux_iff_lem_1763.1 (aux_lem_19081 F)).1 i
  have h_step_7259 : ∀ j : Fin F.S.r, AuxNs2909 (aux_sym_9732 F j) := fun j => AuxNs2909.aux_decl_90 ((aux_iff_lem_1763.1 (aux_lem_25228 F)).1 j)
  have h_step_29535 : ∀ j : Fin F.S.r, H (aux_sym_9732 F j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(h_step_7259 j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := (h_step_12497 j).2
    have h2 : E.sc.T ≤ E.sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
    linarith
  have he0 : 0 < E.sc.e := E.sc.aux_sym_1729
  have aux_sym_2439 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have h_step_16059 : ∀ i j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤
      aux_sym_6129 (E.ℛ.aux_sym_3555 (F.e i) (F.S.N i) (F.X.X' i)) (aux_sym_9505 E.w.W (aux_sym_9732 F j)) := fun i j =>
    aux_sym_10207.AuxNs205.aux_le_lem_8864 E.ℛ hc1 (h_step_32598 i) (h_step_12497 i) (hUX' i) (h_step_7259 j).1 (h_step_29535 j)
  have aux_sym_10077 : ∀ j : Fin F.S.r, -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ aux_sym_6129 (u₀ F) (aux_sym_9505 E.w.W (aux_sym_9732 F j)) := by
    intro j
    unfold u₀ AuxNs3964.finsetDef_88
    rw [aux_sym_4249.aux_sym_10020.aux_sym_876]
    refine le_trans ?_ (aux_sym_10207.AuxNs3964.AuxNs17.sum_le_of_finset_lem_24 Finset.univ _ _)
    calc -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) = ∑ _i : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [aux_sym_4249.aux_sym_10020.aux_sym_876]; exact h_step_16059 i j
  have aux_sym_1386 : 0 ≤ (F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2) := by positivity
  have h_step_13495 : -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) ≤
      aux_sym_6129 (u₀ F) (finsetDef_253 F) := by
    unfold finsetDef_253
    refine le_trans ?_ (aux_sym_10207.AuxNs3964.AuxNs17.sum_le_of_finset_lem_24 Finset.univ _ _)
    simp only [aux_sym_4249.aux_sym_10020.eq_of_nnreal_lem_359]
    have h_step_12338 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
        ((F.σ j).toNNReal : ℝ) * aux_sym_6129 (u₀ F) (aux_sym_9505 E.w.W (aux_sym_9732 F j)) := by
      intro j
      have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
      have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
        rw [Real.coe_toNNReal']
        exact max_le (F.fld_1136 j) (by positivity)
      have p1 := mul_le_mul_of_nonneg_left (aux_sym_10077 j) hs0
      have p2 := mul_le_mul_of_nonneg_right hs1 aux_sym_1386
      linarith
    calc _ = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => h_step_12338 j
  have h_step_25315 : (F.S.r : ℝ) ≤ E.Z := by
    rw [hr]; exact le_trans (by exact_mod_cast F.r_le) F.fld_2145
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_step_35869
  unfold aux_sym_6227
  rw [aux_sym_4249.aux_sym_10020.eq_of_nnreal_lem_359, NNReal.coe_inv]
  have h1 := mul_le_mul_of_nonneg_left h_step_13495 (inv_nonneg.mpr h_step_37854.le)
  have aux_sym_8036 : E.g.β * E.Z ≠ 0 := by positivity
  have e1 : (E.A : ℝ)⁻¹ * -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) =
      -((F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2)) := by
    rw [hA]; field_simp
  have aux_sym_4352 : (F.S.r : ℝ) ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ (by positivity) h_step_25315 2
  have h2 : (F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ :=
    mul_le_mul aux_sym_4352 h_step_14050 aux_sym_2439 (by positivity)
  have e2 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add]; field_simp
  linarith

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336

end
