module

public import Proofs.Measure.MeasureGaloisNumberField121
public import Proofs.Measure.MeasureNumberFieldDist
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq36
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.MeasureGaloisNs22
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : AuxNs3964 L}

theorem aux_lem_4417 (F : E.AuxNs1635) : AuxNs2909 fun ω (j : Fin F.S.r) => (aux_sym_9732 F j ω, F.X.U ω j) := by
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

theorem aux_le_lem_5027 (F : E.AuxNs1635) (j : Fin F.S.r) : AuxNs2909 (aux_sym_9732 F j) ∧ H (aux_sym_9732 F j) ≤ E.sc.T ^ 2 := by
  have h_step_7259 : AuxNs2909 (aux_sym_9732 F j) := by
    let g : ((i : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N i) × aux_sym_8728 E.w.D F.S.aux_sym_3030) →+ aux_sym_8728 E.w.D (F.S.N j) :=
      (AddMonoidHom.fst _ _).comp
        (Pi.evalAddMonoidHom (fun i : Fin F.S.r => aux_sym_8728 E.w.D (F.S.N i) × aux_sym_8728 E.w.D F.S.aux_sym_3030) j)
    have hg : Function.Surjective g := fun y =>
      ⟨Pi.single (M := fun i : Fin F.S.r => aux_sym_8728 E.w.D (F.S.N i) × aux_sym_8728 E.w.D F.S.aux_sym_3030) j (y, 0), by
        show (Pi.single (M := fun i : Fin F.S.r => aux_sym_8728 E.w.D (F.S.N i) × aux_sym_8728 E.w.D F.S.aux_sym_3030) j (y, 0) j).1 = y
        rw [Pi.single_eq_same]⟩
    exact AuxNs2909.comp (aux_lem_4417 F) (aux_lem_30302 g hg)
  refine ⟨h_step_7259, ?_⟩
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_12497 : aux_sym_7570 E.w E.sc F.m' (F.S.N j) := F.adm j (by have h1 := j.isLt; have h2 := F.r_eq; omega)
  rw [AuxNs2909.H h_step_7259]
  have hcard : Real.log (Fintype.card (aux_sym_8728 E.w.D (F.S.N j))) =
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
    have : (Fintype.card (aux_sym_8728 E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      simp [aux_sym_8728, Fintype.card_pi, ZMod.card]
    rw [this, Real.log_pow]
  rw [hcard]
  exact h_step_12497.2.trans (le_self_pow₀ aux_sym_9572 (by norm_num))

end aux_sym_10207.AuxNs3964.AuxNs2213.MeasureGaloisNs22

namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs336 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    -(E.g.β * (E.Z ^ k)⁻¹) ≤ (E.A : ℝ) * aux_sym_6129 F.B (aux_sym_6227 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := aux_sym_10207.AuxNs3964.AuxNs1842.AuxNs5876.aux_le_lem_9489 (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_step_35869 : E.AuxNs149 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.aux_sym_2847 := (le_max_right _ _).trans hE.1
  have aux_sym_5944 := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) aux_sym_5944
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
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
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hcR
  have h_step_32598 : aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.aux_sym_10919.1, F.aux_sym_10919.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.aux_sym_10919.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 F.B (aux_sym_9505 E.w.W (AuxNs2213.aux_sym_9732 F j)) := fun j =>
    aux_sym_10207.AuxNs205.aux_le_lem_8864 E.ℛ hc1 h_step_32598 F.aux_sym_10919.2.2.2.2 h_step_54353 (MeasureGaloisNs22.aux_le_lem_5027 F j).1.1
      (MeasureGaloisNs22.aux_le_lem_5027 F j).2
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_step_35869
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_step_12338 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * aux_sym_6129 F.B (aux_sym_9505 E.w.W (AuxNs2213.aux_sym_9732 F j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.fld_1136 j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0
      (by linarith : (0 : ℝ) ≤ aux_sym_6129 F.B (aux_sym_9505 E.w.W (AuxNs2213.aux_sym_9732 F j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have aux_sym_838 := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  have hsum : -(E.g.β * (E.Z ^ k)⁻¹) ≤ aux_sym_6129 F.B (AuxNs2213.finsetDef_253 F) := by
    unfold aux_sym_10207.AuxNs3964.AuxNs2213.finsetDef_253
    refine le_trans ?_ (aux_sym_10207.AuxNs3964.AuxNs17.sum_le_of_finset_lem_24 Finset.univ _ F.B)
    simp only [aux_sym_4249.aux_sym_10020.eq_of_nnreal_lem_359]
    have hr : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.fld_2145
    have hq : 0 ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ := by positivity
    have e1 : E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z = E.g.β * (E.Z ^ k)⁻¹ := by
      rw [pow_add]
      field_simp
      try ring
    have hqr := mul_le_mul_of_nonneg_left hr hq
    calc -(E.g.β * (E.Z ^ k)⁻¹) ≤ ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
          calc (F.S.r : ℝ) * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹)
              = E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * F.S.r := mul_comm _ _
            _ ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z := hqr
            _ = E.g.β * (E.Z ^ k)⁻¹ := e1
      _ ≤ _ := Finset.sum_le_sum fun j _ => h_step_12338 j
  have h_step_37854 : (E.A : ℝ) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_157 E
  rw [aux_sym_6227]
  simp only [aux_sym_4249.aux_sym_10020.eq_of_nnreal_lem_359, NNReal.coe_inv]
  rw [← mul_assoc, mul_inv_cancel₀ h_step_37854, one_mul]
  exact hsum

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336

end
