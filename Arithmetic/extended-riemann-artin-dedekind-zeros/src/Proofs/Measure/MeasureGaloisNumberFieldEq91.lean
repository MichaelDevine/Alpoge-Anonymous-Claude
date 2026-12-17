module

public import Proofs.Measure.MeasureGaloisNumberField39
public import Proofs.Measure.MeasureGaloisNumberFieldLe169
public import Proofs.Measure.MeasureGaloisNumberFieldLe244
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasurableMeasureIntegrable86

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs3961
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section AuxNs4832

variable {E : AuxNs3964 L}

theorem aux_eq_lem_9129 (F : E.AuxNs1635) (j : Fin F.S.r) (ω : aux_sym_1797) :
    F.X.X' j ω = aux_sym_9732 F j ω + aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (F.X.U ω j) := by
  unfold aux_sym_9732
  exact (sub_add_cancel _ _).symm

theorem aux_lem_1281 (F : E.AuxNs1635) : AuxNs2909 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  AuxNs2909.aux_decl_90 (F.X.aux_lem_18355 F.S.r le_rfl)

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

theorem aux_le_lem_7136 (F : E.AuxNs1635) (j : ℕ) : ∀ k : ℕ, j + k ≤ F.S.r → F.S.N (j + k) ≤ F.S.N j := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := F.S.aux_sym_8414 (j + k) (by omega)
    have aux_sym_8036 : F.S.N (j + k) ≠ 0 := NeZero.ne _
    have hP : 0 < F.S.P * F.S.P ^ F.S.υ := by
      rcases Nat.eq_zero_or_pos (F.S.P * F.S.P ^ F.S.υ) with h | h
      · rw [h2, h, zero_mul] at aux_sym_8036
        exact absurd rfl aux_sym_8036
      · exact h
    have h3 : F.S.N (j + k + 1) ≤ F.S.N (j + k) := by
      rw [h2]
      exact Nat.le_mul_of_pos_left _ hP
    rw [← add_assoc]
    exact le_trans h3 h1

end AuxNs4832

theorem dist_le_lem_171 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ (F : E.AuxNs1635) (j : Fin F.S.r),
    dist (E.ℛ.aux_sym_3555 (F.e j) (F.S.N j) (F.X.X' j) ⊞₂ (F.σ j / E.A).toNNReal • aux_sym_9505 E.w.W (aux_sym_9732 F j))
      (E.ℛ.aux_sym_3555 (F.e j) F.S.aux_sym_3030 (fun ω => F.X.U ω j) ⊞₂ (F.σ j / E.A).toNNReal • aux_sym_9505 E.w.W (aux_sym_9732 F j)) ≤
      3 * (E.sc.e * E.sc.T ^ 2) := by
  obtain ⟨c₁, h₁⟩ := aux_le_lem_8171 (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F j
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (by omega)
  obtain ⟨hcR, -, -⟩ := hE
  have hr := F.r_eq
  have hj := j.isLt
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [AuxNs3964.A, Real.coe_toNNReal _ (mul_nonneg h_step_45916.le h_step_1054.le)]
  have h_step_37854 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.fld_1701.trans F.aux_sym_2600
  have h_step_32598 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e j) :=
    ⟨hm1, F.fld_2649, E.g, E.aux_sym_7415, E.fld_2971, AuxNs2764.AuxNs1879.aux_lem_20776 F j⟩
  have h_step_12497 : aux_sym_7570 E.w E.sc F.m' (F.S.N j) := F.adm j (by omega)
  have h_step_54534 : AuxNs2909 fun ω => (aux_sym_9732 F j ω, F.X.U ω j) :=
    (aux_iff_lem_1763.1 (aux_lem_4417 F)).1 j
  have h_step_7259 : AuxNs2909 (aux_sym_9732 F j) := AuxNs2909.aux_decl_90 h_step_54534
  have hXZ : AuxNs2909 (aux_sym_352 (fun ω => F.X.U ω j) (aux_sym_9732 F j)) :=
    aux_sym_1069.aux_lem_17925 h_step_54534 (Equiv.prodComm _ _)
  have hX' : AuxNs2909 (F.X.X' j) := (aux_iff_lem_1763.1 (aux_lem_1281 F)).1 j
  have hH : H (aux_sym_9732 F j) ≤ E.sc.T ^ 2 := by
    rw [AuxNs2909.H h_step_7259]
    have hcard : Real.log (Fintype.card (aux_sym_8728 E.w.D (F.S.N j))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
      have : (Fintype.card (aux_sym_8728 E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [aux_sym_8728, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    rw [hcard]
    exact h_step_12497.2.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
  have aux_sym_10975 : ∀ τ k μ, F.e j τ k μ ≤ (F.σ j / E.A).toNNReal := by
    intro τ k μ
    simp only [AuxNs1635.e, algHomIndicatorDef]
    split_ifs
    · have hind : (E.aux_sym_3794 F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
        unfold Set.indicator
        split_ifs <;> simp
      calc (F.α (k + j) / (E.A : ℝ)).toNNReal * (E.aux_sym_3794 F.i).indicator 1 μ
          ≤ (F.α (k + j) / (E.A : ℝ)).toNNReal * 1 := mul_le_mul_of_nonneg_left hind (by positivity)
        _ = (F.α (k + j) / (E.A : ℝ)).toNNReal := mul_one _
        _ ≤ (F.σ j / E.A).toNNReal := Real.toNNReal_le_toNNReal
            (div_le_div_of_nonneg_right ((F.aux_sym_2839 _).trans (F.fld_670 (Nat.le_add_left _ _))) h_step_37854.le)
    · positivity
  have hs : (F.σ j / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one, div_le_one h_step_37854, hA]
    exact F.fld_1136 j
  have h_step_38269 : F.S.aux_sym_3030 * E.Υ ≤ F.S.N j := by
    have h1 := aux_le_lem_7136 F j (F.S.r - j) (by omega)
    rw [show (j : ℕ) + (F.S.r - j) = F.S.r by omega] at h1
    have h2 := F.aux_sym_2393
    rw [← hr] at h2
    rw [mul_comm]
    exact le_trans h2 h1
  have hw := (h₁ E h_step_20940 0 (F.S.N j) F.S.aux_sym_3030 (aux_sym_9732 F j) (fun ω => F.X.U ω j) h_step_54534 h_step_38269).1
  have hc : E.aux_sym_10502 (aux_sym_9732 F j) (fun ω => F.X.U ω j) = F.X.X' j := by
    funext ω
    rw [aux_eq_lem_9129 F j ω]
    rfl
  rw [hc] at hw
  have aux_sym_398 : (fun o => E.w.algHomDef_175 1 (F.X.X' j) o ≠
        1 * E.w.algHomDef_175 1 (fun ω => F.X.U ω j) o + aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_9732 F j o)) =
      (fun o => E.w.algHomDef_175 1 (F.X.X' j) o ≠ E.w.algHomDef_175 1 (aux_sym_9732 F j) o + E.w.algHomDef_175 1 (fun ω => F.X.U ω j) o) := by
    funext o
    rw [one_mul, add_comm]
  have hpr : aux_sym_297 (fun o => E.w.algHomDef_175 1 (F.X.X' j) o ≠
      1 * E.w.algHomDef_175 1 (fun ω => F.X.U ω j) o + aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_9732 F j o)) ≤ E.sc.τ / 8 := by
    rw [aux_sym_398]
    linarith [E.sc.aux_sym_3445]
  exact aux_sym_10207.AuxNs205.dist_le_of_nnreal_lem_64 E.ℛ hc1 h_step_32598 F.fld_755 h_step_12497 hXZ hX' hH aux_sym_10975 hs 1 (Or.inl rfl)
    (aux_sym_1850 (E.w.aux_decl_33 1)) hpr

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs3961

end
