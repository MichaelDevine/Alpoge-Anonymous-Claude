module

public import Proofs.Measure.MeasureGaloisNumberFieldExists15
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe229
public import Proofs.Galois.GaloisNumberFieldNnreal15
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Measure.MeasureGaloisNumberFieldLe156

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs6642
variable {E : AuxNs3964 L} (F : E.AuxNs6642)

theorem aux_lt_lem_1217 : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.fld_423
  have hi := F.aux_sym_5094
  have hq : 1 ≤ (E.aux_sym_7328 - 1 - F.i) / E.m₁ := (Nat.one_le_div_iff hm).2 (by omega)
  show F.i < F.i + (E.aux_sym_7328 - 1 - F.i) / E.m₁ * E.m₁
  have : 0 < (E.aux_sym_7328 - 1 - F.i) / E.m₁ * E.m₁ := Nat.mul_pos (by omega) hm
  omega

theorem aux_sym_8143 : (0 : ℝ) < E.A := by
  have hβ := E.g.fld_2271
  have aux_sym_5944 : (0 : ℝ) < E.Z := by linarith [E.aux_sym_5516]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ aux_sym_5944).le]
  exact mul_pos hβ aux_sym_5944

theorem aux_lem_28378 : E.AuxNs2627 F.m F.y F.q :=
  ⟨F.fld_1701, F.m_le_n, F.fld_90, AuxNs3630.aux_sym_7704 E (fun τ j => by
    unfold aux_sym_7240; split_ifs <;> [exact F.aux_sym_1246.trans F.r_le; exact Nat.zero_le _]), F.adm⟩

theorem aux_lem_1448 : E.AuxNs2627 F.m F.s F.q :=
  ⟨F.fld_1701, F.m_le_n, F.fld_90, AuxNs3630.aux_sym_7704 E (fun τ j => by
    have h := F.aux_lt_lem_1217
    simp only [aux_sym_7240, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.aux_sym_1246.trans F.r_le
    · simpa using F.r_le
    · simp), F.adm⟩

theorem aux_lem_6712 : E.AuxNs2627 F.m F.aux_sym_5344 F.q := by
  refine ⟨F.fld_1701, F.m_le_n, F.fld_90, AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold algHomDef_224
    split_ifs
    · have hA : (0 : ℝ) < E.A := aux_sym_8143
      refine Real.toNNReal_le_one.2 ?_
      exact (div_le_one hA).2 (F.fld_1136 k)
    · exact zero_le_one
  · intro τ j k
    unfold algHomDef_224
    split_ifs with h1 h2 h2
    · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.fld_670 (Nat.le_succ k)) aux_sym_8143.le)
    · exact absurd ⟨h1.1, by omega⟩ h2
    · exact bot_le
    · exact le_rfl
  · intro τ j k hk
    unfold algHomDef_224
    have := F.r_le
    exact if_neg fun h => absurd h.2 (by omega)

theorem aux_le_lem_9399 : 1 ≤ E.Υ := by
  have h5 := E.aux_sym_10850
  have hP : 0 < E.P := by unfold AuxNs3964.P; omega
  exact Nat.one_le_pow _ _ hP

theorem aux_le_lem_3957 : F.q ≤ E.top := by
  rcases F.side.2.2 with h | h
  · exact le_trans (Nat.le_mul_of_pos_right _ (aux_le_lem_9399 (E := E))) h
  · exact h.le

theorem aux_lem_17850 : E.AuxNs421 F.m 0 F.q₁ := by
  have hU := aux_le_lem_9399 (E := E)
  have h4 := F.side.1
  have h_step_20804 := F.side.2.1
  have h_step_19041 : E.Υ ^ 3 ≤ F.q₁ := by
    rw [F.q₁_eq, Nat.le_div_iff_mul_le (by omega)]
    calc E.Υ ^ 3 * E.Υ = 1 * E.Υ ^ 4 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by
          have h5 := E.aux_sym_10850; unfold AuxNs3964.P; omega))
      _ ≤ F.q := h_step_20804
  refine ⟨?_, ?_, Or.inl ?_⟩
  · have hlt : F.q < (F.q₁ + 1) * E.Υ := by
      rw [F.q₁_eq, add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    have h_step_16755 : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast hlt
    have h_step_38427 : ((E.Υ : ℝ)) ^ 3 ≤ (F.q₁ : ℝ) := by exact_mod_cast h_step_19041
    have h_step_23503 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hU
    set u := E.sc.Y ^ F.m
    set U : ℝ := (E.Υ : ℝ)
    rcases le_or_gt (u * U ^ 2) 1 with h1 | h1
    · nlinarith [pow_le_pow_left₀ zero_le_one h_step_23503 3]
    · rcases Nat.eq_or_lt_of_le hU with aux_sym_8118 | aux_sym_3777
      · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← aux_sym_8118, Nat.div_one]
        have : U = 1 := by simp [U, ← aux_sym_8118]
        rw [hq, this]; rw [this] at h4; simpa using h4
      · have h_step_49787 : 2 ≤ E.Υ := aux_sym_3777
        have h_step_10750 : (2 : ℝ) ≤ U := by show (2 : ℝ) ≤ (E.Υ : ℝ); exact_mod_cast h_step_49787
        have hu : 0 < u * U ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_step_10750 hu.le]
  · rw [pow_zero, one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) h_step_19041
  · rw [F.q₁_eq]; exact (Nat.div_mul_le_self _ _).trans F.aux_le_lem_3957

theorem aux_le_lem_7833 : F.q₁ ≤ E.top := by
  rw [F.q₁_eq]; exact (Nat.div_le_self _ _).trans F.aux_le_lem_3957

end AuxNs6642

section
open AuxNs6642

theorem aux_le_lem_8692 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.auxDef_4623 F.p) - E.S.b F.aux_sym_7479 (E.auxDef_4623 F.p) ≤
        E.S.b F.aux_sym_4298 (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := log_nnreal_le_lem_2 (L := L) κ
  obtain ⟨c2, h2⟩ := AuxNs4475.aux_le_lem_1625 (L := L)
  refine ⟨max (max c1 c2) (k + 2), fun E hE F hM => ?_⟩
  have aux_sym_4735 : E.AuxNs149 c1 := hE.mono (by omega)
  have aux_sym_2947 : E.AuxNs149 c2 := hE.mono (by omega)
  have hy₁ : E.AuxNs2627 F.m F.y F.q₁ := h2 E aux_sym_2947 F.m 0 F.q F.q₁ F.y F.aux_lem_28378 F.aux_lem_17850 F.aux_le_lem_7833
  have hs₁ : E.AuxNs2627 F.m F.s F.q₁ := h2 E aux_sym_2947 F.m 0 F.q F.q₁ F.s F.aux_lem_1448 F.aux_lem_17850 F.aux_le_lem_7833
  obtain ⟨hX, hXs, -⟩ := (aux_sym_3104 (E := F.X) (E' := fun ω k => F.aux_sym_2741 k ω)).1 F.aux_sym_4795
  obtain ⟨h_step_6856, -⟩ := (aux_iff_lem_1763 (E := F.aux_sym_2741)).1 hXs
  have aux_sym_939 : ∀ {a : aux_sym_4209 L} {q : ℕ}, E.AuxNs2627 F.m a q → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩
  have h_step_41736 : ∀ a : aux_sym_4209 L, E.AuxNs2627 F.m a F.q₁ →
      aux_sym_270 E.w.toExt E.sc.T (aux_sym_4518 Finset.univ fun j => E.ℛ.aux_sym_3555 a F.q₁ (F.aux_sym_2741 j)) := by
    intro a ha
    have h_step_1054 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (by linarith [E.aux_sym_5516]) _
    have := (h1 E aux_sym_4735 (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.aux_sym_2741 (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 1) (by simpa using hM) (by simpa using h_step_1054) (fun _ => ha) h_step_6856
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)).1
    simpa [Finset.univ_eq_empty, aux_sym_9833.Field.AuxNs305.AuxNs503.AuxNs5251.MeasureGaloisNs159.finset_eq_zero_lem_10, one_smul] using this
  have hfix : ∀ a : aux_sym_4209 L, E.AuxNs2627 F.m a F.q₁ →
      aux_sym_34 (fun ω j => F.aux_sym_2741 j ω) (aux_sym_4518 Finset.univ fun j => E.ℛ.aux_sym_3555 a F.q₁ (F.aux_sym_2741 j)) := fun a ha =>
    AuxNs205.aux_lem_6628 hXs _ (fun j => E.ℛ.aux_sym_3123 (F.aux_sym_2741 j) (aux_sym_939 ha) ha.2.2.2.2 (h_step_6856 j))
      (fun j => E.ℛ.fix (F.aux_sym_2741 j) (aux_sym_939 ha) ha.2.2.2.2 (h_step_6856 j))
  have hmem : (F.aux_sym_4298, E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X) ∈ auxDef_2511 E.ℛ E.g :=
    ⟨F.m, F.q, inferInstance, F.y, F.aux_sym_5344, F.X, F.fld_1701, F.m_le_n, F.aux_lem_28378.2.2.2.1, F.aux_lem_6712.2.2.2.1, F.adm, hX,
      rfl⟩
  have hap : AuxNs2807 E.w.toAuxStruct6.toExt {F.aux_sym_4298, E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X}
      {F.aux_sym_7479, aux_sym_4518 Finset.univ fun j => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)} := by
    refine AuxNs2966.aux_lem_21799 F.aux_sym_4795 ?_ ?_
    · intro y hy
      rcases hy with rfl | hy
      · exact E.ℛ.fix F.X (aux_sym_939 F.aux_lem_28378) F.adm hX
      · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix F.X (aux_sym_939 F.aux_lem_6712) F.adm hX
    · intro z hz
      rcases hz with rfl | hz
      · exact hfix F.y hy₁
      · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁
  have key : E.S.b F.Y (E.auxDef_4623 F.p) ≤ E.S.b F.aux_sym_4298 (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X)) +
      E.S.b F.aux_sym_7479 (E.auxDef_4623 F.p) + E.A * E.γ :=
    E.indep.sub _ _ hmem _ _ (h_step_41736 F.y hy₁) (h_step_41736 F.s hs₁) hap
  have hγ : (E.A : ℝ) * E.γ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    obtain ⟨-, hZT, h_step_24948⟩ := hE.mono (show k + 1 ≤ max (max c1 c2) (k + 2) by omega)
    have aux_sym_5944 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
    have h_step_14199 : 0 < E.Z := by linarith
    have hβ := E.g.fld_2271
    have h_step_45489 : 1 ≤ E.Z ^ (k + 1) := one_le_pow₀ aux_sym_5944
    have aux_sym_9572 : 1 ≤ E.sc.T := h_step_45489.trans hZT
    have h_step_23329 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := hZT.trans (le_self_pow₀ aux_sym_9572 (by omega))
    have hγ' : E.γ ≤ (E.Z ^ (k + 1))⁻¹ := h_step_24948.trans (inv_anti₀ (pow_pos h_step_14199 _) h_step_23329)
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_step_14199).le
    rw [hA]
    calc E.g.β * E.Z * E.γ ≤ E.g.β * E.Z * (E.Z ^ (k + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hγ' (mul_pos hβ h_step_14199).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [pow_succ]; field_simp
  linarith

end

end aux_sym_10207.AuxNs3964

end
