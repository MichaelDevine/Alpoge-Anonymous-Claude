module
public import Proofs.Measure.MeasureGaloisNumberField335
public import Proofs.Ideal.IdealRingHomZmodLt
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Metric.ZmodDistLog12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs115
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

theorem aux_eq_lem_1790 {K : Type} [Field K] (W : AuxStruct53 K) {Γ Δ Δ' : Type} (Y : aux_sym_1797 → Γ) {f : Γ → Δ}
    {g : Γ → Δ'} (h : Setoid.ker f = Setoid.ker g) :
    aux_sym_9505 W (fun o => f (Y o)) = aux_sym_9505 W (fun o => g (Y o)) := by
  apply aux_eq_lem_12077
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mpr he
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mp he

variable (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) {X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753}

theorem aux_eq_lem_5353 (α : κ) : aux_sym_3147 α = w.m0 * D.M α * D.v₁ := by
  rw [D.fld_1219 α]
  simp only [aux_sym_7425.M, aux_sym_7425.N₀]
  ring

theorem aux_ne_zero_lem_348 (α : κ) : w.m0 ≠ 0 ∧ D.M α ≠ 0 ∧ D.v₁ ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : aux_sym_3147 α ≠ 0 := NeZero.ne _
  have h2 : aux_sym_9753 ≠ 0 := NeZero.ne _
  rw [aux_eq_lem_5353 D α] at h1
  rw [D.fld_713 α] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h2; simp [h]

open Classical in
theorem ideal_finset_eq_lem_2 (hX : AuxNs2909 fun o i => X i o) {p : aux_sym_360 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    aux_sym_4518 Finset.univ (fun i : κ × Fin D.N => (D.aux_sym_4639 i.1 p).toNNReal • aux_sym_9505 w.W (fun o =>
      (Ideal.Quotient.mk (D.aux_sym_7517 p) (w.algHomDef_175 1 (fun o => zmodDef_18 (aux_sym_3147 i.1) (X i o)) o),
        auxDef_12181 (D.Ω i.1) (zmodDef_18 (aux_sym_3147 i.1) (X i o)), auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)))) = D.auxDef_9225 X p := by
  haveI : NeZero w.m0 := ⟨w.fld_2853.fld_2322.ne'⟩
  have h_step_36681 := aux_iff_lem_1763.1 hX
  have h_step_55675 : ∀ i : κ × Fin D.N, auxDef_10189 (D.auxDef_7190 X i) (X i) := by
    intro i ω ω' h
    simp only [aux_sym_7425.auxDef_7190, aux_sym_7425.auxDef_673, aux_sym_7425.auxDef_2719, AuxNs1686.algHomDef_175, h]
  unfold aux_sym_7425.auxDef_9225
  by_cases hPs : p ∈ D.Ps
  · rw [if_pos hPs]
    unfold aux_sym_4646
    refine congrArg (aux_sym_4518 Finset.univ) (funext fun i => ?_)
    beta_reduce
    haveI : NeZero (D.M i.1) := ⟨(aux_ne_zero_lem_348 D i.1).2.1⟩
    haveI : NeZero D.v₁ := ⟨(aux_ne_zero_lem_348 D i.1).2.2.1⟩
    haveI : NeZero (D.v' i.1) := ⟨(aux_ne_zero_lem_348 D i.1).2.2.2⟩
    have h_step_2048 : D.aux_sym_4639 i.1 p = D.s i.1 p := by simp only [aux_sym_7425.aux_sym_4639, if_pos hPs]
    rw [h_step_2048]
    congr 1
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h0
      rw [CharP.cast_eq_zero_iff (aux_sym_7243 p.1.P) (p.1.P : ℕ)] at h0
      have hlt : (w.m0 : ℝ) < ((p.1.P : ℕ) : ℝ) := lt_of_le_of_lt w.fld_2853.fld_754 (D.fld_2683 p hPs).2.1
      have hlt' : w.m0 < (p.1.P : ℕ) := by exact_mod_cast hlt
      exact absurd (Nat.le_of_dvd w.fld_2853.fld_2322 h0) (not_le.mpr hlt')
    have hn : D.aux_sym_7517 p = RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      simp only [aux_sym_7425.aux_sym_7517, if_pos hPs]
    exact aux_eq_lem_1790 w.W (X i)
      (of_ideal_ring_hom_lem_12 (aux_eq_lem_5353 D i.1) (D.fld_713 i.1) (w.aux_decl_33 1) p.1.ι hι hn)
  · have hP2 : p ∈ D.P₂ := by
      rcases Finset.mem_union.1 hp with h | h
      · exact absurd h hPs
      · exact h
    rw [if_neg hPs]
    have hI : AuxNs2970 (D.auxDef_7190 X) := aux_sym_9833.AuxNs2970.aux_lem_11121 h_step_36681.2 h_step_55675
    have hL : ∀ i, Loc (D.auxDef_7190 X i) := fun i => Loc.aux_decl_1006 (h_step_36681.1 i).1 (h_step_55675 i)
    calc _ = aux_sym_4646 w.W (D.auxDef_7190 X) (D.a₂.toNNReal • 1) := by
          unfold aux_sym_4646
          refine congrArg (aux_sym_4518 Finset.univ) (funext fun i => ?_)
          haveI : NeZero (D.M i.1) := ⟨(aux_ne_zero_lem_348 D i.1).2.1⟩
          haveI : NeZero D.v₁ := ⟨(aux_ne_zero_lem_348 D i.1).2.2.1⟩
          haveI : NeZero (D.v' i.1) := ⟨(aux_ne_zero_lem_348 D i.1).2.2.2⟩
          have h_step_2048 : D.aux_sym_4639 i.1 p = D.a₂ := by simp only [aux_sym_7425.aux_sym_4639, if_neg hPs, if_pos hP2]
          rw [h_step_2048, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          congr 1
          have hn : D.aux_sym_7517 p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
            simp only [aux_sym_7425.aux_sym_7517, if_neg hPs]
          exact aux_eq_lem_1790 w.W (X i)
            (of_ideal_lem_48 (aux_eq_lem_5353 D i.1) (D.fld_713 i.1) (w.aux_decl_33 1) ⟨D.u i.1, rfl⟩ hn)
      _ = D.a₂.toNNReal • aux_sym_4646 w.W (D.auxDef_7190 X) 1 := eq_of_nnreal_lem_318 w.W _ _
      _ = D.a₂.toNNReal • D.aux_sym_3981 X := by
          rw [aux_eq_lem_4154 w.W hI hL]
          rfl

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs115
