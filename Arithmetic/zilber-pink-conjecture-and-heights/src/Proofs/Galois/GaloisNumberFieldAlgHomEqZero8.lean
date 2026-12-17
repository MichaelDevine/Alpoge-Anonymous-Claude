module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Metric.ZmodDistExpNeZero4
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureRingHomZmodEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs1686

theorem alg_hom_zmod_eq_zero_of_nnreal_lem (w : AuxNs1686 L) (sc : AuxStruct286) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, AuxNs5949 sc.n (a i)) {V : ν → aux_sym_1797 → 𝓞 L} {x : w.W.M.F}
    (hx : w.AuxNs6522 sc a V x) {aux_sym_998 : ℝ} (h_step_5902 : 0 ≤ aux_sym_998) :
    (aux_sym_998.toNNReal • x).aux_sym_181 = 0 ∧ w.aux_sym_49 (aux_sym_998.toNNReal • x) (aux_sym_998 * sc.G) (aux_sym_998 * sc.G) (aux_sym_998 * sc.e) ∧
      sc.ω.AuxNs6603 (1 / 10) fun P =>
        ∀ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.algHomZmodDef_5 P sc.n sc.τ E V →
          dist (w.aux_sym_27 P (aux_sym_998.toNNReal • x))
            (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n ((aux_sym_998.toNNReal • a) i) (E i)) ≤ aux_sym_998 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨h_step_47938, ⟨y, hy, hdy⟩, h_step_50292⟩ := hx
  have hc : ((aux_sym_998.toNNReal : ℝ)) = aux_sym_998 := Real.coe_toNNReal _ h_step_5902
  refine ⟨?_, ⟨aux_sym_998.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [aux_sym_6440.aux_sym_1080, h_step_47938, mul_zero]
  · have h := hy.smul aux_sym_998.toNNReal
    rwa [hc] at h
  · rw [aux_sym_10020.dist_eq_of_nnreal_lem, hc]
    exact mul_le_mul_of_nonneg_left hdy h_step_5902
  · unfold AuxNs26.AuxNs6603 at h_step_50292 ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h_step_50292
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP.1
    have hU : AuxNs2909 fun o i => E i o := by convert hE.1
    have hm := aux_sym_9833.AuxNs1686.eq_of_nnreal_lem_142 w.aux_sym_345 P h7 ha aux_sym_998.toNNReal hU
    have key : dist (w.aux_sym_27 P (aux_sym_998.toNNReal • x)) (aux_sym_9833.AuxNs1686.aux_decl_413 w.aux_sym_345 P sc.n (aux_sym_998.toNNReal • a) E) ≤ aux_sym_998 * sc.e := by
      rw [hm, AuxNs1686.aux_sym_925]
      refine (aux_sym_10020.dist_eq_of_nnreal_lem _ _ _).le.trans ?_
      rw [hc]
      exact mul_le_mul_of_nonneg_left (hQ E hE) h_step_5902
    exact key

theorem alg_hom_zmod_mem_lem {w : AuxNs1686 L} {c : ℕ} (hc : 2 ≤ c) {sc : AuxStruct286} {g : aux_sym_6503} (h_step_4520 : w.AuxNs3444 c sc g)
    (hω : w.AuxStruct101 sc.ω) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
    {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n (sc.τ / 4) E aux_sym_7877.V := by
  classical
  rcases aux_sym_7877 with ⟨j, τS, hcard, a, hst, hon, hle, aux_sym_998, h_step_15998, h_step_37753, hint, aux_sym_3898, h_step_28995, X, T₀, T₁, hc₀, hc₁,
    h_step_1663, U, h_step_4437, hU₀, hU₁, hQb, aux_sym_3530, hN⟩
  have h_step_19525 := hN.1
  intro P hP
  have h_step_32314 : P ∈ w.aux_sym_5458 := hω hP
  obtain ⟨E, h_step_50981, h_step_42209⟩ := aux_sym_3530 P hP
  have h_step_17289 : AuxNs2909 (aux_sym_352 X (aux_sym_352 T₀ T₁)) := h_step_1663
  have aux_sym_5944 : Loc (aux_sym_352 T₀ T₁) := (AuxNs2909.snd h_step_17289).1
  have hX : AuxNs2909 X := AuxNs2909.aux_decl_90 h_step_17289
  have hXZ : Indep X (aux_sym_352 T₀ T₁) := AuxNs2909.aux_lem_150 h_step_17289
  have hV : ∀ i : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L),
      auxDef_10189 (fun o => w.aux_sym_3555 P sc.n (i.2 • w.algHomDef_175 1 (U i.1) o)) (aux_sym_352 T₀ T₁) := by
    rintro ⟨γ, τ'⟩ o o' h
    obtain ⟨h0, h1⟩ : T₀ o = T₀ o' ∧ T₁ o = T₁ o' := Prod.ext_iff.mp h
    rcases γ with a | b
    · show w.aux_sym_3555 P sc.n (τ' • aux_sym_1850 (w.aux_decl_33 1) (U (.inl a) o)) = w.aux_sym_3555 P sc.n (τ' • aux_sym_1850 (w.aux_decl_33 1) (U (.inl a) o'))
      rw [hU₀ a o o' h0]
    · show w.aux_sym_3555 P sc.n (τ' • aux_sym_1850 (w.aux_decl_33 1) (U (.inr b) o)) = w.aux_sym_3555 P sc.n (τ' • aux_sym_1850 (w.aux_decl_33 1) (U (.inr b) o'))
      rw [hU₁ b o o' h1]
  have h_step_40334 := h_step_4520.1
  obtain ⟨⟨-, h_step_37521⟩, -, -, h_step_49283, -⟩ := h_step_40334
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_13241 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_15323 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_10953 : (1 : ℝ) ≤ g.β := by linarith
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_46761 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_step_45884 (by omega)
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_43370 _
  have h_step_10981 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (P.2.one_lt).le
    exact one_le_pow₀ this
  obtain ⟨hQ, h_step_42729⟩ := hQb (.inr j)
  have h_step_17208 : (0 : ℝ) ≤ (aux_sym_4014 (.inr j) : ℝ) := by positivity
  have h_step_17581 : (aux_sym_4014 (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_step_17208 h_step_13241) h_step_19525
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ aux_sym_4014 (.inr j) := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ aux_sym_4014 (.inr j) := hQ
  have h_step_36626 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ h_step_45884
        _ ≤ aux_sym_4014 (.inr j) := hPQ
        _ ≤ N := h_step_17581
    exact_mod_cast this
  obtain ⟨E', h_step_44198, h_step_10254, h_step_23858⟩ := zmod_card_le_of_ring_hom_lem aux_sym_5944 hm (w.aux_decl_33 1)
    (fun τ' : L ≃ₐ[ℚ] L => (w.ring_hom_zmod_fld P h_step_32314 sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
    (w.alg_hom_bijective_lem h_step_32314 sc.n) hX hXZ hV (by convert h_step_50981)
  have hQe : Real.exp 1 ≤ (aux_sym_4014 (.inr j) : ℝ) := by
    have h_step_9279 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc Real.exp 1 ≤ 3 := h_step_9279
      _ ≤ sc.T := by linarith
      _ ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_step_10953
      _ ≤ (g.β * sc.T) ^ c := h_step_46761
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := le_mul_of_one_le_left h_step_36626 h_step_10981
      _ ≤ aux_sym_4014 (.inr j) := hPQ
  have h_step_28299 : (1 : ℝ) ≤ Real.log (aux_sym_4014 (.inr j)) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
    exact hQe
  have aux_sym_6653 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    calc (Fintype.card w.D : ℝ) = (Fintype.card w.D : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (aux_sym_4014 (.inr j)) := mul_le_mul_of_nonneg_left h_step_28299 aux_sym_6653
      _ ≤ sc.T := h_step_42729
  have h_step_7190 : (0 : ℝ) < N := by
    have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact this
  have h_step_49034 : (0 : ℝ) < g.β := g.fld_2271
  have h_step_51406 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have h4 : 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n) ≤ N := by
    have hk : 4 * g.β * sc.T ≤ (g.β * sc.T) ^ c * sc.T ^ c := by
      calc 4 * g.β * sc.T = (g.β * sc.T) * 4 := by ring
        _ ≤ (g.β * sc.T) ^ c * sc.T ^ c := mul_le_mul h_step_46761 (by linarith) (by norm_num) h_step_36626
    calc 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)
        ≤ 4 * g.β * (sc.T * ((P : ℕ) : ℝ) ^ sc.n) := by gcongr
      _ = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β * sc.T) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * ((g.β * sc.T) ^ c * sc.T ^ c) := by gcongr
      _ = (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) * sc.T ^ c := by ring
      _ ≤ (aux_sym_4014 (.inr j) : ℝ) * sc.T ^ c := by gcongr
      _ ≤ N := h_step_19525
  have h_step_1806 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / N ≤ sc.τ / 4 := by
    push_cast
    rw [div_le_iff₀ h_step_7190]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) =
        (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n
        = g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by positivity) (mul_nonneg aux_sym_6653 h_step_51406))
          (by linarith [sc.aux_sym_3445])
  let idx : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) :=
    fun i => i.1.elim (Sum.inr i.2) fun γ => Sum.inl (γ, i.2)
  have hidx : Function.Bijective idx := by
    refine ⟨?_, ?_⟩
    · let inv : ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) :=
        fun k => k.elim (fun i => (some i.1, i.2)) fun τ => (none, τ)
      have hinv : Function.LeftInverse inv idx := by
        rintro ⟨_ | γ, τ⟩ <;> rfl
      exact hinv.injective
    · rintro (⟨γ, τ⟩ | τ)
      · exact ⟨(some γ, τ), rfl⟩
      · exact ⟨(none, τ), rfl⟩
  have hrd : ∀ z : 𝓞 L, w.aux_sym_3555 P sc.n z = w.ring_hom_zmod_fld P h_step_32314 sc.n z := by
    intro z
    unfold AuxNs1686.aux_sym_3555
    rw [dif_pos h_step_32314]
    rfl
  refine ⟨fun i => E' (idx i), ?_, ?_⟩
  · have := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_44198
      (Equiv.arrowCongr (Equiv.ofBijective idx hidx).symm (Equiv.refl _))
    convert this using 1
    all_goals first
      | (funext o; funext i; rfl)
      | rfl
      | exact Subsingleton.elim _ _
      | (funext o; rfl)
  · rintro (_ | γ) τ'
    · refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun o ho => ⟨τ', ?_⟩) (h_step_23858.trans h_step_1806)
      intro hc'
      apply ho
      show E' (Sum.inr τ') o = w.aux_sym_3555 P sc.n (τ' • aux_sym_1850 (w.aux_decl_33 1) (X o))
      rw [hc', hrd]
      rfl
    · exact (h_step_10254 (γ, τ')).trans (h_step_42209 γ τ')

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
