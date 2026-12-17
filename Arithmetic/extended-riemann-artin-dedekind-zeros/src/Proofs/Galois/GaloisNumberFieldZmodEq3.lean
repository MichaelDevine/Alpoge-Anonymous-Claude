module
public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldNnrealLe2
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasurableMeasureIntegrable86
public import Proofs.Measure.MeasureTendstoNhdsEqZero2
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4356

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_13705 (E : AuxNs3964 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (aux_sym_7739 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q)
    (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') (aux_sym_6518 : ℕ) (hF : E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894) (Θ : ι → aux_sym_4209 L) (s : ℝ)
    (h_step_23016 : ∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) (hs : 0 ≤ s) :
    aux_sym_6129 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) (E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894) = s * E.logCardDef_10 κ q := by
  have hU := (aux_sym_10207.AuxNs4135.aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF).1
  obtain ⟨hm1, h_step_38147, -, -, -, -, -, -, h_step_47823, -, -, -⟩ := hF
  set T : aux_sym_1797 → ι → aux_sym_8728 E.w.D q' := fun o b => aux_sym_7894 b o with h_step_53689
  set T' : aux_sym_1797 → κ → aux_sym_8728 E.w.D q := fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o with h_step_24242
  have hUp : AuxNs2909 (aux_sym_352 T T') := hU
  have hUT : AuxNs2909 T := AuxNs2909.aux_decl_90 hUp
  have hUT' : AuxNs2909 T' := AuxNs2909.snd hUp
  have h_step_35108 : ∀ b, AuxNs2909 (aux_sym_7894 b) := fun b => AuxNs2909.aux_sym_62 hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_step_38147.trans E.aux_sym_10437
  have h_step_32598 : ∀ b, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h_step_23016 b⟩
  have h_step_40475 : ∀ b, aux_sym_34 T (E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) := by
    intro b g hg
    refine E.ℛ.fix (aux_sym_7894 b) (h_step_32598 b) h_step_47823 (h_step_35108 b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have h_step_2057 : aux_sym_34 T (aux_sym_4518 Finset.univ fun b => E.A • E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) :=
    (aux_lem_5172 T).1.aux_sym_4518 fun b _ => (aux_lem_5172 T).1.smul _ _ (h_step_40475 b)
  have hloc : Loc T' := hUT'.1
  have h_step_44322 : aux_sym_34 T' (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := aux_sym_9660 hloc
  have hN : AuxNs3846 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := aux_lem_13361 hloc
  haveI := E.w.toExt.aux_lem_6289
  have h0 : aux_sym_6129 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) (aux_sym_4518 Finset.univ fun b => E.A • E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) = 0 :=
    aux_eq_zero_lem_338 (AuxNs2909.aux_lem_150 hUp).symm hN h_step_44322 h_step_2057
  have hn : aux_sym_2804 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ^ 2 = E.logCardDef_10 κ q := by
    rw [show E.auxDef_12045 aux_sym_7739 X aux_sym_7894 = aux_sym_9505 E.w.W T' from rfl, log_card_eq_lem_20 E T' hUT', logCardDef_10, Fintype.card_fun,
      Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hu : E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894 =
      s.toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894 ⊞₂ aux_sym_4518 Finset.univ (fun b => E.A • E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) := by
    rw [finsetDef_364, aux_sym_7494]
  rw [hu, aux_sym_4249.aux_sym_1256.AuxNs1266.eq_of_nnreal_lem_460, h0, hn, Real.coe_toNNReal _ hs, add_zero]

theorem aux_decl_171 (hH : AuxNs305.expNnrealDef_4 L) : ∀ aux_sym_6518 k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (r : ℕ) (Θ : ι → aux_sym_4209 L) (s : ℝ), (∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) → (∀ b, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AuxNs421 m r q → E.AuxNs421 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → AuxNs2220 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → aux_sym_7739 k = aux_sym_7739 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      s * E.logCardDef_10 κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) (E.S.aux_sym_344 (E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894)) := by

  intro aux_sym_6518 k
  refine ⟨0, 0, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF r Θ s h_step_23016 h_step_29834 hS hS' hr hΘ hsA hβ f hf hd
  have hb := (E.S.aux_sym_195.dist_eq_zero_lem_4 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) (E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894)).1
  have hloc : Loc (fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) :=
    (aux_sym_10207.AuxNs4135.aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF).1.1.comp Prod.snd
  have hN : AuxNs3846 (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := aux_lem_13361 hloc
  have hm := aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206.GaloisNumberFieldNs45.aux_eq_zero_lem_826 E.w.toExt hN
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  rw [aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206.GaloisNumberFieldNs45.aux_eq_lem_1889 E.w.toExt hm,
    aux_eq_lem_13705 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF Θ s h_step_23016 (by linarith)] at hb
  have hz : (0 : ℝ) < E.Z := by linarith [E.aux_sym_5516]
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  linarith

end aux_sym_10207.AuxNs4356

end
