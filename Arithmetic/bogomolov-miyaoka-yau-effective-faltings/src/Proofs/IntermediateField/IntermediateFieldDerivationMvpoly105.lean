module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_4157 MvPolynomial Module

private theorem aux_lem_26492 {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (h : auxDef_4018 g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set s := Set.range (P.x ∘ T)
  have hx : ∀ b, IsAlgebraic (IntermediateField.adjoin ℚ s) (P.x b) := fun b => by
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hb
    obtain ⟨H, hH, -, h_step_39941⟩ := halg b
    have hi := ((hind.option_iff_transcendental (P.x b)).2 hb).restrictScalars
      (R := ℤ) (algebraMap ℤ ℚ).injective_int
    exact hH (hi.eq_zero_of_aeval_eq_zero H h_step_39941)
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin ℚ s
  have htop : ∀ a : P.K, a ∈ IntermediateField.adjoin E (Set.range P.x) := by
    intro a
    have h : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (IntermediateField.adjoin E (Set.range P.x)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨b, rfl⟩
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin E _ ⟨b, rfl⟩)
    rw [← IntermediateField.mem_restrictScalars ℚ]
    exact h (by rw [P.intermediate_field_fld_3]; exact IntermediateField.mem_top)
  have hE : Algebra.IsAlgebraic E (IntermediateField.adjoin E (Set.range P.x)) :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic E P.K).2 fun _ ⟨b, hb⟩ => hb ▸ hx b
  exact ⟨fun a => IntermediateField.isAlgebraic_iff.1 (hE.isAlgebraic ⟨a, htop a⟩)⟩

private theorem derivation_eq_lem_29 (h_step_35907 : auxDef_12438) (aux_sym_9549 : AuxNs5957.intermediateFieldDerivationDef_13) {K : Type}
    [Field K] [CharZero K] {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ b : Basis (Fin n) K (Derivation ℚ K K), ∀ i j, b j (t i) = if i = j then 1 else 0 := by
  have ht' := (AuxNs5957.AuxNs373.intermediate_field_iff_lem_6 t).2 ht
  obtain ⟨D, -, hD⟩ := h_step_35907 K ⊥ n t ht'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simpa [AuxNs5957.AuxNs373.sum_eq_lem_245, hD] using congrArg (fun d => d (t i)) hw
  refine ⟨Basis.mk hli fun d _ => ?_, fun i j => by simp [hD, eq_comm]⟩
  have hd : d - ∑ l, d (t l) • D l = 0 := by
    refine aux_sym_9549 K ⊥ K (Fin n) t ht' _ (fun x hx => ?_) fun i => ?_
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ r
    · simp [hD]
  rw [sub_eq_zero.1 hd]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem det_eq_of_derivation_lem_3 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    P.aux_sym_10671 u = { P with aux_sym_1508 := b }.aux_sym_10671 u * (b.toMatrix P.aux_sym_1508).det := by
  rw [Pair.aux_sym_10671, Pair.aux_sym_10671, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_toMatrix_smul_self P.aux_sym_1508 j]
  rw [AuxNs5957.AuxNs373.sum_eq_lem_245, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem aux_lem_17741 : auxDef_12237 := by
  intro h_step_35907 aux_sym_9549 G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hb⟩ := derivation_eq_lem_29 h_step_35907 aux_sym_9549 (aux_lem_26492 hP)
  set c := (b.toMatrix P.aux_sym_1508).det with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← b.det_apply]
    exact (b.isUnit_det P.aux_sym_1508).ne_zero
  have aux_sym_4200 : ∀ t i, AuxNs6103.aux_decl_909 P (𝒞.aux_sym_7565 t) (𝒞.s t) * (f i / c ^ m / P.x (𝒞.aux_sym_7565 t) ^ k) =
      ∑ a, AuxNs6103.aux_decl_909 P (𝒞.aux_sym_7565 t) (𝒞.c t i a) *
        ∏ l, ({ P with aux_sym_1508 := b } : Pair).aux_sym_10671 (𝒞.u t a l) := by
    intro t i
    have h := 𝒞.expand t i
    simp only [det_eq_of_derivation_lem_3 P b, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hc, ← mul_assoc] at h
    rw [div_right_comm, ← mul_div_assoc, h, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => mul_div_cancel_right₀ _ (pow_ne_zero m hc0)
  let 𝒞' : AuxNs6103.aux_sym_280 { P with aux_sym_1508 := b } m k fun i => f i / c ^ m := { 𝒞 with expand := aux_sym_4200 }
  have hq' : ∀ i, q * c ^ m * (f i / c ^ m) = aeval P.x (p i) := fun i => by
    rw [← hq i]
    field_simp
  exact hV g { P with aux_sym_1508 := b } T m k N _ 𝒞' p (q * c ^ m) hb hP h𝒞 hp hq' F y hy

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
