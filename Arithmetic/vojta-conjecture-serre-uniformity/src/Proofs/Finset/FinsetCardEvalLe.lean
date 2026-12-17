import Proofs.Measure.MeasureMvpolyTrace
import Proofs.Measure.MeasureFilterNnrealEq

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_87 aux_sym_384 aux_sym_10383)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877 aux_sym_325)

section Images
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem aux_le_lem_3677 (f : M.toAuxStruct26.subalgebraDef_25) (B C : M.Sub Unit) :
    B.linearMapDef_4 f ⊓ C ≤ (B ⊓ Sub.linearMapComapDef_2 f C).linearMapDef_4 f := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, ⟨hx, hy⟩, rfl⟩

private theorem aux_le_lem_4533 (f : M.toAuxStruct26.subalgebraDef_25) (B C : M.Sub Unit) :
    aux_sym_6360 B - aux_sym_6360 (B ⊓ Sub.linearMapComapDef_2 f C) ≤ AuxStruct315.rel (B.linearMapDef_4 f) C := by
  have aux_sym_5181 : B ⊓ Sub.linearMapComapDef_2 f C ⊓ Sub.linearMapComapDef_2 f ⊥ = B ⊓ Sub.linearMapComapDef_2 f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((Sub.aux_lem_23800 f).monotone_u bot_le)]
  have hB := aux_eq_lem_3533 f B
  have hU := aux_eq_lem_3533 f (B ⊓ Sub.linearMapComapDef_2 f C)
  have h_step_5657 := aux_sym_4351.monotone (aux_le_lem_3677 f B C)
  rw [aux_sym_5181] at hU
  rw [AuxStruct315.rel, aux_eq_lem_4150, aux_eq_lem_4150]
  linarith

end Images

theorem aux_lem_10859 : AuxNs3336 := by
  intro scale _ len aux_sym_3399 res aux_sym_3679 word kernel aux_sym_1057 p _ ι _ _ dep n a e σ S z T x K hT hx hK h_step_35436
  set P := aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ
  obtain ⟨hΔ, hN, heN, h_step_6970, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (aux_sym_384 dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.aux_sym_10411
  have aux_sym_6804 : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have h_step_13057 : 3 * (Fintype.card (aux_sym_384 dep) : ℝ) ≤ 2 * Fintype.card (aux_sym_384 dep) * P.Δ := by nlinarith
  have h_step_17776 : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (aux_sym_384 dep → ℕ) :=
    {t | ∀ β, P.Δ + 3 ≤ auxDef_8919 p t β ∧ auxDef_8919 p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.aux_decl_200
  set U := Z.G.aux_sym_60 H ⊓ Sub.linearMapComapDef_2 f C
  have hsum : ∀ t ∈ H, ∑ β, auxDef_8919 p t β ≤ Fintype.card (aux_sym_384 dep) * (2 * P.Δ + 3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (auxDef_8919 p t) (2 * P.Δ + 3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.toAuxStruct160 ⌈P.N⌉₊
  have aux_sym_8976 : U ≤ Z.G.aux_sym_60 {t | sumDef_110 p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (Z.G.aux_le_lem_365 fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, sumDef_110, Pi.one_apply, one_mul]
      linarith)
  have h_step_12634 := aux_sym_1057 p ι dep n a e σ S ρ z K U hK h_step_35436 aux_sym_8976 ((Sub.aux_lem_23800 f _ _).2 inf_le_right)
  have h_step_54498 := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => h_step_12634 _ (by
      rw [AuxNs4096.AuxNs5507.AuxNs3110.sum_eq_lem_698]
      have := hsum t ht
      change ∑ β, auxDef_8919 p t β < _
      linarith)
  have aux_sym_903 : expCardProdDef dep n a e - 3 / 2 * (Fintype.card (aux_sym_384 dep) : ℝ) / σ ≤
      aux_sym_6360 (Z.G.aux_sym_60 H) - aux_sym_6360 (Z.G.aux_sym_60 H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  have h_step_5657 : (Z.G.aux_sym_60 H).linearMapDef_4 f ≤ Z.L.lift (aux_sym_2394 S.X.toAuxStruct92 P (.t z T x)) := by
    refine le_trans ?_ (aux_sym_3679 p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (AuxNs6302.aux_le_lem_3456 f (Z.G.aux_le_lem_365 fun t ht _ => ?_))
    have hcard : ((aux_sym_325 dep T).card : ℝ) ≤ Fintype.card (aux_sym_384 dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (aux_sym_325 dep T)
      (fun β => auxDef_8919 p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have h_step_14239 : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx aux_sym_6804.le
    have : ((aux_sym_325 dep T).card : ℝ) * (P.Δ + 9) ≤
        Fintype.card (aux_sym_384 dep) * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ aux_sym_325 dep T, (auxDef_8919 p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  obtain ⟨hK0, h_step_9791, -⟩ := aux_sym_3399 p ι dep n a e σ S
  obtain ⟨⟨h_step_22432, hKM⟩, -, h_step_33896⟩ := word p ι dep n a e σ S K hK
  have h_step_11394 : aux_sym_2394 S.X.toAuxStruct92 P (.t z T x) ≤ S.X.M P := sup_le inf_le_left h_step_9791
  have hlift := (len p (aux_sym_384 dep) _ S.Ω Z.N _ _ _ S.X.toAuxStruct92 P Z.G _ Z.L _ _ h_step_11394).1
    (hK0.trans le_sup_right) (hK0.trans h_step_22432) hKM
  have hrel : aux_sym_6360 (Z.G.aux_sym_60 H) - aux_sym_6360 U ≤ AuxStruct315.rel ((Z.G.aux_sym_60 H).linearMapDef_4 f) C :=
    aux_le_lem_4533 f (Z.G.aux_sym_60 H) C
  have h_step_43213 : AuxStruct315.rel (Z.L.lift (K.eval (aux_sym_2394 S.X.toAuxStruct92 P))) C ≤
      (aux_decl_877 K : ℝ) * (5 * (Fintype.card (aux_sym_384 dep) : ℝ) / σ) := h_step_33896
  have hmono := AuxStruct315.aux_le_lem_5168 h_step_5657 C
  have h_step_35581 := AuxStruct315.aux_le_lem_7259 (Z.L.lift (aux_sym_2394 S.X.toAuxStruct92 P (.t z T x)))
    (Z.L.lift (K.eval (aux_sym_2394 S.X.toAuxStruct92 P))) C
  have habs : -(1 / (4 * σ)) ≤
      AuxStruct315.rel (aux_sym_2394 S.X.toAuxStruct92 P (.t z T x)) (K.eval (aux_sym_2394 S.X.toAuxStruct92 P)) -
      AuxStruct315.rel (Z.L.lift (aux_sym_2394 S.X.toAuxStruct92 P (.t z T x)))
        (Z.L.lift (K.eval (aux_sym_2394 S.X.toAuxStruct92 P))) :=
    (abs_le.1 hlift.1).1
  have h_step_1806 : 3 / 2 * (Fintype.card (aux_sym_384 dep) : ℝ) / σ + 1 / (4 * σ) ≤
      5 * Fintype.card (aux_sym_384 dep) / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((aux_decl_877 K : ℝ) + 1) * (5 * (Fintype.card (aux_sym_384 dep) : ℝ) / σ) =
      (aux_decl_877 K : ℝ) * (5 * Fintype.card (aux_sym_384 dep) / σ) + 5 * Fintype.card (aux_sym_384 dep) / σ := by ring
  linarith

end aux_sym_5167.AuxNs6095
