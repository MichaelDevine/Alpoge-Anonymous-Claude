import Proofs.ArtinGalois.EffectiveFormCoreArithmeticNs156
noncomputable section
namespace Arithmetic2.EffectiveForm
open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

namespace PolynomialRingsNs1038

theorem core_arithmetic_le_lem_1290 {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  refine le_trans (b := Nat.pair a' b) ?_ ?_
  · rcases ha.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left b h).le
  · rcases hb.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right a' h).le

theorem convex_measure_le_lem_40 (CoreArithmeticNs2082 : ArtinGaloisStruct430) {r m n N N' : ℕ} {x : ℕ → ℂ} (h : N ≤ N') (hp : MatrixLinearProductsNs r x m n N) :
    MatrixLinearProductsNs r x m n N' := by
  obtain ⟨f, hf, hb⟩ := hp
  exact ⟨f, hf, fun i hi j hj l hl => (hb i hi j hj l hl).imp_right (CoreArithmeticNs2082.mono h)⟩

theorem polynomial_rings_not_lem_20 (core_arithmetic_le_lem_1384 : IsConvexMeasureIffPred20) (CoreArithmeticNs2008 : IsArtinGaloisLtPred78) (IsPrimePropPred36 : WittSubspaceNs28) {E : List SearchProcedure} {r n N : ℕ}
    (H : ∀ (L : Subfield ℂ) (τ : ℂ), CoreArithmeticNs3662.CoreArithmeticValuesNs L τ → ∀ x, Proj E r x → CoreArithmeticNs1740 r x →
      artinGaloisDef_58 L τ (fun i : Fin r => x (2 * i + 1)) ≤ artinGaloisDef_58 L τ fun i : Fin r => x (2 * i)) : ¬IsArtinGaloisExistsPred426 E r n N := by
  rintro ⟨γ, p, -, ⟨t0, matrix_linear_exists_lem_1318⟩, core_arithmetic_eq_lem_7230⟩
  obtain ⟨τ, -, hτ⟩ := core_arithmetic_le_lem_1384.avoid ℕ γ ∅ Set.countable_empty
  have coeff_ne_zero_of_val_lem : p.val (computable_eq_lem_6 τ γ) ≠ 0 := fun h0 => hτ ((core_arithmetic_le_lem_1384.relation γ τ).2 ⟨p, h0, t0, matrix_linear_exists_lem_1318⟩)
  obtain ⟨x, hpx, h_step_hyp_15620, hnx⟩ := core_arithmetic_eq_lem_7230 τ coeff_ne_zero_of_val_lem
  obtain ⟨L, hB, hγ⟩ := IsPrimePropPred36 γ τ hτ
  have e : (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) = γ := funext fun i => rfl
  have h_step_hyp_45944 : IsArtinGaloisExistsPred4 r x n N (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) τ := by
    rw [e]
    exact hnx
  exact absurd (H L τ hB x hpx h_step_hyp_15620) (not_le.2 (CoreArithmeticNs2008 L ℂ τ hB r n N x _ h_step_hyp_15620 h_step_hyp_45944))

end PolynomialRingsNs1038

open PolynomialRingsNs1038 in
theorem polynomial_rings_eq_lem_4782 : IsArtinGaloisEqPred384 := by
  intro T core_arithmetic_le_lem_1384 SL C IsMatrixExistsPred86 CoreArithmeticNs2082 CoreArithmeticNs2008 IsPrimePropPred36 MatrixLinearTypeclass Ei
  let S : (List SearchProcedure × ℕ × ℕ) × ℕ → (ℕ → ℂ) → Prop := fun q x => ¬Proj q.1.1 q.1.2.1 x ∨ ¬CoreArithmeticNs1740 q.1.2.1 x ∨
    MatrixLinearProductsNs q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 ∨
      IsArtinGaloisExistsPred426 q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2
  have pE : Primrec fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have pr : Primrec fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pm : Primrec fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have suppCoeffSumDef_2 : Primrec fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => (Nat.unpair q.2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have matrix_linear_eq_lem_1198 : Primrec fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => (Nat.unpair q.2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have core_arithmetic_eq_lem_15176 : Computable fun p : ((List SearchProcedure × ℕ × ℕ) × ℕ) × ℕ => p.2 := Computable.snd
  have h1 : LinearRecurrenceNs10 fun (q : (List SearchProcedure × ℕ × ℕ) × ℕ) x => Proj q.1.1 q.1.2.1 x :=
    T.val_fld_5320.comp MatrixLinearTypeclass.proj (v := fun p : ((List SearchProcedure × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.1)) (Primrec.pair pE pr).to_comp core_arithmetic_eq_lem_15176
  have h2 : LinearRecurrenceNs10 fun (q : (List SearchProcedure × ℕ × ℕ) × ℕ) x => CoreArithmeticNs1740 q.1.2.1 x :=
    T.val_fld_5320.comp MatrixLinearTypeclass.injSumDef_2 (v := fun p : ((List SearchProcedure × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => q.1.2.1) pr.to_comp core_arithmetic_eq_lem_15176
  have h3 : LinearRecurrenceNs10 fun (q : (List SearchProcedure × ℕ × ℕ) × ℕ) x =>
      MatrixLinearProductsNs q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.val_fld_5320.comp MatrixLinearTypeclass.pos (v := fun p : ((List SearchProcedure × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SearchProcedure × ℕ × ℕ) × ℕ =>
      (q.1.2.1, q.1.2.2, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pr (Primrec.pair pm (Primrec.pair suppCoeffSumDef_2 matrix_linear_eq_lem_1198))).to_comp core_arithmetic_eq_lem_15176
  have h4 : LinearRecurrenceNs10 fun (q : (List SearchProcedure × ℕ × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      IsArtinGaloisExistsPred426 q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.val_fld_5320.comp MatrixLinearTypeclass.prop_fld_1304 (v := fun p : ((List SearchProcedure × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SearchProcedure × ℕ × ℕ) × ℕ =>
      (q.1.1, q.1.2.1, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pE (Primrec.pair pr (Primrec.pair suppCoeffSumDef_2 matrix_linear_eq_lem_1198))).to_comp core_arithmetic_eq_lem_15176
  have hS : LinearRecurrenceNs10 S :=
    T.val_fld_5320.or (C _ _ h1) (T.val_fld_5320.or (C _ _ h2) (T.val_fld_5320.or h3 h4))
  have h_le_hyp_7034 : ∀ a x, ∃ c, S (a, c) x := by
    intro a x
    by_cases hp : Proj a.1 a.2.1 x
    · by_cases hl : CoreArithmeticNs1740 a.2.1 x
      · obtain ⟨n, N, h⟩ := Ei a.1 a.2.1 a.2.2 x hp hl
        refine ⟨Nat.pair n N, Or.inr (Or.inr ?_)⟩
        simp only [Nat.unpair_pair]
        exact h
      · exact ⟨0, Or.inr (Or.inl hl)⟩
    · exact ⟨0, Or.inl hp⟩
  obtain ⟨MatrixLinearNs996, val_fld_4070, h_step_hyp_56494⟩ := IsMatrixExistsPred86 (List SearchProcedure × ℕ × ℕ) S hS h_le_hyp_7034
  let WittSubspaceWeightNs10 : ℕ → ℕ := fun k => ((decode₂ (List SearchProcedure × ℕ × ℕ) k).map MatrixLinearNs996).getD 0
  have hN1 : Computable WittSubspaceWeightNs10 :=
    Computable.option_getD (Computable.option_map Primrec.decode₂.to_comp (val_fld_4070.comp Computable.snd).to₂)
      (Computable.const 0)
  let G : ℕ → ℕ := fun b => Nat.pair b (Nat.pair b b)
  have hG : Computable G :=
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)).to_comp
  let W : ℕ → ℕ := fun b => ∑ i ∈ Finset.range (G b + 1), WittSubspaceWeightNs10 i
  have hW : Computable W := (computable_sum_mem_lem_4 hN1).comp hG
  have hbound : ∀ (E : List SearchProcedure) (r m : ℕ), MatrixLinearNs996 (E, r, m) ≤ W (encode E + r + m) := by
    intro E r m
    have hk : encode (E, r, m) ≤ G (encode E + r + m) := by
      simp only [Encodable.encode_prod_val, Encodable.encode_nat, G]
      exact core_arithmetic_le_lem_1290 (by omega) (core_arithmetic_le_lem_1290 (by omega) (by omega))
    have h1 : WittSubspaceWeightNs10 (encode (E, r, m)) = MatrixLinearNs996 (E, r, m) := by
      show ((decode₂ (List SearchProcedure × ℕ × ℕ) (encode (E, r, m))).map MatrixLinearNs996).getD 0 = MatrixLinearNs996 (E, r, m)
      rw [Encodable.encodek₂]
      rfl
    rw [← h1]
    exact Finset.single_le_sum (f := WittSubspaceWeightNs10) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨W, ArtinGaloisNs2378.polynomial_rings_le_of_computable_lem hW, fun E r m H x hp hl => ?_⟩
  obtain ⟨c, hc, hs⟩ := h_step_hyp_56494 (E, r, m) x
  rcases hs with h | h | h | h
  · exact absurd hp h
  · exact absurd hl h
  · exact ⟨(Nat.unpair c).1, convex_measure_le_lem_40 CoreArithmeticNs2082 ((Nat.unpair_right_le c).trans (hc.trans (hbound E r m))) h⟩
  · exact absurd h (polynomial_rings_not_lem_20 core_arithmetic_le_lem_1384 CoreArithmeticNs2008 IsPrimePropPred36 H)

end Arithmetic2.EffectiveForm
