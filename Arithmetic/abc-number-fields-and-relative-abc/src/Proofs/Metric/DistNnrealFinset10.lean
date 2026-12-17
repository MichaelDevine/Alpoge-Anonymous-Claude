import Proofs.General.AuxLemmas296

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs4164
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_lem_11947 : auxDef_3905 := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_step_5812, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r aux_sym_5944 hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y (⌈(a x : ℝ) * S.aux_sym_4694⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.aux_sym_10696) ∧
      ∀ P ∈ S.W, ∀ E, zmodDef_125 ((P : ℕ) ^ n) Z E p →
        dist (A.auxDef_6224 P y) (S.ζ P E (Pi.single x (a x))) ≤
            a x * (S.eL + S.aux_sym_2300 (S.fld_15 + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (aux_sym_5944 x.1).1 (aux_sym_5944 x.1).2 hπ
  choose y aux_sym_10730 ly aux_sym_2073 ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.aux_sym_4644 := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, aux_sym_1053, hY⟩ := card_exists_of_finset_lem d y S.hA (r := r) S.one_le aux_sym_10730
      (fun x => (ly x).aux_sym_224 (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at aux_sym_1053
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) ≤ aux_sym_9582 S z a := by
    rw [Finset.card_univ, aux_sym_9582]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => aux_sym_2073 x
    linarith
  have h_step_33655 := d.aux_sym_3481 hY.fin
  have hM := h_step_5812 S err (aux_sym_9582 S z a) S.η hY.aux_sym_4207 S.fld_2681 fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, aux_sym_1053, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, h_step_52168⟩ := hM
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  have h_step_1806 := h_step_52168 P hP h_step_55255
  have hz := S.aux_sym_9699 P hP
  have aux_sym_1305 : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) aux_sym_1305
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have h_step_12338 : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
      dist (A.auxDef_6224 P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.aux_sym_2300 (S.fld_15 + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.aux_sym_4644 : ℝ) * err P) ≤ S.aux_sym_79 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_step_1806 (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq
      (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have aux_sym_5694 : dist (A.auxDef_6224 P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
          dist (A.auxDef_6224 P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.aux_sym_4644 : ℝ) * err P) := red
  rw [Finset.card_univ] at aux_sym_5694
  calc dist (A.auxDef_6224 P Y) (S.ζ P E a) ≤ _ := aux_sym_5694
    _ ≤ _ := add_le_add h_step_12338 hcs
    _ = _ := by ring

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs4164
