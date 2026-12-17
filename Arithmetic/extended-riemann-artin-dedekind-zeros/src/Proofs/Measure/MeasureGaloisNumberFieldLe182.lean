module

public import Proofs.Scheme.MeasureSchemeGalois2
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureGaloisNumberFieldEq60

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

theorem aux_le_lem_426 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

theorem finset_sum_le_lem_114 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i ∈ (Finset.univ : Finset ι), A i o) ≤ ∑ i ∈ (Finset.univ : Finset ι), aux_sym_297 (A i) := by
  have e : {o | ∃ i ∈ (Finset.univ : Finset ι), A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by
    ext; simp
  unfold aux_sym_297
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem le_of_zmod_lem_56 {q : ℕ} [NeZero q] {Y : aux_sym_1797 → ZMod q} (hY : AuxNs2909 Y) (M : ℕ) :
    aux_sym_297 (fun o => q ≤ (Y o).val + M) ≤ (M : ℝ) / q := by
  classical
  rw [aux_sym_1069.aux_eq_lem_2616 hY (fun x : ZMod q => q ≤ x.val + M)]
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply div_le_div_of_nonneg_right _ hq.le
  have hc : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ (Finset.Ico (q - M) q).card := by
    apply Finset.card_le_card_of_injOn (fun x : ZMod q => x.val)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at hc
  have hc' : (Finset.univ.filter fun x : ZMod q => q ≤ x.val + M).card ≤ M := hc.trans (by omega)
  convert (Nat.cast_le (α := ℝ)).2 hc'

theorem aux_lem_10319 (F : E.AuxNs1635) {k : ℕ} (hk : k < F.r) (c : E.w.D) :
    AuxNs2909 (fun o => F.X.X k o c) := by
  have hk' : k ≤ F.S.r := by rw [F.r_eq]; exact hk.le
  have h := F.X.aux_lem_18355 k hk'
  have h2 := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 h)
  have h3 := ((aux_iff_lem_1763 (E := fun (i : Fin (F.S.r + 1 - k)) (o : aux_sym_1797) => F.X.X (k + i) o)).1 h2).1
    ⟨0, by omega⟩
  have h5 : AuxNs2909 (F.X.X k) := h3
  exact ((aux_iff_lem_1763 (E := fun (j : E.w.D) (o : aux_sym_1797) => F.X.X k o j)).1 h5).1 c

theorem aux_decl_32 (F : E.AuxNs1635) {k : ℕ} (hk : k < F.r)
    (h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.aux_sym_9065 ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k) :
    aux_sym_297 (fun o => E.w.algHomDef_175 1 (F.X.X' k) o ≠ E.w.algHomDef_175 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.algHomDef_175 1 (F.X.X (k + 1)) o) ≤
      E.sc.τ / 4 := by
  classical
  set M : ℕ := F.S.P * F.S.N (k + 1) with h_step_20107
  have hsub : ∀ o, E.w.algHomDef_175 1 (F.X.X' k) o ≠
      E.w.algHomDef_175 1 (F.X.X k) o + (F.S.P : 𝓞 L) * E.w.algHomDef_175 1 (F.X.X (k + 1)) o →
      ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M := by
    intro o ho
    by_contra hc
    push Not at hc
    apply ho
    have aux_sym_1515 : ∀ c, ((F.X.X' k o c).val : ℤ) =
        ((F.X.X k o c).val : ℤ) + (F.S.P : ℤ) * ((F.X.X (k + 1) o c).val : ℤ) := by
      intro c
      have h1 := hc c (Finset.mem_univ c)
      have h2 : (F.X.X (k + 1) o c).val < F.S.N (k + 1) := ZMod.val_lt _
      have h3 : (F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val < F.S.N k := by
        have : F.S.P * (F.X.X (k + 1) o c).val ≤ M := Nat.mul_le_mul_left _ h2.le
        omega
      have e : F.X.X' k o c =
          (((F.X.X k o c).val + F.S.P * (F.X.X (k + 1) o c).val : ℕ) : ZMod (F.S.N k)) := by
        simp only [aux_sym_141.AuxNs5544.AuxNs4832.X']
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h3]
      push_cast
      ring
    simp only [aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850, aux_sym_1515, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have hN : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  calc aux_sym_297 _ ≤ aux_sym_297 (fun o => ∃ c ∈ (Finset.univ : Finset E.w.D), F.S.N k ≤ (F.X.X k o c).val + M) :=
        aux_le_lem_426 hsub
    _ ≤ ∑ c ∈ (Finset.univ : Finset E.w.D), aux_sym_297 (fun o => F.S.N k ≤ (F.X.X k o c).val + M) :=
        finset_sum_le_lem_114 _
    _ ≤ ∑ _c ∈ (Finset.univ : Finset E.w.D), ((M : ℝ) / F.S.N k) :=
        Finset.sum_le_sum fun c _ => le_of_zmod_lem_56 (aux_lem_10319 F hk c) M
    _ = Fintype.card E.w.D * (M : ℝ) / F.S.N k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
    _ ≤ E.sc.τ / 4 := by
        rw [div_le_div_iff₀ hN (by norm_num)]
        have hM : (M : ℝ) = (F.S.P : ℝ) * F.S.N (k + 1) := by rw [h_step_20107]; push_cast; ring
        rw [hM]
        have hPN : 0 ≤ (F.S.P : ℝ) * F.S.N (k + 1) := by positivity
        rcases Nat.eq_zero_or_pos (Fintype.card E.w.D) with h0 | h0
        · rw [h0] at h4 ⊢
          push_cast at h4 ⊢
          nlinarith
        · have hd : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast h0
          have hc : 1 ≤ E.w.aux_sym_9065 := hd.trans E.w.card_le_lem_138
          have hc3 : 1 ≤ E.w.aux_sym_9065 ^ 3 := one_le_pow₀ hc
          nlinarith [mul_le_mul_of_nonneg_left hc3
            (by positivity : (0 : ℝ) ≤ Fintype.card E.w.D * ((F.S.P : ℝ) * F.S.N (k + 1)))]

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879

end
