module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldEq111
public import Proofs.Galois.GaloisNumberFieldNnrealLe6
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Galois.GaloisNumberFieldZmodEqZero
public import Proofs.Galois.GaloisNumberFieldNnrealLe2
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4135.AuxNs4320.AuxNs3976

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finset_le_lem_12 : ∀ aux_sym_6518 k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (r : ℕ) (Θ : ι → aux_sym_4209 L) (s : ℝ), (∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) → (∀ b, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AuxNs421 m r q → E.AuxNs421 m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁))) (E.S.aux_sym_27 (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
               (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894)) ≤ (E.Z ^ k)⁻¹ := by
  intro aux_sym_6518 k
  obtain ⟨k', c₁, h₁⟩ := AuxNs3964.card_le_lem_402 (L := L) (aux_sym_6518 + 2) k
  obtain ⟨c₂, h₂⟩ := AuxNs4135.aux_le_lem_918 (L := L) aux_sym_6518
  obtain ⟨c₃, h₃⟩ := AuxNs3964.log_nnreal_le_lem_2 (L := L) aux_sym_6518
  obtain ⟨c₄, h₄⟩ := AuxNs4320.aux_sym_16 (L := L) aux_sym_6518
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF r Θ s h_step_23016 h_step_51779 hS hS' hr hsA _ k₁
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_step_27359 : E.AuxNs149 c₄ := hE.mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_step_11800 := AuxNs4135.aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF
  obtain ⟨Ê, h_step_25031, h_step_7024⟩ := h₂ E h_step_26162 aux_sym_7739 m q q' X aux_sym_7894 hF r hS' k₁
  obtain ⟨hm1, h_step_38147, hU, hι, -, h_step_16007, -, h_step_37499, h_step_50795, -, -, -⟩ := id hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_step_38147.trans E.aux_sym_10437
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_10953 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) E.aux_sym_7415.1.2.2.2.1
  have h_step_37854 : (0 : ℝ) < (E.A : ℝ) := by
    rw [AuxNs3964.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) h_step_1054.le)]
    exact mul_pos (by linarith) h_step_1054
  have h_step_16128 : E.AuxNs2627 m (Θ (aux_sym_7739 k₁)) q := ⟨hm1, hmn, h_step_38147, h_step_23016 _, h_step_37499⟩
  have h_step_26529 : ∀ b, E.AuxNs2627 m (Θ b) q' := fun b => ⟨hm1, hmn, h_step_38147, h_step_23016 b, h_step_50795⟩
  have h_step_986 : ∀ b, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h_step_23016 b⟩
  have h_step_19888 := h₄ E h_step_27359 aux_sym_7739 m q q' X aux_sym_7894 hF Θ s h_step_23016 hsA (Θ (aux_sym_7739 k₁)) k₁ h_step_16128
  have hUX : AuxNs2909 (fun o k => X k o) :=
    aux_sym_1069.aux_sym_9113 (E := fun o k => X k o) (E' := fun o b => aux_sym_7894 b o) hU
  have h_step_19658 : AuxNs2909 (fun o b => aux_sym_7894 b o) :=
    aux_sym_1069.aux_sym_10511 (E := fun o k => X k o) (E' := fun o b => aux_sym_7894 b o) hU
  have h_step_6856 : AuxNs2909 (X k₁) := (aux_iff_lem_1763.mp hUX).1 k₁
  obtain ⟨h_step_42629, h_step_7938⟩ := (aux_iff_lem_1763 (E := fun b => aux_sym_7894 b)).1 h_step_19658
  have h_step_43301 : AuxNs2909 (fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) :=
    aux_sym_1069.aux_sym_10511 (E := fun o b => aux_sym_7894 b o) (E' := fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) h_step_11800.1
  set V : aux_sym_1797 → (κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ aux_sym_7739 k₁} → aux_sym_8728 E.w.D q') :=
    fun o => ((fun k' => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k' o), fun b => aux_sym_7894 b.1 o) with h_step_49860
  let aux_sym_1384 : aux_sym_8728 E.w.D q ≃ (Unit → aux_sym_8728 E.w.D q) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  have aux_sym_5952 : AuxNs2909 (fun o (_ : Unit) => X k₁ o) := aux_sym_1069.aux_lem_17925 h_step_6856 aux_sym_1384
  let h_step_25789 : aux_sym_8728 E.w.D (E.P ^ r) × ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ aux_sym_7739 k₁} → aux_sym_8728 E.w.D q')) ≃
      (Unit → aux_sym_8728 E.w.D (E.P ^ r)) × ((κ → aux_sym_8728 E.w.D q) × ({b : ι // b ≠ aux_sym_7739 k₁} → aux_sym_8728 E.w.D q')) :=
    Equiv.prodCongr
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl } (Equiv.refl _)
  have hUV : AuxNs2909 (fun o => ((fun _ : Unit => Ê o), V o)) := aux_sym_1069.aux_lem_17925 h_step_25031 h_step_25789
  haveI := E.w.toExt.aux_lem_6289
  obtain ⟨𝒦, hK, h_step_15471, -⟩ := aux_mem_lem_1470 (W := E.w.W) h_step_7938 (x := fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b))
    (fun b => ⟨E.ℛ.aux_sym_3123 _ (h_step_986 b) h_step_50795 (h_step_42629 b), E.ℛ.fix _ (h_step_986 b) h_step_50795 (h_step_42629 b)⟩)
  have aux_sym_5060 : (Finset.univ : Finset {b : ι // b ≠ aux_sym_7739 k₁}).map (Function.Embedding.subtype _) =
      Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁ := by
    ext b; simp
  have hsub : aux_sym_4518 (Finset.univ : Finset {b : ι // b ≠ aux_sym_7739 k₁}) (fun i => E.ℛ.aux_sym_3555 (Θ i.1) q' (aux_sym_7894 i.1)) =
      aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) := by
    rw [← aux_sym_5060, aux_sym_4366.eq_of_finset_lem_98 hK (Function.Embedding.subtype _) (fun i _ => h_step_15471 _)]
    rfl
  have hcard : Real.log (Fintype.card (κ → aux_sym_8728 E.w.D q)) = E.logCardDef_10 κ q := by
    rw [aux_sym_10207.AuxNs3964.logCardDef_10]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have h_step_46586 : Real.log (Fintype.card (κ → aux_sym_8728 E.w.D q)) ≤ E.Z ^ aux_sym_6518 := hcard.trans_le h_step_16007
  have h_step_19654 : (Fintype.card {b : ι // b ≠ aux_sym_7739 k₁} : ℝ) ≤ E.Z ^ aux_sym_6518 :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hι
  have aux_sym_799 : (s / (E.A : ℝ)).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one h_step_37854).2 hsA)
  have h_step_30639 : E.AuxNs458 (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
      (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := by
    have h := h₃ E h_step_29921 (ν := {b : ι // b ≠ aux_sym_7739 k₁}) (μ := Unit) m (fun b => Θ b.1) (fun _ => q')
      (fun b => aux_sym_7894 b.1) (fun _ => κ → aux_sym_8728 E.w.D q) (fun _ o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) (fun _ => 1)
      (fun _ => (s / (E.A : ℝ)).toNNReal) h_step_19654
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ aux_sym_1266)
      (fun b => h_step_26529 b.1) (fun b => h_step_42629 b.1) (fun _ => h_step_43301) (fun _ => h_step_46586) (fun _ => le_rfl) (fun _ => aux_sym_799)
    rw [← hsub]
    simpa [Finset.univ_unique, AuxNs3964.auxDef_12045] using h
  have h_step_38617 : aux_sym_34 V (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
      (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := by
    have hb : aux_sym_34 V (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b))) :=
      (aux_lem_5172 V).1.aux_sym_4518 fun b hb => aux_sym_34.mono (E.ℛ.fix (aux_sym_7894 b) (h_step_986 b) h_step_50795 (h_step_42629 b)) fun ω ω' h =>
        congrFun (congrArg Prod.snd h) ⟨b, (Finset.mem_filter.1 hb).2⟩
    have hA : aux_sym_34 V (E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := aux_sym_34.mono (aux_sym_9660 h_step_43301.1) fun ω ω' h => congrArg Prod.fst h
    exact (aux_lem_5172 V).1.box _ hb _ ((aux_lem_5172 V).1.smul _ _ hA)
  have hres := h₁ E h_step_20940 (ν := Unit) m r (fun _ => Θ (aux_sym_7739 k₁)) (fun _ => q) (fun _ => X k₁) (fun _ => Ê) V
    (aux_sym_4518 (Finset.univ.filter fun b => b ≠ aux_sym_7739 k₁) (fun b => E.ℛ.aux_sym_3555 (Θ b) q' (aux_sym_7894 b)) ⊞₂
      (s / E.A).toNNReal • E.auxDef_12045 aux_sym_7739 X aux_sym_7894)
    (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ aux_sym_1266) h_step_38147 hr (fun _ => h_step_16128)
    (fun _ => h_step_51779 _) (fun _ => hS) aux_sym_5952 hUV (fun _ => h_step_7024) h_step_30639 h_step_19888.2.2.2.2.2 h_step_38617
  have hsum : E.finsetDef_88 (fun _ : Unit => Θ (aux_sym_7739 k₁)) (fun _ => q) (fun _ => X k₁) = E.ℛ.aux_sym_3555 (Θ (aux_sym_7739 k₁)) q (X k₁) := by
    simp [AuxNs3964.finsetDef_88, Finset.univ_unique]
  rw [hsum] at hres
  exact hres

end aux_sym_10207.AuxNs4135.AuxNs4320.AuxNs3976

end
