module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq
public import Proofs.NumberField.NumberFieldNnrealLe3
public import Proofs.Measure.MeasureGaloisNumberField217
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberField197
public import Proofs.Galois.GaloisNumberFieldDistEqZero4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4411
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs195

theorem sum_eq_of_finset_lem_57 (E : AuxNs3964 L) {n n' : E.w.W.M.F} (h : aux_sym_6440.aux_sym_9799 n n') {σ : Type} (s : Finset σ)
    (u : σ → E.w.W.M.F) (hu : ∀ i ∈ s, aux_sym_6440.AuxNs5301 n n' (u i)) :
    aux_sym_6440.AuxNs5301 n n' (aux_sym_4518 s u) ∧ aux_sym_6129 n (aux_sym_4518 s u) = ∑ i ∈ s, aux_sym_6129 n (u i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  have hl : ∀ i ∈ s.toList, aux_sym_6440.AuxNs5301 n n' (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact ⟨h.aux_lem_30355 0, by simp⟩
  | cons a l ih =>
    obtain ⟨hk, hip⟩ := ih fun i hi => hl i (by simp [hi])
    have ha := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.aux_lem_29127 ha hk, by rw [h.aux_eq_lem_12972 ha hk, hip]⟩

theorem aux_le_lem_9890 (k : ℕ) (E : AuxNs3964 L) (hE : E.AuxNs149 (k + 8)) {m q : ℕ} [NeZero q] {a : aux_sym_4209 L}
    (ha : E.AuxNs2627 m a q) {X : aux_sym_1797 → aux_sym_8728 E.w.D q} (hX : AuxNs2909 X) :
    aux_sym_6129 (E.ℛ.aux_sym_3555 a q X) (aux_sym_9505 E.w.W X) ≤ sumDef_210 m a + (E.Z ^ k)⁻¹ := by
  have hcR : k + 8 ≤ E.aux_sym_2847 := hE.1
  have hT : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨ha.1, ha.2.1, E.g, E.aux_sym_7415, E.fld_2971, ha.2.2.2.1⟩
  have h1 := aux_sym_10207.AuxNs205.aux_le_lem_7872 E.ℛ (by omega) (by omega) hT ha.2.2.2.2 hX
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_7668 : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hE.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have he0 := E.sc.aux_sym_1729
  have h3 : E.sc.e * E.sc.T ^ E.aux_sym_2847 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have h2 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT _
  have h5 : E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ 1 :=
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ k := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.aux_sym_2847 := by gcongr
      _ ≤ 1 := h3
  have key : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact h5
  have := (abs_le.1 h1).2
  linarith

theorem aux_eq_lem_8626 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) (aux_sym_5952 : E.auxDef_4480 X) (x : ι) :
    ∃ n : E.w.W.M.F, AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_9505 E.w.W (X x)) ∧ AuxNs305.AuxNs6591 E.w.toAuxStruct6 n ∧
      aux_sym_6440.aux_sym_9799 (aux_sym_9505 E.w.W (X x)) n ∧ ∀ a : ι → aux_sym_4209 L, (∀ z, E.AuxNs2627 m (a z) (q z)) →
        aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W (X x)) n (E.finsetDef_88 a q X) ∧
        aux_sym_6129 (aux_sym_9505 E.w.W (X x)) (E.finsetDef_88 a q X) = aux_sym_6129 (aux_sym_9505 E.w.W (X x)) (E.ℛ.aux_sym_3555 (a x) (q x) (X x)) := by
  set Z' : aux_sym_1797 → ∀ z : {z // z ≠ x}, aux_sym_8728 E.w.D (q z) := fun o z => X z o with hZ'
  have hP : AuxNs2909 (aux_sym_352 (X x) Z') :=
    aux_sym_1069.aux_lem_17925 aux_sym_5952 (Equiv.piSplitAt x (fun z => aux_sym_8728 E.w.D (q z)))
  have h_step_33693 : ∀ z, AuxNs2909 (X z) := fun z => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := X)).1 aux_sym_5952).1 z
  have h_step_46249 : Loc (X x) := (h_step_33693 x).1
  have hF : AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_9505 E.w.W (X x)) := AuxNs305.aux_lem_23461 h_step_46249
  obtain ⟨n, hn, ho, h_step_723, h_step_14438⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) hP (1 : ℝ≥0)
  simp only [one_smul] at ho h_step_723 h_step_14438
  have h_step_23585 : aux_sym_4249.aux_sym_1256.Indep (X x) Z' := aux_sym_4249.aux_sym_1256.AuxNs2909.aux_lem_150 hP
  refine ⟨n, hF, hn, ho, fun a ha => ?_⟩
  have hT : ∀ z, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a z) := fun z =>
    ⟨(ha z).1, (ha z).2.1, E.g, E.aux_sym_7415, E.fld_2971, (ha z).2.2.2.1⟩
  have hfix : ∀ z, aux_sym_34 (X z) (E.ℛ.aux_sym_3555 (a z) (q z) (X z)) := fun z =>
    E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (h_step_33693 z)
  have hN : ∀ z, AuxNs3846 (E.ℛ.aux_sym_3555 (a z) (q z) (X z)) := fun z =>
    E.ℛ.aux_sym_3123 (X z) (hT z) (ha z).2.2.2.2 (h_step_33693 z)
  have h_step_23751 : ∀ z (hz : z ≠ x), aux_sym_34 Z' (E.ℛ.aux_sym_3555 (a z) (q z) (X z)) := fun z hz =>
    (hfix z).mono (fun o o' h => congrFun h ⟨z, hz⟩)
  have hk : ∀ z, aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W (X x)) n (E.ℛ.aux_sym_3555 (a z) (q z) (X z)) := by
    intro z
    by_cases hz : z = x
    · subst hz; exact h_step_723 _ (hfix z)
    · exact h_step_14438 _ (hN z) (h_step_23751 z hz)
  have aux_sym_903 := sum_eq_of_finset_lem_57 E ho Finset.univ (fun z => E.ℛ.aux_sym_3555 (a z) (q z) (X z)) (fun z _ => hk z)
  refine ⟨aux_sym_903.1, ?_⟩
  rw [show E.finsetDef_88 a q X = aux_sym_4518 Finset.univ (fun z => E.ℛ.aux_sym_3555 (a z) (q z) (X z)) from rfl, aux_sym_903.2]
  rw [Finset.sum_eq_single x]
  · intro z _ hz
    have h2 := aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_eq_lem_13979 E.w.toAuxStruct6 h_step_23585 (a := aux_sym_9505 E.w.W (X x)) (a' := 0) (b := 0)
      (b' := E.ℛ.aux_sym_3555 (a z) (q z) (X z)) ⟨aux_sym_9660 h_step_46249, hF.aux_sym_3123⟩
      (aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_lem_403 E.w.toAuxStruct6 (X x)) (aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_lem_403 E.w.toAuxStruct6 Z')
      ⟨h_step_23751 z hz, hN z⟩
    simpa using h2
  · intro h; exact absurd (Finset.mem_univ x) h

end MeasureGaloisNs195

open Classical in
theorem ring_hom_alg_hom_le_lem_5 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r₁ F → E.AuxNs232 m r₂ F' → E.algHomDef_125 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AuxNs421 m (r₁ + r₂) Q →
      E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, aux_sym_7570 E.w E.sc m (q z)) → E.auxDef_4480 X → j₁ < E.aux_sym_7328 → j₂ < E.aux_sym_7328 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ aux_sym_10766 aux_sym_4386 : E.w.W.M.F,
      AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_9505 E.w.W (X x)) ∧ AuxNs305.AuxNs6591 E.w.toAuxStruct6 aux_sym_10766 ∧
      AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_9505 E.w.W (X y)) ∧ AuxNs305.AuxNs6591 E.w.toAuxStruct6 aux_sym_4386 ∧
      aux_sym_6440.aux_sym_9799 (aux_sym_9505 E.w.W (X x)) aux_sym_10766 ∧ aux_sym_6440.aux_sym_9799 (aux_sym_9505 E.w.W (X y)) aux_sym_4386 ∧
      aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W (X x)) aux_sym_10766 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X) ∧ aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W (X x)) aux_sym_10766 (E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X) ∧
      aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W (X y)) aux_sym_4386 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X) ∧ aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W (X y)) aux_sym_4386 (E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X) ∧
      aux_sym_6129 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X) (aux_sym_9505 E.w.W (X x)) ≤ sumDef_210 m (E.aux_sym_205 (F (i + 1))) + (E.Z ^ k)⁻¹ ∧
      aux_sym_6129 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X) (aux_sym_9505 E.w.W (X y)) ≤ sumDef_210 m (E.aux_sym_205 (F i)) + (E.Z ^ k)⁻¹ ∧
      aux_sym_6129 (E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X) (aux_sym_9505 E.w.W (X x)) ≤ sumDef_210 m (E.aux_sym_205 (F' j)) + (E.Z ^ k)⁻¹ ∧
      aux_sym_6129 (E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X) (aux_sym_9505 E.w.W (X y)) ≤ sumDef_210 m (E.aux_sym_205 (F' (j + 1))) + (E.Z ^ k)⁻¹ := by

  intro κ k
  refine ⟨k + 8, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _hι hm1 h_step_38147 hmn _hr hF hF' h_step_53035 hxy htx h_step_40749 hle h_step_24331
    h_step_39316 h_step_54833 h_step_9711 h_step_36549 h_step_38489 h_step_12497 aux_sym_5952 h_step_36255 h_step_49513 h_step_41238 h_step_4157 h_step_53979
  have h_step_54155 : ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E (fun τ j => hF.2.2 _ (hle z).1 τ j), h_step_12497 z⟩
  have h_step_31077 : ∀ z, E.AuxNs2627 m (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y z) (q z) := by
    intro z
    have hG : ∀ w, E.AuxNs2627 m (E.aux_sym_205 (F' (t w).2)) (q z) := fun w =>
      ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E (fun τ j => hF'.2.2 _ (hle w).2 τ j), h_step_12497 z⟩
    unfold auxDef_211
    split_ifs <;> exact hG _
  have h_step_45997 : ∀ z, AuxNs2909 (X z) := fun z => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := X)).1 aux_sym_5952).1 z
  obtain ⟨aux_sym_10766, hpX, h_step_42654, h_step_21165, hX⟩ := MeasureGaloisNs195.aux_eq_lem_8626 E m q X aux_sym_5952 x
  obtain ⟨aux_sym_4386, aux_sym_4677, h_step_55190, h_step_52802, hY⟩ := MeasureGaloisNs195.aux_eq_lem_8626 E m q X aux_sym_5952 y
  obtain ⟨h_step_19413, h_step_28448⟩ := hX _ h_step_54155
  obtain ⟨h_step_1558, h_step_7203⟩ := hX _ h_step_31077
  obtain ⟨h_step_10980, h_step_13871⟩ := hY _ h_step_54155
  obtain ⟨h_step_41768, h_step_37488⟩ := hY _ h_step_31077
  refine ⟨aux_sym_10766, aux_sym_4386, hpX, h_step_42654, aux_sym_4677, h_step_55190, h_step_21165, h_step_52802, h_step_19413, h_step_1558, h_step_10980, h_step_41768, ?_, ?_, ?_, ?_⟩
  · rw [aux_sym_10020.aux_sym_876, h_step_28448, aux_sym_10020.aux_sym_876]
    have := MeasureGaloisNs195.aux_le_lem_9890 k E hE (h_step_54155 x) (h_step_45997 x)
    simpa [htx] using this
  · rw [aux_sym_10020.aux_sym_876, h_step_13871, aux_sym_10020.aux_sym_876]
    have := MeasureGaloisNs195.aux_le_lem_9890 k E hE (h_step_54155 y) (h_step_45997 y)
    simpa [h_step_40749] using this
  · rw [aux_sym_10020.aux_sym_876, h_step_7203, aux_sym_10020.aux_sym_876]
    have := MeasureGaloisNs195.aux_le_lem_9890 k E hE (h_step_31077 x) (h_step_45997 x)
    simpa [auxDef_211, h_step_40749] using this
  · rw [aux_sym_10020.aux_sym_876, h_step_37488, aux_sym_10020.aux_sym_876]
    have := MeasureGaloisNs195.aux_le_lem_9890 k E hE (h_step_31077 y) (h_step_45997 y)
    simpa [auxDef_211, Ne.symm hxy, htx] using this

end aux_sym_10207.AuxNs3964.AuxNs4411

end
