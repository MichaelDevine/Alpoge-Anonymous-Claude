module

public import Proofs.Measure.MeasureGaloisNumberField22
public import Proofs.Measure.MeasureIntegrableGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs180
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem eq_of_alg_hom_nnreal_lem_7 {ω : AuxNs26} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {j n : ℕ}
    (ha : AuxNs5949 j a) (hjn : j ≤ n) {R B e τ ε : ℝ} (J : w.AuxStruct96 ω β q j a R B e τ ε) :
    ∃ J' : w.AuxStruct96 ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, aux_sym_3123 := J.aux_sym_3123, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have aux_sym_5952 := J.names X hX
  unfold aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs5963 at aux_sym_5952 ⊢
  refine AuxNs26.AuxNs6603.mono ω aux_sym_5952 le_rfl fun P _ hP E hE => ?_
  have h_step_42058 : AuxNs2909 E ∧ aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (X o))) ≤ τ := hE
  have aux_sym_4735 : AuxNs2909 (aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j ∘ E) := h_step_42058.1.comp (zmod_lem_146 (p := (P : ℕ)) hjn)
  have h_step_23599 : ∀ o, E o = w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (X o)) →
      (aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j ∘ E) o = w.aux_sym_3555 P j (aux_sym_1850 (w.aux_decl_33 β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, aux_sym_4249.aux_sym_1256.aux_sym_27]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.aux_sym_5458
    · rw [← w.zmod_eq_lem_179 hP' hjn, ZMod.castHom_apply]
    · simp [aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_3555, hP']
  have hpr : aux_sym_297 (fun o => (aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j ∘ E) o ≠ w.aux_sym_3555 P j (aux_sym_1850 (w.aux_decl_33 β) (X o))) ≤
      aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (h_step_23599 o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.aux_sym_345.aux_decl_194 P n a E = w.aux_sym_345.aux_decl_194 P j a (aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j ∘ E) := by
    unfold aux_sym_9833.AuxNs1686.aux_decl_194
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.aux_eq_lem_12799 (w.aux_sym_345.sys P h7) ha hjn h_step_42058.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.AuxNs4512 P j τ (aux_sym_4249.aux_sym_1256.aux_sym_27 (P : ℕ) j ∘ E) (fun o => aux_sym_1850 (w.aux_decl_33 β) (X o)) :=
    ⟨aux_sym_4735, hpr.trans h_step_42058.2⟩
  exact hP _ hH

theorem eq_of_nnreal_lem_480 {ω : AuxNs26} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.AuxStruct96 ω β q n a R B e τ ε) :
    (h ▸ J : w.AuxStruct96 ω β q n a' R B e τ ε).Y = J.Y := by
  subst h
  rfl

theorem log_eq_of_alg_hom_nnreal_lem {ω : AuxNs26} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {b : ℕ → ℝ → ℝ≥0}
    {R B e τ ε e₁ : ℝ} (J : w.AuxStruct96 ω β q n b R B e τ ε) (hb : AuxNs5949 n b) (κ : ℝ≥0) (hκ : κ ≤ 1)
    (hω : w.AuxStruct101 ω) (hε : 0 ≤ ε) (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (he₁ : 0 < e₁)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (R + 2) * (B + w.aux_sym_9065 * (R + 2) * Real.log (2 * (R + 2) / e))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.AuxStruct96 ω β q n (κ • b) (2 * (R + 2)) (B + w.aux_sym_9065 * (R + 2) * Real.log (2 * (R + 2) / e))
        (30 * e + e₁) τ (ε + e₁), ∀ X, J'.Y X = κ • J.Y X := by
  classical
  obtain ⟨J', hJ'⟩ := w.log_sum_eq_of_nnreal_lem (Finset.univ : Finset Unit) (N := 1) (by simp) le_rfl (fun _ => b)
    (fun _ => κ) (fun _ => J) hω hε (fun _ _ => hb) (fun _ _ => hκ) hR hB he he1 he₁ rfl
    (by simpa using hΛ)
  have hst : (fun m μ => ∑ i ∈ (Finset.univ : Finset Unit), (fun _ => κ) i * (fun _ => b) i m μ) = κ • b := by
    funext m μ
    simp
  obtain ⟨aux_sym_2506, h_step_36052⟩ := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct96.mono w (R' := 2 * (R + 2))
    (B' := B + w.aux_sym_9065 * (R + 2) * Real.log (2 * (R + 2) / e)) (e' := 30 * e + e₁) (τ' := τ) (ε' := ε + e₁) (hst ▸ J')
    (le_of_eq (by simp)) (le_of_eq (by simp)) (le_of_eq (by simp)) le_rfl (le_of_eq (by simp))
  refine ⟨aux_sym_2506, fun X => ?_⟩
  rw [h_step_36052, eq_of_nnreal_lem_480 w hst J', hJ' X]
  show ((Finset.univ : Finset Unit).toList.map fun _ => κ • J.Y X).foldr (· ⊞₂ ·) 0 = κ • J.Y X
  simp [aux_sym_4249.aux_sym_10020.aux_sym_4274]

theorem aux_lem_28580 {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.aux_sym_49 (0 : w.W.M.F) R B e := by
  have hr : aux_sym_740 (0 : w.W.M.F) 0 := ⟨(aux_lem_31007 one_pos).2.1, (aux_lem_31007 one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).aux_sym_2728, (Ext.IsRat.aux_sym_2728 (MeasureIntegrableNs25.aux_lem_18671 _) hr).mono ?_ ?_, ?_⟩
  · simp [aux_sym_6440.aux_sym_8397]; linarith
  · rw [MeasureIntegrableNs25.aux_eq_zero_lem_2119]; linarith
  · have h_step_42243 : aux_sym_4249.aux_sym_127 (w.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact w.W.mass
    rw [AuxNs284.dist_eq_lem_154 h_step_42243, aux_sym_6440.aux_sym_8397, abs_zero];   exact he

end aux_sym_10207.AuxNs205.MeasureGaloisNs180
