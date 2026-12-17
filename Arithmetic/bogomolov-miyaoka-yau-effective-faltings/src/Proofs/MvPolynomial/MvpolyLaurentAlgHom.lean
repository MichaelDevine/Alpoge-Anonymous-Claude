import Proofs.General.AuxLemmas747

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109.MvpolyLaurentNs6
open AuxNs204

theorem of_laurent_alg_hom_lem_10 {R : Type} [CommRing R] {Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΨ : auxDef_8378 1 Ψ) {j : ℕ}
    {y : R⸨X⸩} (hy : AuxNs2916 j y) : AuxNs2916 j (Ψ y) := by
  obtain ⟨h1, h2⟩ := hΨ (-(j : ℤ)) y hy.2
  refine ⟨?_, h1⟩
  rw [h2, hy.1]
  simp

theorem of_mvpoly_laurent_lem_8 {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) (h : auxDef_10224 a b y z F) : auxDef_10224 a b (Ψ y) (Ψ z) F := by
  refine ⟨?_, h.2⟩
  have e : (![Ψ y, Ψ z] : Fin 2 → R⸨X⸩) = fun i => Ψ (![y, z] i) := by
    ext i
    fin_cases i <;> rfl
  rw [e, ← MvPolynomial.comp_aeval_apply, h.1, map_zero]

theorem coeff_mem_lem_62 (cells : AuxNs66) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ}
    (D' : AuxStruct209 L g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hD' : D'.AuxNs91) (hN : D'.AuxNs285)
    (hdisc : ∀ p ∈ finsetDef_352 g, O.valuation (D'.c p.1 p.2) < 1) (j : ℕ) (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) :
    ∀ n, (D'.f j).coeff n ∈ O := by
  have aux_sym_3452 := cells.aux_sym_10313.aux_sym_9134 L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hchain : AuxNs232 g D'.ring D'.f := ⟨hN.1, fun i hi => ⟨hmem i, aux_sym_3452.2.1 i hi.1⟩⟩
  have hw : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1),
      laurentCoeffDef_5 (O.toSubring : Set L) i ((4 * g + 2) ^ 2) (D'.f i) := by
    intro i hi w h_step_28213
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp only [Nat.cast_zero, zero_sub]
      rw [(aux_sym_3452.2.1 i hi.1).1]
      exact O.toSubring.one_mem
    · have hp : ((i, (w : ℤ)) : ℕ × ℤ) ∈ finsetDef_352 g :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr ⟨show (1 : ℤ) ≤ w by exact_mod_cast hw0,
          show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) by exact_mod_cast h_step_28213⟩⟩
      exact (O.valuation_le_one_iff _).mp (hdisc _ hp).le
  exact fun n => ((cells.aux_sym_10313.generate L O.toSubring g D' hg hs hD').1 D'.f hchain hw).1 j hj n

theorem mem_of_alg_hom_lem_41 (cells : AuxNs66) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : AuxStruct209 O g)
    (D' : AuxStruct209 L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hD' : D'.AuxNs91) (hiso : (D.map O.subtype).AuxNs199 D' 1 Φ)
    (j : ℕ) (hj : 2 * g ≤ j) :
    AuxNs2916 j (D'.f j) ∧ D'.f j ∈ D'.ring ∧ Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧
      AuxNs2916 j (Φ.symm (D'.f j)) := by
  have hmono := (cells.aux_sym_10313.aux_sym_9134 L g D' hD').2.1 j hj
  have hmem : D'.f j ∈ D'.ring := Algebra.subset_adjoin (Set.mem_range_self j)
  have hsymm : auxDef_8378 1 Φ.symm := by
    have := (((cells.aux_sym_10313.aux_sym_7914 L).2 1).2 Φ hiso.1).1
    rwa [inv_one] at this
  refine ⟨hmono, hmem, ?_, of_laurent_alg_hom_lem_10 hsymm hmono⟩
  have h_step_25680 := hmem
  rw [← hiso.2] at h_step_25680
  obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.mp h_step_25680
  have hx' : Φ.symm (D'.f j) = x := by
    rw [← hxe]
    simp
  rw [hx']
  exact hx

theorem aux_lem_4896 (cells : AuxNs66) {L : Type} [Field L] {g : ℕ} (D' : AuxStruct209 L g) (hg : 0 < g)
    (hD' : D'.AuxNs91) (Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩) (j : ℕ) (hj : 2 * g ≤ j) :
    ∃ F : MvPolynomial (Fin 2) L, auxDef_10224 j (j + 1) (D'.f j) (D'.f (j + 1)) F ∧
      auxDef_10224 j (j + 1) (Ψ (D'.f j)) (Ψ (D'.f (j + 1))) F := by
  have aux_sym_3452 := cells.aux_sym_10313.aux_sym_9134 L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hcop : j.Coprime (j + 1) := by simp
  obtain ⟨F, hF⟩ := (cells.aux_sym_10313.relation L j (j + 1) (D'.f j) (D'.f (j + 1)) (by omega) (by omega) hcop
    (aux_sym_3452.2.1 j hj) (aux_sym_3452.2.1 (j + 1) (by omega))).2.2.2 g D' inferInstance hD' (hmem j) (hmem (j + 1))
  exact ⟨F, hF, of_mvpoly_laurent_lem_8 Ψ hF⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109.MvpolyLaurentNs6
