module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25
public import Proofs.Scheme.SchemeMvpolyLocalizationNeZero
public import Proofs.Derivation.DerivationKaehlerMvpoly11

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry AuxNs4306

attribute [-instance] AuxNs4306.witt_lem_2

private lemma aux_lem_26739 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) (c : R) (u : M) :
    c • exteriorPower.ιMulti R n (fun _ : Fin n => u) =
      exteriorPower.ιMulti R n (fun _ : Fin n => c • u) := by
  subst hn
  apply (exteriorPower.oneEquiv R M).injective
  simp [exteriorPower.oneEquiv_ιMulti]

private lemma aux_ne_zero_lem_111 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) {u : M} (hu : u ≠ 0) :
    exteriorPower.ιMulti R n (fun _ : Fin n => u) ≠ 0 := by
  subst hn
  intro h
  apply hu
  simpa [exteriorPower.oneEquiv_ιMulti] using congrArg (exteriorPower.oneEquiv R M) h

theorem aux_lem_21139 : algHomDef_192 := by
  intro F _ _ P s x hs hx
  have aux_sym_9449 : (auxDef_2334 : matrixDef_191.K) ≠ 0 := aux_lem_12798
  have hD : KaehlerDifferential.D ℚ matrixDef_191.K auxDef_2334 ≠ 0 :=
    aux_lem_25625
  have aux_sym_799 : (auxDef_2334 : matrixDef_191.K) - 1 ≠ 0 := by
    intro h
    apply hD
    rw [sub_eq_zero.mp h]
    exact Derivation.map_one_eq_zero _
  have aux_sym_1515 : ∀ i, (![1, x] : Fin 2 → F) i =
      P.iso ((matrixDef_191.X.residue P.pt).hom
        ((![1, s] : Fin 2 → matrixDef_191.X.presheaf.stalk P.pt) i)) := by
    intro i
    fin_cases i
    · simp
    · simp [hx]
  have hunit : ∃ i, IsUnit ((![1, s] : Fin 2 → matrixDef_191.X.presheaf.stalk P.pt) i) :=
    ⟨0, by simp⟩
  constructor
  · have hc : ∀ i : Fin 2, aux_sym_8884 i =
        algebraMap (matrixDef_191.X.presheaf.stalk P.pt) matrixDef_191.K
          ((![1, s] : Fin 2 → matrixDef_191.X.presheaf.stalk P.pt) i) •
            (1 : matrixDef_191.K) := by
      intro i
      fin_cases i
      · simp only [aux_sym_8884, Fin.zero_eta, Matrix.cons_val_zero, map_one, one_smul]
        rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
          mul_one]
        rw [hs]
        rfl
    exact ⟨1, ![1, s], one_ne_zero, hc, hunit, aux_sym_1515⟩
  · have hw : kaehlerDef_4 0 ≠ 0 := by
      simp only [kaehlerDef_4, Matrix.cons_val_zero]
      exact aux_ne_zero_lem_111 rfl (smul_ne_zero (inv_ne_zero (mul_ne_zero aux_sym_9449 aux_sym_799)) hD)
    refine ⟨kaehlerDef_4 0, ![1, s], hw, ?_, hunit, aux_sym_1515⟩
    intro i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hs]
      simp only [kaehlerDef_4, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [aux_lem_26739 (n := matrixDef_191.dim) rfl, smul_smul]
      congr 3
      field_simp

end aux_sym_5167.V.aux_sym_956
