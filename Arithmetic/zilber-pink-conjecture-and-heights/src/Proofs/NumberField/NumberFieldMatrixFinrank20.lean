import Proofs.NumberField.NumberFieldMatrixFinrank8

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs1018
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : aux_sym_223} (h : AuxNs1018 T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def matrixDef_42 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ := (h.e κ).symm ((h.e ι X).map (aux_decl_46 ω t))

theorem of_matrix_lem_36 (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.matrixDef_42 ω (aux_sym_9362 (𝓞 𝔽) t) X = X.map t := by
  have hc : aux_sym_9362 ℤ (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) = matrixDef_199 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [matrixDef_42, eq_of_matrix_lem_702, hc, ← h.map, OrderIso.symm_apply_apply]

theorem eq_of_matrix_lem_785 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrixDef_42 ω (t * s) X = h.matrixDef_42 ω t (h.matrixDef_42 ω s X) := by
  rw [matrixDef_42, matrixDef_42, matrixDef_42, OrderIso.apply_symm_apply, AuxStruct26.Sub.aux_eq_lem_195, eq_of_matrix_lem_824]

theorem eq_of_matrix_lem_868 (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.matrixDef_42 ω t (X ⊔ X') = h.matrixDef_42 ω t X ⊔ h.matrixDef_42 ω t X' := by
  rw [matrixDef_42, matrixDef_42, matrixDef_42, (h.e ι).map_sup, AuxStruct26.Sub.of_matrix_lem_4, (h.e κ).symm.map_sup]

theorem le_of_matrix_lem_14 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrixDef_42 ω (t + t') X ≤ h.matrixDef_42 ω t X ⊔ h.matrixDef_42 ω t' X := by
  rw [matrixDef_42, matrixDef_42, matrixDef_42, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, eq_of_matrix_lem_195]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [aux_eq_lem_4112]
  exact add_mem (AuxStruct26.Sub.aux_iff_lem_16.1 le_sup_left (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩))
    (AuxStruct26.Sub.aux_iff_lem_16.1 le_sup_right (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩))

end AuxNs1018

namespace AuxNs3692
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) (ℓ : Nat.Primes) {T' : aux_sym_223}
  (h : AuxNs1018 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_of_matrix_lem_20 (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.matrixDef_42 ω t (E.auxDef_5041 ℓ h ι S) ≤ E.auxDef_5041 ℓ h κ (S.map (aux_sym_137 t)) := by
  change (h.e κ).symm ((h.e ι (E.auxDef_5041 ℓ h ι S)).map (aux_decl_46 ω t)) ≤
    (h.e κ).symm (A.aux_sym_2528 ℓ (E.st.e κ (S.map (aux_sym_137 t))))
  rw [aux_eq_lem_7506, (h.e κ).symm.le_iff_le, E.st.map, eq_of_matrix_lem_38 E.b_eq]
  exact A.aux_sym_6195 ℓ _ _

end AuxNs3692
end aux_sym_5167.aux_sym_10058
