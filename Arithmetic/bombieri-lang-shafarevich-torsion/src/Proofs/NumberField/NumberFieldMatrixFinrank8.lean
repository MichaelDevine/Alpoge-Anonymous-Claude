import Proofs.NumberField.NumberFieldMatrixSubmoduleEq4

open scoped BigOperators ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω) (ℓ : Nat.Primes) {T' : aux_sym_223}
  (h : AuxNs1018 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def AuxNs3692.auxDef_5041 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.aux_sym_2528 ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.aux_sym_2528 ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace AuxNs3692

@[simp] theorem aux_eq_lem_7506 (S : E.B.M.Sub ι) : h.e ι (E.auxDef_5041 ℓ h ι S) = A.aux_sym_2528 ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem aux_lem_22409 (S : E.B.M.Sub ι) : T'.AuxNs94 (E.auxDef_5041 ℓ h ι S) ∧ T'.aux_sym_332 (E.auxDef_5041 ℓ h ι S) = aux_sym_3844.aux_sym_6360 S := by
  refine ⟨(h.aux_iff_lem_1887 _).2 (by rw [aux_eq_lem_7506]; exact (A.fld_288 ℓ _).1), ?_⟩
  have key := h.card_eq_lem_111 (E.auxDef_5041 ℓ h ι S)
  rw [aux_eq_lem_7506, (A.fld_288 ℓ _).2, E.st.aux_sym_6360] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem aux_eq_lem_11067 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.auxDef_5041 ℓ h (ι ⊕ κ) (S.aux_sym_6126 S') = (E.auxDef_5041 ℓ h ι S).aux_sym_6126 (E.auxDef_5041 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.aux_lem_7366, aux_eq_lem_7506, aux_eq_lem_7506, aux_eq_lem_7506, E.st.aux_lem_7366, ← top_inf_eq ((E.st.e ι S).aux_sym_254 _),
    ← AuxNs5586.aux_sym_4279 (R := ℚ), ← AuxNs5586.aux_sym_4279 (R := ℚ), A.aux_sym_4424, A.aux_sym_4424,
    show A.aux_sym_2528 ℓ ⊤ = _ from (A.aux_sym_6286 ℓ).aux_eq_lem_9487 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  have h1 := (AuxStruct26.Sub.aux_iff_lem_777.1 hx.1)
  have h2 := (AuxStruct26.Sub.aux_iff_lem_777.1 hx.2)
  rw [AuxStruct26.Sub.aux_lem_614]
  rintro ⟨j | j, m⟩
  · exact AuxStruct26.Sub.aux_lem_614.1 ((A.fld_288 ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact AuxStruct26.Sub.aux_lem_614.1 ((A.fld_288 ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem of_matrix_lem_126 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.auxDef_5041 ℓ h ι (S ⊓ S'.aux_sym_254 (aux_sym_9362 𝔽 t)) = E.auxDef_5041 ℓ h ι S ⊓ (E.auxDef_5041 ℓ h κ S').aux_sym_254 t := by
  apply (h.e ι).injective
  rw [aux_eq_lem_7506, map_inf, E.st.eq_of_matrix_lem_930, A.aux_sym_4424, map_inf, h.comap, aux_eq_lem_7506, aux_eq_lem_7506]

theorem aux_lem_30749 (a : T'.AuxStruct247 (aux_sym_4202 aux_sym_247))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.aux_sym_2198 ℓ).app g (h.e ι S)) (g : aux_sym_4202 aux_sym_247) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.auxDef_5041 ℓ h ι S) = E.auxDef_5041 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, aux_eq_lem_7506, aux_eq_lem_7506, A.fld_1185, E.act]

theorem finrank_ennreal_of_matrix_lem_2 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.auxDef_5041 ℓ h κ (S.map (aux_sym_9362 𝔽 t))) ((E.auxDef_5041 ℓ h ι S).map t) =
      A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.auxDef_5041 ℓ h κ (S.map (aux_sym_9362 𝔽 t))) ((E.auxDef_5041 ℓ h ι S).map t)
  rw [Fintype.card_fin, aux_eq_lem_7506, h.map, aux_eq_lem_7506, E.st.eq_of_matrix_lem_706] at key
  exact key

end AuxNs3692
end aux_sym_5167.aux_sym_10058
