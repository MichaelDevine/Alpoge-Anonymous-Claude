module
public import Proofs.MvPolynomial.MvpolyMatrixDet12

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open AuxNs60

private theorem prod_eq_lem_156 {A : Type} [CommRing A] (u : A) (g : ℕ) :
    ∏ i : Fin (g + 1), auxDef_9852 u i = u ^ g := by
  simp [Fin.prod_univ_succ, auxDef_9852]

private theorem eq_of_ring_hom_lem_366 {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (u : A) {g : ℕ} (i : Fin g) : f (auxDef_9852 u i) = auxDef_9852 (f u) i := by
  unfold auxDef_9852
  split_ifs <;> simp

theorem aux_lem_22054 : auxDef_2899 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_step_43268 φ hg hR hφ
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hg.ne'
  have aux_sym_2099 : ∀ E, φ.onBase (π.fld_1200.minor E) = π'.fld_1200.minor E := fun E => by
    rw [π.aux_sym_4906, π'.aux_sym_4906, hR]
  have hu : IsUnit (π'.fld_1200.minor π.base) := aux_sym_2099 π.base ▸ π.fld_1266.map φ.onBase
  have aux_sym_6395 := (hF B' K _ _ _ _ π'.fld_1200 π'.injective).2.2.2 π.base π'.base
  have h_step_47478 : Matrix.diagonal (fun b => algebraMap B' T'
      (π'.aux_sym_257 b * π'.fld_1200.minor π.base)) * φ.matrix =
      (algebraMap B' T').mapMatrix
        (Matrix.of fun b i => π'.fld_1200.minor (Function.update π'.base b (π.base i))) *
        Matrix.diagonal fun i =>
          algebraMap B' T' (auxDef_9852 (π'.fld_1200.minor π.base) i) := by
    ext b i
    have h := hφ.2.2 b i
    simp only [AuxNs4935.aux_decl_4, AuxNs4935.aux_sym_257, map_mul, aux_sym_2099, eq_of_ring_hom_lem_366 φ.onBase] at h
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, AuxNs4935.aux_sym_257] using h
  have := congrArg (fun M => algebraMap B' T' (π'.fld_1200.minor π'.base) * M.det) h_step_47478
  simp only [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, ← map_prod,
    Finset.prod_mul_distrib, ← map_mul, AuxNs4935.aux_sym_257, prod_eq_lem_156] at this
  have h := congrArg (fun x => algebraMap B' T' (π'.fld_1200.minor π.base ^ g * x)) aux_sym_6395
  refine (((π'.fld_1266.pow (g + 1)).mul (hu.pow (g + 1))).map
    (algebraMap B' T')).mul_left_cancel ?_
  simp only [map_mul, map_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this h ⊢
  linear_combination this + h

end aux_sym_5167.aux_sym_6953.AuxNs1443
