module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField Module MvPolynomial AuxNs4306

private theorem of_scheme_lem_514 {X : Scheme.{0}} [IsIntegral X] {x x' : X}
    (h : x ⤳ x') {y : X.functionField} (hy : AuxNs1037 x' y) : AuxNs1037 x y := by
  obtain ⟨c, rfl⟩ := hy
  refine ⟨(X.presheaf.stalkSpecializes h).hom c, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.stalkSpecializes_comp_apply X.presheaf _ h c

private theorem alg_hom_iff_of_scheme_lem {X : Scheme.{0}} [IsIntegral X] (x : X)
    (y : X.functionField) :
    AuxNs1037 x y ↔ y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
  (RingHom.mem_range).symm

private theorem AuxNs1037.mul' {X : Scheme.{0}} [IsIntegral X] {x : X}
    {y z : X.functionField} (hy : AuxNs1037 x y) (hz : AuxNs1037 x z) :
    AuxNs1037 x (y * z) := by
  rw [alg_hom_iff_of_scheme_lem] at *
  exact mul_mem hy hz

variable {k : Type} [Field k] {V : AuxNs4306 k}

private theorem alg_hom_lem_66 {b : Fin (V.M + 1)} {x : V.X} (hx : x ∈ (V.aux_sym_7565 b).1) (c : k) :
    AuxNs1037 x (algebraMap k V.K c) :=
  (V.aux_sym_7518 b _).2 (Subalgebra.algebraMap_mem _ c) x hx

variable [NumberField k]

private theorem aux_lem_30321 (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) :
    V.aux_sym_3969 θ i / V.aux_sym_3969 θ j =
      V.coord ⟨i / 2, by have := i.isLt; omega⟩ / V.coord ⟨j / 2, by have := j.isLt; omega⟩ *
        algebraMap k V.K ((θ : k) ^ (i.val % 2) / (θ : k) ^ (j.val % 2)) := by
  have h0 := V.aux_sym_10820 0
  simp only [aux_sym_3969, numberFieldAlgHomDef_18, map_div₀, map_pow]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ h0, div_mul_div_comm]

private theorem aux_lem_31577 (θ : 𝓞 k) (i j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.aux_sym_7565 ⟨j / 2, by have := j.isLt; omega⟩).1) :
    AuxNs1037 x (V.aux_sym_3969 θ i / V.aux_sym_3969 θ j) := by
  rw [aux_lem_30321]
  exact ((V.aux_sym_5640 _ x).1 hx _).mul' (alg_hom_lem_66 hx _)

private theorem aeval_of_mvpoly_lem_36 (θ : 𝓞 k) (j : Fin (2 * V.M + 1 + 1)) {x : V.X}
    (hx : x ∈ (V.aux_sym_7565 ⟨j / 2, by have := j.isLt; omega⟩).1)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) :
    AuxNs1037 x (aeval (fun i => V.aux_sym_3969 θ i / V.aux_sym_3969 θ j) g) := by
  rw [alg_hom_iff_of_scheme_lem]
  induction g using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eq_intCast]; exact intCast_mem _ c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp ((alg_hom_iff_of_scheme_lem _ _).1 (aux_lem_31577 θ i j hx))

private theorem kaehler_matrix_of_derivation_lem {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    {aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)} {E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K}
    (hE : derivationKaehlerMatrixDef aux_sym_1508 E) (u : Fin n → K) :
    E (exteriorPower.ιMulti K n fun i => (u i)⁻¹ • KaehlerDifferential.D k K (u i)) =
      (Matrix.of fun i j => aux_sym_1508 j (u i) / u i).det := by
  rw [AlternatingMap.map_smul_univ, map_smul, hE, smul_eq_mul, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem aux_lem_6637 : auxDef_2489 := by
  intro hCS h_step_46756 h_step_51169 k _ _ V D hD d E hE a ω hω j q
  obtain ⟨x, hx, hreg⟩ := hCS k V D d j q
  have hj : j.val / 2 < V.M + 1 := by have : j.val < 2 * V.M + 1 + 1 := j.isLt; omega
  obtain ⟨x', hx', hxx', aux_sym_446⟩ := h_step_46756 k V x (V.aux_sym_7565 ⟨j / 2, hj⟩).1 hx
  obtain ⟨T, c, u, hc, hu, hsum⟩ := h_step_51169 k V D hD a ω hω x' ⟨j / 2, hj⟩ aux_sym_446 hx'
  have hθ : algebraMap k V.K (d.θ : k) ≠ 0 := (map_ne_zero _).2 (by exact_mod_cast d.fld_1915)
  refine ⟨T, fun τ => algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ, fun τ _ => u τ,
    fun τ => ?_, fun τ _ i => ?_, ?_⟩
  · rw [hreg]
    exact (alg_hom_lem_66 hx _).mul' (of_scheme_lem_514 hxx' (hc τ))
  · obtain ⟨aux_sym_8036, aux_sym_9599, hoff⟩ := hu τ i
    have hf := aeval_of_mvpoly_lem_36 d.θ j hx'
    refine ⟨aux_sym_8036, fun j' => ⟨1, (hreg _).2 ?_, (hreg _).2 ?_⟩⟩ <;> rw [pow_one]
    · exact of_scheme_lem_514 hxx' ((hf (d.g j')).mul' aux_sym_9599)
    · exact of_scheme_lem_514 hxx' (hoff _ (hf (d.g j')) fun z hz h_step_11302 =>
        d.aux_sym_3760 j' z h_step_11302 j (hz.mem_open (V.aux_sym_7565 ⟨j / 2, hj⟩).1.isOpen hx'))
  · have h_step_42058 : (V.coord 0 / V.coord ⟨j / 2, hj⟩) ^ a * E ω =
        ∑ τ, c τ * (Matrix.of fun i l => d.aux_sym_1508 l (u τ i) / u τ i).det := by
      have h := congrArg E hsum
      rw [map_smul, smul_eq_mul, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_smul, smul_eq_mul, kaehler_matrix_of_derivation_lem hE]
    have h0 := V.aux_sym_10820 0
    have hb := V.aux_sym_10820 ⟨j / 2, hj⟩
    change E ω / V.aux_sym_3969 d.θ j ^ a =
      ∑ τ, algebraMap k V.K (((d.θ : k) ^ (j.val % 2)) ^ a)⁻¹ * c τ *
        ∏ _e : Fin 1, (Matrix.of fun i l => d.aux_sym_1508 l (u τ i) / u τ i).det
    simp only [Fin.prod_univ_one, mul_assoc, ← Finset.mul_sum, ← h_step_42058, aux_sym_3969, numberFieldAlgHomDef_18, map_inv₀,
      map_pow]
    field_simp
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

end aux_sym_5167.V.aux_sym_956
