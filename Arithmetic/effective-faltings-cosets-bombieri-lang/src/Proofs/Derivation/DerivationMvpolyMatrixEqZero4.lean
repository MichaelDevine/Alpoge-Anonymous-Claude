module
public import Proofs.Derivation.DerivationMvpolyAlgHomEq6
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {aux_sym_6104 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem mvpoly_sum_eq_zero_of_derivation_lem [CharZero F] (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (aux_sym_10735 : Fin (r + 1) → ι)
    (h_step_24890 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_6692 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_step_20037 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_step_24890 j t * MvPowerSeries.pderiv t f))
    (ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
    (hψ : ∀ f, (ψ f : localizationDef_14 F d) = algebraMap _ (localizationDef_14 F d) (Φ f)) {c : ℕ}
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, AuxNs1037 x w (Q i))
    (h_step_7095 : ∀ i j, ∑ t, h_step_24890 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (D : Derivation (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)) (i : Fin c) :
    ∑ t : T, D (ψ ⟨w t, aux_lem_30403 (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).aux_decl_121 hx hw0 h_step_41654 hw t⟩ = 0 := by
  have hsum := sum_eq_of_derivation_alg_hom_lem_2 hx hw0 h_step_41654 hw ψ (D.restrictScalars F) ⟨Q i, hQ i⟩
  have hconst : ψ ⟨Q i, hQ i⟩ = algebraMap (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
      (algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff (Q i))) :=
    alg_hom_eq_of_mvpoly_sum_lem aux_sym_10735 h_step_24890 Φ h_step_6692 h_step_20037 ψ hψ ⟨Q i, hQ i⟩ fun j => h_step_7095 i j
  simp only [Derivation.coe_restrictScalars] at hsum
  rw [hconst, Derivation.map_algebraMap] at hsum
  exact hsum.symm

theorem eq_of_derivation_mvpoly_lem_6 (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (aux_sym_10735 : Fin (r + 1) → ι)
    (h_step_24890 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, AuxNs1037 x w (h_step_24890 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, h_step_24890 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      sum_lem_79 (hcU j) fun t =>
        (aux_iff_lem_1189.mp f.2).aux_decl_121 hx hw0 h_step_41654 hw t⟩) (j : Fin d) (t : T) :
    Θ j (ψ ⟨w t, aux_lem_30403 (t : ι)⟩) = ψ ⟨h_step_24890 j t, hcU j t⟩ := by
  classical
  rw [hΘ j]
  congr 1
  apply Subtype.ext
  change ∑ s, h_step_24890 j s * MvPowerSeries.pderiv s (w t) = h_step_24890 j t
  have h_step_9536 : ∀ s : T, MvPowerSeries.pderiv s (w t) = if t = s then 1 else 0 := by
    intro s
    rw [h_step_41654 t, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      exact MvPowerSeries.pderiv_X_self
    · exact MvPowerSeries.pderiv_X_of_ne h
  simp only [h_step_9536, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem mvpoly_matrix_ne_zero_of_alg_hom_lem (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (aux_sym_10735 : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, AuxNs1037 x w (Q i))
    (h_step_11976 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0) :
    (Matrix.of fun i j =>
      ψ ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).aux_decl_121 hx hw0 h_step_41654 hw (C (.inl j))⟩).det
      ≠ 0 := by
  let M : Matrix (Fin c) (Fin c) (subalgebraDef_28 x w) := Matrix.of fun i j =>
    ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).aux_decl_121 hx hw0 h_step_41654 hw (C (.inl j))⟩
  have hM : MvPowerSeries.constantCoeff (M.det : MvPowerSeries T F) ≠ 0 := by
    rw [show (M.det : MvPowerSeries T F) = (subalgebraDef_28 x w).val.toRingHom M.det from rfl,
      RingHom.map_det]
    exact h_step_11976
  have aux_sym_8036 : ψ M.det ≠ 0 := by
    intro h0
    have hinv : AuxNs1037 x w (M.det : MvPowerSeries T F)⁻¹ := AuxNs1037.aux_decl_130 hw0 M.det.2 hM
    have hunit : M.det * ⟨_, hinv⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hM)
    have himage := congrArg ψ hunit
    rw [map_mul, h0, zero_mul, map_one] at himage
    exact zero_ne_one himage
  change ((ψ : subalgebraDef_28 x w →+* intermediateFieldAlgHomDef_20 Φ w aux_sym_10735).mapMatrix M).det ≠ 0
  rwa [← RingHom.map_det]

end AuxNs3019.AuxNs4389
