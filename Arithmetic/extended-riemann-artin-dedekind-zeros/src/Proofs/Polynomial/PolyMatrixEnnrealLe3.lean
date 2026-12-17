module

public import Proofs.Polynomial.PolyMatrixFinset16
public import Proofs.Polynomial.PolyMatrixIdealLe
public import Proofs.Polynomial.PolyMatrixDetEq21
public import Proofs.Polynomial.PolyMatrixDetNeZero3
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq8

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs2875

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial
open scoped ENNReal

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem aux_le_lem_4858 {𝔟 : AuxNs4727 A.M} (h_step_1602 : 𝔟.AuxNs586) : 0 ≤ 𝔟.aux_sym_332 := by
  have h := aux_sym_3844.aux_le_lem_9167 (𝔟.aux_sym_3864 (1 : Matrix (Fin 2) (Fin 2) ℚ) 1)
  rw [AuxNs4727.aux_eq_lem_8157 𝔟 (by simp) 1] at h
  simpa using h

theorem eq_of_poly_lem_102 (r : ℤ[X]) (b : ℕ) :
    aux_sym_9362 ℚ (polyMatrixCoeffDef_3 r b b) = polyMatrixCoeffDef_3 (r.map (Int.castRingHom ℚ)) b b :=
  eq_of_poly_ring_hom_lem_10 (Int.castRingHom ℚ) r b b

theorem ennreal_nnreal_le_of_poly_lem (ℓ : Nat.Primes) {𝔟 : AuxNs4727 A.M} (h_step_1602 : 𝔟.AuxNs586) {b : ℕ} (m : Fin k)
    {I : (A.pl ℓ).T.Sub (Fin b)} (hI : I ∈ (A.pl ℓ).T.C (Fin b)) (hIJ : I ≤ auxDef_12528 F ℓ 𝔟 b m)
    (p q f' : ℤ[X]) (hp : p.coeff 0 ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (hqf : ∀ j < b, (q * f').coeff j = if j = 0 then c else 0) :
    (A.pl ℓ).T.rel (auxDef_12528 F ℓ 𝔟 b m)
        ((I ⊔ (auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 q b b)).map (polyMatrixCoeffDef_3 p b b)) ≤
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.aux_sym_332)) +
        (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.aux_sym_332 - (A.pl ℓ).T.aux_sym_332 I) := by
  have hg := AuxNs2610.det_ne_zero_lem_54 F m
  have h_step_15218 : (A.pl ℓ).T.AuxNs94 (auxDef_12528 F ℓ 𝔟 b m) := (A.fld_288 ℓ _).1
  have hJC : auxDef_12528 F ℓ 𝔟 b m ∈ (A.pl ℓ).T.C (Fin b) := h_step_15218.1
  have hlg : aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 (F.E.g m) b) = b * 𝔟.aux_sym_332 := AuxNs4727.aux_eq_lem_8157 𝔟 hg b
  have h_step_7365 : (A.pl ℓ).T.aux_sym_332 (auxDef_12528 F ℓ 𝔟 b m) = b * 𝔟.aux_sym_332 := by
    rw [← hlg]
    exact (A.fld_288 ℓ _).2
  have hstab : ∀ r : ℤ[X], (auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 r b b) ≤ auxDef_12528 F ℓ 𝔟 b m := fun r =>
    (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone (by
      rw [eq_of_poly_lem_102]
      exact AuxNs4727.aux_lem_29262 𝔟 hg _ b))
  have h_step_47478 : polyMatrixCoeffDef_3 q b b * polyMatrixCoeffDef_3 f' b b = c • (1 : Matrix (Fin b) (Fin b) ℤ) := by
    rw [← Loc.AuxNs1430.AuxNs196.eq_of_poly_lem_155, ← Loc.AuxNs1430.AuxNs196.matrix_eq_lem_294]
    exact Loc.AuxNs1430.AuxNs196.eq_of_poly_coeff_lem_4 fun j hj => by rw [hqf j hj, Polynomial.coeff_C]
  have h_step_38512 : (A.pl ℓ).T.aux_sym_9569 (padicValInt ℓ c : ℕ) (auxDef_12528 F ℓ 𝔟 b m) ≤
      (auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 q b b) := by
    rw [← A.aux_lem_13515 ℓ _ hJC c hc, ← h_step_47478, ← AuxStruct26.Sub.aux_eq_lem_195]
    exact AuxStruct26.Sub.aux_lem_91 _ (hstab f')
  have hX : ((𝔟.aux_sym_3864 (F.E.g m) b).map (aux_sym_9362 ℚ (polyMatrixCoeffDef_3 (Polynomial.X : ℤ[X]) b b)) :
      A.M.Sub (Fin b)) ≤ 𝔟.aux_sym_3864 (F.E.g m) b := by
    rw [AuxNs2610.poly_eq_lem_99]
    exact AuxNs4727.aux_lem_29262 𝔟 hg _ b
  have h1 := AuxStruct318.aux_le_lem_7259 (A.pl ℓ).T.toAuxStruct318 (auxDef_12528 F ℓ 𝔟 b m)
    ((auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 p b b))
    ((I ⊔ (auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 q b b)).map (polyMatrixCoeffDef_3 p b b))
  have h2 := AuxStruct318.aux_le_lem_1306 (A.pl ℓ).T.toAuxStruct318 (polyMatrixCoeffDef_3 p b b) (auxDef_12528 F ℓ 𝔟 b m)
    (I ⊔ (auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 q b b))
  have h3 : (A.pl ℓ).T.rel (auxDef_12528 F ℓ 𝔟 b m) ((auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 p b b)) =
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.aux_sym_332)) := by
    rw [← hlg]
    exact ennreal_coeff_of_poly_lem_2 ℓ hX hp
  have h4 : (A.pl ℓ).T.rel (auxDef_12528 F ℓ 𝔟 b m) (I ⊔ (auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 q b b)) ≤
      (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.aux_sym_332 - (A.pl ℓ).T.aux_sym_332 I) := by
    refine (AuxNs5911.aux_le_lem_9646 _ (sup_le_sup_left h_step_38512 I)).trans ?_
    refine (aux_le_lem_2913 _ hI hJC hIJ _).trans (le_of_eq ?_)
    rw [ennreal_eq_lem _ hI h_step_15218 hIJ, h_step_7365]
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add (le_of_eq h3) (h2.trans h4)

end aux_sym_10207.aux_sym_4778.AuxNs2875
