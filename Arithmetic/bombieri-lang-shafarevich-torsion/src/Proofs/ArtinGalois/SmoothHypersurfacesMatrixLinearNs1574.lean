import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.ArtinGalois.ArtinGaloisNs2270PolyEqMvpoly
set_option autoImplicit false

namespace SmoothHypersurfaces
open NumberField Module SmoothHypersurfaces.ArtinGaloisNs2270

theorem MatrixLinearNs1574 : PrimeSpectrumIdealValStruct2 → AbelianHeightsStruct226 → WittSubspaceNs276 → NormAbsStruct2 → PolynomialRingsNs70 := by
  intro absDef_184 cont_sum_eq_lem_2 mvpolyPolyIdealDef_142 ta n r
  obtain ⟨c, hc⟩ := cont_sum_eq_lem_2 n r
  refine ⟨2 * c * r * r, fun K L _ _ _ _ _ galois_mem_lem_4 g b N B hr matrix_linear_eq_lem_4104 MatrixLinearNs996 co hO => ?_⟩
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  have := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨γ, hγ⟩ := hc K L g hr
  have k := fun z i j => hγ (fun l => Algebra.trace K L (z * (g⁻¹).val i l)) j
  simp only [poly_eq_of_mvpoly_lem_166, mvpoly_poly_eq_lem_1896, Algebra.trace_trace] at k
  have derivDef_58 : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ l j, (discr K : L) * algebraMap K L (γ.val l j) ∈ O := fun O o l j => by
    obtain ⟨e, he⟩ := deriv_norm_eventually_lem fun m => (absDef_184.1 L N (g.val l m) MatrixLinearNs996).1 fun O o => (hO O o l m).1
    have a := artin_galois_exists_lem_60 (algebraMap K L) (mvpolyPolyIdealDef_142 K ((N : K) ^ e * γ.val l j) fun w hw => by
      have q := (hγ (Pi.single l (w * (N : K) ^ e)) j).1 fun m => by
        rw [sum_prod_eq_lem_184 (algebraMap K L) l _ fun l => g.val l m, map_mul, map_pow, map_natCast, mul_assoc]
        exact (artin_galois_exists_lem_60 _ hw).mul (he m)
      exact q.imp fun t u => (congrArg _ ((mul_assoc _ _ _).symm.trans (sum_prod_eq_lem_184 (RingHom.id K) l _ fun l => γ.val l j).symm)).trans u).1
    rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, mul_left_comm] at a
    exact (absDef_184.1 L N _ MatrixLinearNs996).2 ⟨e, a⟩ O o
  obtain ⟨γ', h'⟩ := matrix_eq_lem_1402 (L := L) γ (s := ((finrank ℚ L * N : ℕ) : K) * ((discr K : K) * b)) (mul_ne_zero (Nat.cast_ne_zero.2 (mul_pos finrank_pos MatrixLinearNs996).ne')
    (mul_ne_zero (Int.cast_ne_zero.2 (discr_ne_zero K)) (Nat.cast_ne_zero.2 matrix_linear_eq_lem_4104.ne')))
  refine ⟨γ', fun i j => ?_⟩
  rw [h', map_mul, map_mul, map_natCast, map_natCast, map_intCast, mul_assoc ((finrank ℚ L * N : ℕ) : L), mul_assoc (discr K : L)]
  refine ⟨(mvpolyPolyIdealDef_142 L _ fun z hz => ?_).2 N galois_mem_lem_4 fun O o => ?_, fun e => size e _ hr (ta L _ _ (fun z A hz => ?_) e)⟩
  · rw [← mul_assoc, ← mul_assoc]
    refine (k _ i j).1 fun m => IsIntegral.sum _ fun σ _ => artin_galois_exists_lem_60 (σ : L →+* L) ?_
    rw [mul_assoc]
    exact (hz.mul (artin_galois_eq_lem_5622 _)).mul (co σ.symm i m).1
  · rw [mul_left_comm, Matrix.mul_apply, Finset.mul_sum]
    refine mul_mem (natCast_mem O b) (sum_mem fun l _ => ?_)
    rw [mul_left_comm]
    exact mul_mem (hO O o i l).2 (derivDef_58 O o l j)
  · exact ((k z i j).2 _ fun e m => artin_galois_le_lem_16 hr hz (fun σ => (co σ.symm i m).2) e).trans_eq (by ring)
end SmoothHypersurfaces
