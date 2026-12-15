import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.PolynomialRings.SmoothHypersurfacesMatrixEq16
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties

namespace PolynomialRingsNs138
variable {s n : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L]

theorem witt_subspace_mem_of_submodule_lem (O : ValuationSubring L) (G : PolynomialRingsNs1434 s n L) (hG : ∀ α, G.coeff α ∈ O) (i j : Fin n)
    (α : ConvexMeasureNs106 s n →₀ ℕ) : (∑ l, X (l, j) * pderiv (l, i) G).coeff α ∈ O := by
  classical
  rw [coeff_sum]
  refine sum_mem fun l _ => ?_
  rw [coeff_X_mul']
  split_ifs
  · rw [coeff_pderiv]
    exact mul_mem (hG _) (add_mem (natCast_mem O _) (one_mem O))
  · exact zero_mem O

theorem deriv_coeff_prop_of_matrix_lem (Y : Matrix (Fin n) (Fin n) L) (G : PolynomialRingsNs1434 s n L) (α : ConvexMeasureNs106 s n →₀ ℕ) :
    (derivSumMatrixDef Y G).coeff α = ∑ r : Fin n × Fin n, (∑ l, X (l, r.2) * pderiv (l, r.1) G).coeff α * Y r.1 r.2 := by
  rw [derivSumMatrixDef, Fintype.sum_prod_type, Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, coeff_C_mul, mul_comm]

theorem supp_coeff_mem_of_matrix_lem (D : Derivation k L L) (g : Matrix (Fin n) (Fin n) L) (F : PolynomialRingsNs1434 s n L)
    (γ : ConvexMeasureNs106 s n →₀ ℕ) : (matrixSumMatrixDef_20 g (mvpolyPolySuppDef_76 D F)).coeff γ =
      ∑ β ∈ F.support, (matrixSumMatrixDef_20 g (monomial β (1 : L))).coeff γ * D (F.coeff β) := by
  unfold mvpolyPolySuppDef_76 matrixSumMatrixDef_20
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e : (monomial β (D (F.coeff β)) : PolynomialRingsNs1434 s n L) = D (F.coeff β) • monomial β (1 : L) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, coeff_smul, smul_eq_mul, mul_comm]

end PolynomialRingsNs138

theorem polynomial_rings_eq_lem_3610 : IsCoeffEqPred10 → IsMvpolyPolyMatrixExistsPred160 := by
  classical
  intro artin_galois_le_lem_2234 s n k L _ _ _ O F g I hs hF
  obtain ⟨hg, hc, hd⟩ := hs
  have mem : ∀ P : PolynomialRingsNs1434 s n L, (∀ α, P.coeff α ∈ O) → ∀ α, (matrixSumMatrixDef_20 g.val P).coeff α ∈ O := fun P hP =>
    (artin_galois_le_lem_2234 s n L P).2.2.2.2.2.2.2.2.1 O.toSubring g.val hP fun i j => (hg i j).1
  have hG := mem F hF
  have hm : ∀ β γ : ConvexMeasureNs106 s n →₀ ℕ, (matrixSumMatrixDef_20 g.val (monomial β (1 : L))).coeff γ ∈ O := fun β => mem _ fun α => by
    rw [coeff_monomial]
    split_ifs
    · exact one_mem O
    · exact zero_mem O
  obtain ⟨U, hU, hUT⟩ := SmoothHypersurfaces.ArtinGaloisNs1758.matrix_eq_lem_16 O (matrixDerivCoeffDef_2 I (matrixSumMatrixDef_20 g.val F)) (fun q r => PolynomialRingsNs138.witt_subspace_mem_of_submodule_lem O _ hG r.1 r.2 (I q)) hd
  have supp_coeff_eq_lem_16 : ∀ (D : Derivation k L L) (P : PolynomialRingsNs1434 s n L) (α : ConvexMeasureNs106 s n →₀ ℕ), (mvpolyPolySuppDef_76 D P).coeff α = D (P.coeff α) :=
    fun D P => ((artin_galois_le_lem_2234 s n L P).2.2.2.2.2.2.2.2.2 k D).1
  have d0 : ∀ (D : Derivation k L L) q, (mvpolyPolySuppDef_76 D (matrixSumMatrixDef_20 g.val F)).coeff (I q) = 0 := fun D q => by
    obtain ⟨a, ha⟩ := hc q
    rw [supp_coeff_eq_lem_16, ← ha, Derivation.map_algebraMap]
  have ch : ∀ D : Derivation k L L, mvpolyPolySuppDef_76 D (matrixSumMatrixDef_20 g.val F) =
      matrixSumMatrixDef_20 g.val (mvpolyPolySuppDef_76 D F) + derivSumMatrixDef ((g⁻¹).val * g.val.map D) (matrixSumMatrixDef_20 g.val F) :=
    fun D => ((artin_galois_le_lem_2234 s n L F).2.2.2.2.2.2.2.2.2 k D).2.2.2 g
  have hy : ∀ (D : Derivation k L L) (r : Fin n × Fin n), ((g⁻¹).val * g.val.map D) r.1 r.2 =
      -∑ q, U r q * (matrixSumMatrixDef_20 g.val (mvpolyPolySuppDef_76 D F)).coeff (I q) := fun D =>
    SmoothHypersurfaces.ArtinGaloisNs1758.solve _ U hUT (fun r => ((g⁻¹).val * g.val.map D) r.1 r.2) (fun q => (matrixSumMatrixDef_20 g.val (mvpolyPolySuppDef_76 D F)).coeff (I q))
      fun q => by
        have := d0 D q
        rw [ch, MvPolynomial.coeff_add, PolynomialRingsNs138.deriv_coeff_prop_of_matrix_lem] at this
        exact this
  refine ⟨fun α => ?_, fun D h0 i j => ?_, fun D Y hY => ?_⟩
  · refine ⟨fun β => (matrixSumMatrixDef_20 g.val (monomial β (1 : L))).coeff α - ∑ r : Fin n × Fin n,
      (∑ l, X (l, r.2) * pderiv (l, r.1) (matrixSumMatrixDef_20 g.val F)).coeff α * ∑ q, U r q * (matrixSumMatrixDef_20 g.val (monomial β (1 : L))).coeff (I q),
      fun β => sub_mem (hm β α) (sum_mem fun r _ => mul_mem (PolynomialRingsNs138.witt_subspace_mem_of_submodule_lem O _ hG r.1 r.2 α)
        (sum_mem fun q _ => mul_mem (hU r q) (hm β _))), fun D => ?_⟩
    rw [← supp_coeff_eq_lem_16, ch, MvPolynomial.coeff_add, PolynomialRingsNs138.deriv_coeff_prop_of_matrix_lem]
    simp only [hy, PolynomialRingsNs138.supp_coeff_mem_of_matrix_lem, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    congr 2
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  · have e : (g⁻¹).val * g.val.map D = 0 := by
      ext a b
      have := hy D (a, b)
      rw [h0] at this
      refine this.trans ?_
      simp [matrixSumMatrixDef_20]
    have e2 : g.val.map D = 0 := by
      have : g.val * ((g⁻¹).val * g.val.map D) = g.val.map D := by
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      rw [← this, e, Matrix.mul_zero]
    exact congrFun (congrFun e2 i) j
  · have e : ∀ r : Fin n × Fin n, Y r.1 r.2 = 0 := fun r => by
      have := SmoothHypersurfaces.ArtinGaloisNs1758.solve _ U hUT (fun r => Y r.1 r.2) (fun _ => 0) (fun q => by
        have := d0 D q
        rw [hY, PolynomialRingsNs138.deriv_coeff_prop_of_matrix_lem] at this
        rw [zero_add]
        exact this) r
      simpa using this
    rw [hY]
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [PolynomialRingsNs138.deriv_coeff_prop_of_matrix_lem]
    exact (Finset.sum_eq_zero fun r _ => by rw [e r, mul_zero]).trans (by simp)

end ProjectiveVarieties
