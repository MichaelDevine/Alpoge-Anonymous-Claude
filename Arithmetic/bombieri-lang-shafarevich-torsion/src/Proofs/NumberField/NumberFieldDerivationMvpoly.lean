import Proofs.NumberField.NumberFieldPlaceDerivation2

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs1471
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {σ τ : Type} (d : ℕ)

def mvpolyFinsetSumDef_10 (n : ℕ) (s : σ) (v : τ) : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ :=
  X (.inr v) ^ n + ∑ k ∈ Finset.univ.filter (fun k : Fin d => (k : ℕ) < n), X (.inl (s, k)) * X (.inr v) ^ (k : ℕ)

theorem aux_lem_4722 (hB : AuxNs3435) {n : ℕ} (hn : n ≤ d) (s : σ) (v : τ) :
    aux_sym_388 (2 * d + 1) (mvpolyFinsetSumDef_10 d n s v) := by
  have mono : ∀ {g g' : ℕ} {P : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ}, g ≤ g' → aux_sym_388 g P → aux_sym_388 g' P :=
    fun h hP => (hB _ Unit _ _ _ 0).1 h hP
  have hX : ∀ i, aux_sym_388 1 (X i : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := (hB _ Unit 0 0 0 0).2.2.1
  have aux_sym_5406 : ∀ {g : ℕ} {P : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ}, aux_sym_388 g P → ∀ k, aux_sym_388 (k * g) (P ^ k) :=
    fun hP => (hB _ Unit _ 0 _ 0).2.2.2.2.2.2.2.1 hP
  have hxv : ∀ k, aux_sym_388 k (X (.inr v) ^ k : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := fun k => by
    simpa using aux_sym_5406 (hX (.inr v)) k
  have h_step_12338 : ∀ k : Fin d, aux_sym_388 d (X (.inl (s, k)) * X (.inr v) ^ (k : ℕ) : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) :=
    fun k => mono (by omega) ((hB _ Unit 1 k _ _).2.2.2.2.2.2.1 (hX _) (hxv k))
  have hsum := ((hB ((σ × Fin d) ⊕ τ) (Fin d) d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Finset.univ.filter fun k : Fin d => (k : ℕ) < n) _ fun k _ => h_step_12338 k).1
  have hcard : (Finset.univ.filter fun k : Fin d => (k : ℕ) < n).card ≤ d :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h1 : aux_sym_388 (2 * d) (X (.inr v) ^ n : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := mono (by omega) (hxv n)
  exact (hB _ Unit (2 * d) 0 _ _).2.2.2.2.2.1 h1 (mono (by omega) hsum)

theorem mvpoly_eq_zero_lem_41 (n : ℕ) (s : σ) {u v : τ} (h : u ≠ v) : pderiv (.inr u) (mvpolyFinsetSumDef_10 d n s v) = 0 := by
  classical
  simp [mvpolyFinsetSumDef_10, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X, Ne.symm h]

theorem finset_sum_lt_lem_2 {M : Type} [AddCommMonoid M] {n : ℕ} (hn : n ≤ d) (g : ℕ → M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin d => (k : ℕ) < n), g k = ∑ i ∈ Finset.range n, g i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < n then g i else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem poly_finrank_eq_zero_lem_2 (x : σ → F) (s : σ) (v : τ) (w : τ → F) (hw : w v = x s) :
    aeval (Sum.elim (fun k : σ × Fin (Module.finrank ℚ F) => algebraMap ℚ F ((minpoly ℚ (x k.1)).coeff k.2)) w)
      (mvpolyFinsetSumDef_10 (Module.finrank ℚ F) (minpoly ℚ (x s)).natDegree s v) = 0 := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (x s))
  have hn := minpoly.natDegree_le (A := ℚ) (x s)
  have h0 := minpoly.aeval ℚ (x s)
  rw [hm.as_sum] at h0
  simp only [mvpolyFinsetSumDef_10, map_add, map_sum, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, hw]
  rw [finset_sum_lt_lem_2 _ hn (fun k => algebraMap ℚ F ((minpoly ℚ (x s)).coeff k) * x s ^ k)]
  simpa [Polynomial.aeval_def, Polynomial.eval₂_finsetSum] using h0

theorem mvpoly_poly_ne_zero_lem_23 (x : σ → F) (s : σ) (v : τ) (w : τ → F) (hw : w v = x s) :
    aeval (Sum.elim (fun k : σ × Fin (Module.finrank ℚ F) => algebraMap ℚ F ((minpoly ℚ (x k.1)).coeff k.2)) w)
      (pderiv (.inr v) (mvpolyFinsetSumDef_10 (Module.finrank ℚ F) (minpoly ℚ (x s)).natDegree s v)) ≠ 0 := by
  classical
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (x s))
  have hn := minpoly.natDegree_le (A := ℚ) (x s)
  have hsep := (Algebra.IsSeparable.isSeparable ℚ (x s)).aeval_derivative_ne_zero (minpoly.aeval ℚ (x s))
  rw [hm.as_sum] at hsep
  simp only [mvpolyFinsetSumDef_10, map_add, map_sum, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X, Pi.single_apply]
  simp [hw]
  rw [finset_sum_lt_lem_2 _ hn (fun k => ((minpoly ℚ (x s)).coeff k : F) * ((k : F) * x s ^ (k - 1)))]
  simp [Polynomial.derivative_X_pow] at hsep
  convert hsep using 3

end aux_sym_5167.V.AuxNs1303.AuxNs1471
