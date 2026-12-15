import Proofs.WittSubspace.RelativeFormDefsCoeff90

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial Arithmetic2.One Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

namespace PolynomialRingsNs228

theorem polynomial_rings_eq_of_mvpoly_poly_lem_164 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A) (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_718 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_164, h, map_smul]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_310 {k : Type} [Field k] [CharZero k] {d n m : ℕ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = ((n : ℚ) ^ m) • f) (y : Fin d → k) :
    aeval y q = (n : k) ^ m * aeval y f := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_718 h, Algebra.smul_def, map_pow, map_natCast]

theorem deriv_eq_of_mvpoly_poly_lem_92 {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem coeff_eq_of_mvpoly_poly_lem_302 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  funext l
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem polynomial_rings_le_lem_1816 (d : ℕ) : 2 * (d + 1).factorial ≤ wittSubspaceDef_38 d := by
  unfold wittSubspaceDef_38
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end PolynomialRingsNs228

open PolynomialRingsNs228 in
theorem polynomial_rings_eq_lem_986 : PolynomialRingsNs228 := by
  intro hS hG d
  set 𝒮 := linearRecurrenceDef_122 (X : Fin d → MvPolynomial (Fin d) ℚ) with h_mem_hyp_212
  have log_height_finrank_log_le_lem_8 : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, ConvexMeasurePermNs 2 (wittSubspaceDef_38 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, ConvexMeasurePermNs 2 (wittSubspaceDef_38 d) F ∧
      F.map (Int.castRingHom ℚ) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • 𝒮.get i :=
    fun i => by simpa using (log_height_finrank_log_le_lem_8.2 _ (List.get_mem _ _)).2
  choose ξ h_step_hyp_62314 hξ using hF
  refine ⟨𝒮.length, ξ, log_height_finrank_log_le_lem_8.1.trans (polynomial_rings_le_lem_1816 d), fun i => h_step_hyp_62314 i, ?_⟩
  intro k F _ _ _ _ _ x₀ s v hd h0 h1 core_arithmetic_eq_lem_15176 h_mem_hyp_3662
  set a := coeffDef_90 k d x₀
  set c : k := (d.factorial : k) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG k F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 core_arithmetic_eq_lem_15176 ?_ ?_
  · intro cc
    obtain ⟨γ, h_le_hyp_8336, hγ⟩ := h_mem_hyp_3662 cc
    refine ⟨γ, h_le_hyp_8336, ?_⟩
    intro g hg hg0
    have h_step_hyp_55442 : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries k) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [h_mem_hyp_212, ← hS.1, ← h_step_hyp_55442]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have matrix_linear_exists_lem_288 : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (h_le_hyp_8336 l).1.symm
    have witt_subspace_eq_zero_lem_174 : aeval a (ξ i) = 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_310 (hξ i), matrix_linear_exists_lem_288, ← coeff_eq_of_mvpoly_poly_lem_302, hg0, mul_zero]
    have h := hγ i witt_subspace_eq_zero_lem_174
    rw [show aeval γ (ξ i) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • aeval γ (𝒮.get i) by
      convert polynomial_rings_eq_of_mvpoly_poly_lem_718 (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)))
  · intro f hf core_arithmetic_eq_zero_lem_46
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * aeval a (𝒮.get i) := polynomial_rings_eq_of_mvpoly_poly_lem_310 (hξ i) a
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc core_arithmetic_eq_zero_lem_46⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * aeval a (pderiv l (𝒮.get i)) := fun l =>
      polynomial_rings_eq_of_mvpoly_poly_lem_310 (deriv_eq_of_mvpoly_poly_lem_92 (hξ i) l) a
    simp only [Matrix.of_apply, hx, hd', polynomialRingsDef_630, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end Arithmetic2.RelativeForm
