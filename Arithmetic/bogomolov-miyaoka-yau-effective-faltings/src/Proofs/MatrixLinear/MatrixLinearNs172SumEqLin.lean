module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.MatrixLinear.MatrixLinearNs2620LinIndep88
public import Proofs.ArtinGalois.LogCotangentPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs172
open MvPolynomial

theorem sum_eq_of_lin_indep_lem {k : Type} [Field k] {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) :
    ∃ lam : Fin g → Fin n → k, ∀ i j, ∑ a, e i a * lam a j = if i = j then 1 else 0 := by
  classical
  let f : (Fin n → k) →ₗ[k] (Fin g → k) := Fintype.linearCombination k e
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.1 he c (by simpa [f, Fintype.linearCombination_apply] using hc) i
  obtain ⟨g', hg'⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun a j => g' (Pi.single a 1) j, fun i j => ?_⟩
  have h1 : e i = ∑ a, e i a • (Pi.single a (1 : k) : Fin g → k) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : e i = f (Pi.single i 1) := by
    simp [f, Fintype.linearCombination_apply, Pi.single_apply]
  have h3 : g' (e i) = Pi.single i 1 := by
    rw [h2, ← LinearMap.comp_apply, hg', LinearMap.id_apply]
  have h4 : ∑ a, e i a * g' (Pi.single a 1) j = g' (e i) j := by
    conv_rhs => rw [h1]
    simp [map_sum, map_smul, Finset.sum_apply]
  rw [h4, h3, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ζ : Fin (r + 1) → K}

theorem sum_eq_of_mvpoly_poly_lem_94 (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ζ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_mem_hyp_2364 : ζ b ≠ 0) (d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    (D : Derivation k K K) (l : Fin (r + 1)) :
    D (ζ l / ζ b) = ∑ a, ω.value_2 a b (fun m => ζ m / ζ b) D * aeval (fun m => ζ m / ζ b) (d a l) := by
  classical
  set ζ' : Fin (r + 1) → K := fun m => ζ m / ζ b with hζ'
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ζ' = (ζ b)⁻¹ • ζ := funext fun m => by simp [ζ', div_eq_inv_mul]
  have h_le_hyp_178 : ω.IsAbelianHeightsEqZeroPred8 b ζ' := by
    refine ⟨hb, by simp [ζ', h_mem_hyp_2364], fun i => ?_⟩
    obtain ⟨e, he⟩ := hρ i
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 he, Φ.mvpolyPolyCardDef_18.2.2 i, mul_zero]
  obtain ⟨P, hP⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ Φ.mvpolyPolyCardDef_18.2.2
    ⟨o, Φ.mvpolyPolyCardDef_18.1, by rw [Φ.mvpolyPolyCardDef_18.2.1]; exact one_ne_zero⟩
  have hP' : P.ConvexMeasureNs74 ζ' := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]
    exact hP.smul (inv_ne_zero h_mem_hyp_2364)
  have zmodDef_48 : ∀ i a, ω.value_2 a b ζ' (Φ.D i) = algebraMap k K (Φ.e i a) := fun i a =>
    (PolynomialRingsNs1216.polynomial_rings_eq_lem_2036 hρ hP' hP h_le_hyp_178 Φ.mvpolyPolyCardDef_18 a (Φ.D i)).trans (Φ.tensor_liouville_eq_lem_180 i a)
  let W : Fin (r + 1) → K := fun m =>
    (if m = l then 1 else 0) - ∑ a, aeval ζ' (ω.c a b m) * aeval ζ' (d a l)
  have hR : ∀ Δ : Derivation k K K,
      Δ (ζ' l) - ∑ a, ω.value_2 a b ζ' Δ * aeval ζ' (d a l) = ∑ m, W m * Δ (ζ' m) := by
    intro Δ
    simp only [W, PolynomialRingsNs1216.value_2, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have h_integrable_hyp_56 : ∀ i, ∑ m, W m * Φ.D i (ζ' m) = 0 := by
    intro i
    rw [← hR, sub_eq_zero]
    simp only [zmodDef_48]
    exact (hd i l).symm
  have hΔ : ∀ t, D t = ∑ i, Φ.D.repr D i * Φ.D i t := fun t => by
    have h := congrArg (fun D' : Derivation k K K => (D' : K →ₗ[k] K) t) (Φ.D.sum_repr D)
    simp only [Derivation.coe_sum_linearMap, LinearMap.sum_apply,
      Derivation.coe_smul_linearMap, LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul] at h
    exact h.symm
  rw [← sub_eq_zero, hR]
  simp only [hΔ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := h_integrable_hyp_56 i
  calc ∑ m, W m * (Φ.D.repr D i * Φ.D i (ζ' m)) = Φ.D.repr D i * ∑ m, W m * Φ.D i (ζ' m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = 0 := by rw [this, mul_zero]

theorem sum_eq_of_mvpoly_poly_lem_70 [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ζ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_mem_hyp_2364 : ζ b ≠ 0) (d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {M : Type} [Field M] [Algebra k M] (κ : K →ₐ[k] M) (Δ : Derivation k M M) (l : Fin (r + 1)) :
    Δ (κ (ζ l / ζ b)) = ∑ a, ω.value_2 a b (fun m => κ (ζ m / ζ b)) Δ * aeval (fun m => κ (ζ m / ζ b)) (d a l) := by
  classical
  letI : Algebra K M := κ.toRingHom.toAlgebra
  haveI : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq fun c => (κ.commutes c).symm
  obtain ⟨n, y, hy⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (E := k) (C := K) (K := K) Φ.adjoin
  obtain ⟨bas, artin_galois_eq_lem_1764⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (E := k) (C := K) (K := K) hy
  have matrix_linear_eq_lem_5150 : ∀ m, Δ (κ (ζ m / ζ b)) = ∑ s, Δ (κ (y s)) * κ (bas s (ζ m / ζ b)) := fun m =>
    MatrixLinearNs2620.sum_eq_lem_2600 (E := k) (L := K) (M := M) hy (fun s => bas s) artin_galois_eq_lem_1764 Δ _
  have hK := fun s => sum_eq_of_mvpoly_poly_lem_94 hρ Φ hb h_mem_hyp_2364 d hd (bas s)
  have hc : ∀ p : MvPolynomial (Fin (r + 1)) k,
      aeval (fun m => κ (ζ m / ζ b)) p = κ (aeval (fun m => ζ m / ζ b) p) := fun p =>
    MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 κ _ p
  have zmodDef_48 : ∀ a, ω.value_2 a b (fun m => κ (ζ m / ζ b)) Δ =
      ∑ s, Δ (κ (y s)) * κ (ω.value_2 a b (fun m => ζ m / ζ b) (bas s)) := by
    intro a
    simp only [PolynomialRingsNs1216.value_2, matrix_linear_eq_lem_5150, hc, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m _ => by ring
  rw [matrix_linear_eq_lem_5150, Finset.sum_congr rfl fun s _ => by rw [hK s l]]
  simp only [zmodDef_48, hc, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring

end Corollaries.LogCotangent.MatrixLinearNs172
