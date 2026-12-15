module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsEqPart3

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_652 (P : PolynomialRingsNs1208 g M) (G : MvPolynomial P.WittSubspaceNs16 ℤ) :
    aeval P.wittSubspaceDef_824 (mvpolyPolyIdealDef_42 ℚ G) = aeval P.wittSubspaceDef_824 G := by
  change aeval P.wittSubspaceDef_824 (map (algebraMap ℤ ℚ) G) = _
  exact aeval_map_algebraMap ℚ _ _

private theorem mvpoly_poly_eq_lem_1660 {τ : Type} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ, mvpolyPolyIdealDef_42 ℚ z = C (N : ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [mvpolyPolyIdealDef_42, map_monomial, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, C (N₂ : ℤ) * z₁ + C (N₁ : ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, e₁, e₂, mvpolyPolyIdealDef_42, map_C, map_C]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring

private theorem witt_subspace_eq_of_mvpoly_poly_lem_380 {τ : Type} (w : τ → ℕ) (m : ℕ)
    (z : MvPolynomial τ ℤ) :
    mvpolyPolyIdealDef_42 ℚ (weightedHomogeneousComponent w m z) = weightedHomogeneousComponent w m (mvpolyPolyIdealDef_42 ℚ z) := by
  ext e
  simp only [mvpolyPolyIdealDef_42, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_14 (P : PolynomialRingsNs1208 g M)
    {k : MvPolynomial P.WittSubspaceNs16 ℚ} (hk : aeval P.wittSubspaceDef_824 k = 0) (m : ℕ) :
    aeval P.wittSubspaceDef_824 (weightedHomogeneousComponent P.mvpolyPolyIdealDef m k) = 0 := by
  obtain ⟨N, hN, z, hz⟩ := mvpoly_poly_eq_lem_1660 k
  have h_step_hyp_21172 : z ∈ P.mvpolyPolyIdealDef_2 := by
    rw [PolynomialRingsNs1208.mvpolyPolyIdealDef_2, RingHom.mem_ker, ← polynomial_rings_eq_of_mvpoly_poly_lem_652, hz, map_mul, hk, mul_zero]
  have h := P.witt_subspace_mem_of_mvpoly_poly_lem_38 h_step_hyp_21172 m
  rw [PolynomialRingsNs1208.mvpolyPolyIdealDef_2, RingHom.mem_ker, ← polynomial_rings_eq_of_mvpoly_poly_lem_652, witt_subspace_eq_of_mvpoly_poly_lem_380, hz,
    weightedHomogeneousComponent_C_mul, map_mul, aeval_C] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact (map_ne_zero (algebraMap ℚ (WittSubspaceStruct322 g))).mpr (Nat.cast_ne_zero.mpr hN.ne')

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_44 {τ : Type} {w : τ → ℕ} {T : MvPolynomial τ ℚ} {d : ℕ}
    (hT : T.IsWeightedHomogeneous w d) (hd : 0 < d) (y : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w 0 (T * y) = 0 := by
  classical
  ext e
  have hz : (0 : MvPolynomial τ ℚ).coeff e = 0 := by simp
  rw [coeff_weightedHomogeneousComponent, hz, coeff_mul]
  split_ifs with he
  · refine Finset.sum_eq_zero fun matrixLinearDef_184 hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : T.coeff matrixLinearDef_184.1 = 0
    · rw [ha, zero_mul]
    · have h1 : Finsupp.weight w matrixLinearDef_184.1 = d := hT ha
      have h2 : Finsupp.weight w matrixLinearDef_184.1 + Finsupp.weight w matrixLinearDef_184.2 = 0 := by rw [← map_add, hab, he]
      omega
  · rfl

private theorem witt_subspace_prop_lem_918 (P : PolynomialRingsNs1208 g M)
    (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) :
    (mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := P.η) σ₀)).IsWeightedHomogeneous P.mvpolyPolyIdealDef (4 ^ g) := by
  have h := IsWeightedHomogeneous.prod (w := P.mvpolyPolyIdealDef) Finset.univ
    (fun s => (X (Sum.inl (σ₀ s)) : MvPolynomial P.WittSubspaceNs16 ℚ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℚ P.mvpolyPolyIdealDef (Sum.inl (σ₀ s))
  have hcard : Fintype.card (CoreArithmeticNs3768 g 2) = 4 ^ g := by
    simp only [CoreArithmeticNs3768, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] at h
  simpa [mvpolyPolyDef_688, mvpolyPolyIdealDef_42, map_prod] using h

theorem witt_subspace_prop_of_mvpoly_poly_lem_204 {P : PolynomialRingsNs1208 g M} {m : ℕ} (f : Fin m → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hf : ∀ j, f j ∈ P.mvpolyPolyIdealDef_2) (h_mem_hyp_2074 : ∀ F ∈ P.mvpolyPolyIdealDef_2, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) (n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ)
    (hreg : ∀ x, mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_1282 (η := P.η) n) * x ∈ mvpolyPolyIdealDef_46 P f σ₀ → x ∈ mvpolyPolyIdealDef_46 P f σ₀) :
    sumDef_478 M n ≠ 0 := by
  intro h0
  have hch : mvpolyPolyDef_1282 (η := P.η) n ∈ P.mvpolyPolyIdealDef_2 := by
    rw [PolynomialRingsNs1208.mvpolyPolyIdealDef_2, RingHom.mem_ker, P.witt_subspace_prop_lem_818, h0, map_zero]
  obtain ⟨N, hN, h_step_hyp_31338⟩ := h_mem_hyp_2074 _ hch
  have h1 : mvpolyPolyIdealDef_42 ℚ (N • mvpolyPolyDef_1282 (η := P.η) n) ∈ mvpolyPolyIdealDef_46 P f σ₀ := by
    have h := Ideal.mem_map_of_mem (mvpolyPolyIdealDef_42 ℚ) h_step_hyp_31338
    rw [Ideal.map_span] at h
    refine Ideal.span_mono ?_ h
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨some j, rfl⟩
  rw [map_nsmul] at h1
  have h2 := Submodule.smul_of_tower_mem _ ((N : ℚ)⁻¹) h1
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN.ne')] at h2
  have matrix_linear_le_lem_796 : (1 : MvPolynomial P.WittSubspaceNs16 ℚ) ∈ mvpolyPolyIdealDef_46 P f σ₀ := hreg 1 (by rwa [mul_one])
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp matrix_linear_le_lem_796
  rw [Fintype.sum_option] at hc
  have hw := congrArg (fun p => aeval P.wittSubspaceDef_824 (weightedHomogeneousComponent P.mvpolyPolyIdealDef 0 p)) hc
  simp only [map_add, map_sum] at hw
  rw [(isWeightedHomogeneous_one (R := ℚ) P.mvpolyPolyIdealDef).weightedHomogeneousComponent_same, map_one] at hw
  have hT : weightedHomogeneousComponent P.mvpolyPolyIdealDef 0
      (c none * Option.elim none (mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := P.η) σ₀)) fun j => mvpolyPolyIdealDef_42 ℚ (f j)) = 0 := by
    rw [Option.elim_none, mul_comm]
    exact witt_subspace_eq_zero_of_mvpoly_poly_lem_44 (witt_subspace_prop_lem_918 P σ₀)
      (by positivity) _
  have matrix_eq_zero_lem_168 : ∀ j, aeval P.wittSubspaceDef_824 (weightedHomogeneousComponent P.mvpolyPolyIdealDef 0
      (c (some j) * Option.elim (some j) (mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := P.η) σ₀)) fun j => mvpolyPolyIdealDef_42 ℚ (f j))) = 0 := by
    intro j
    refine witt_subspace_eq_zero_of_mvpoly_poly_lem_14 P ?_ 0
    rw [Option.elim_some, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_652, RingHom.mem_ker.mp (hf j), mul_zero]
  simp only [hT, map_zero, zero_add, matrix_eq_zero_lem_168, Finset.sum_const_zero] at hw
  exact one_ne_zero hw.symm

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
