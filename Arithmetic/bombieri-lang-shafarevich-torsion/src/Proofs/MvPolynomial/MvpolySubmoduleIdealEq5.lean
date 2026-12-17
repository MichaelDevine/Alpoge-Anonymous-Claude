module
public import Proofs.MvPolynomial.MvpolyIdealRingHomEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_sym_5394 (P : AuxNs3551 g M) (G : MvPolynomial P.AuxNs73 ℤ) :
    aeval P.auxDef_10981 (aux_sym_1546 ℚ G) = aeval P.auxDef_10981 G := by
  change aeval P.auxDef_10981 (map (algebraMap ℤ ℚ) G) = _
  exact aeval_map_algebraMap ℚ _ _

private theorem mvpoly_lt_lem_9 {τ : Type} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ, aux_sym_1546 ℚ z = C (N : ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [aux_sym_1546, map_monomial, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, C (N₂ : ℤ) * z₁ + C (N₁ : ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, e₁, e₂, aux_sym_1546, map_C, map_C]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring

private theorem eq_of_mvpoly_lem_235 {τ : Type} (w : τ → ℕ) (m : ℕ)
    (z : MvPolynomial τ ℤ) :
    aux_sym_1546 ℚ (weightedHomogeneousComponent w m z) = weightedHomogeneousComponent w m (aux_sym_1546 ℚ z) := by
  ext e
  simp only [aux_sym_1546, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem aeval_eq_zero_of_mvpoly_lem_18 (P : AuxNs3551 g M)
    {k : MvPolynomial P.AuxNs73 ℚ} (hk : aeval P.auxDef_10981 k = 0) (m : ℕ) :
    aeval P.auxDef_10981 (weightedHomogeneousComponent P.aux_sym_257 m k) = 0 := by
  obtain ⟨N, hN, z, hz⟩ := mvpoly_lt_lem_9 k
  have h_step_18726 : z ∈ P.aux_decl_323 := by
    rw [AuxNs3551.aux_decl_323, RingHom.mem_ker, ← aux_sym_5394, hz, map_mul, hk, mul_zero]
  have h := P.mem_of_mvpoly_lem_28 h_step_18726 m
  rw [AuxNs3551.aux_decl_323, RingHom.mem_ker, ← aux_sym_5394, eq_of_mvpoly_lem_235, hz,
    weightedHomogeneousComponent_C_mul, map_mul, aeval_C] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact (map_ne_zero (algebraMap ℚ (aux_sym_10545 g))).mpr (Nat.cast_ne_zero.mpr hN.ne')

private theorem eq_zero_of_mvpoly_lem_21 {τ : Type} {w : τ → ℕ} {T : MvPolynomial τ ℚ} {d : ℕ}
    (hT : T.IsWeightedHomogeneous w d) (hd : 0 < d) (y : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w 0 (T * y) = 0 := by
  classical
  ext e
  have hz : (0 : MvPolynomial τ ℚ).coeff e = 0 := by simp
  rw [coeff_weightedHomogeneousComponent, hz, coeff_mul]
  split_ifs with he
  · refine Finset.sum_eq_zero fun aux_sym_1303 hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : T.coeff aux_sym_1303.1 = 0
    · rw [ha, zero_mul]
    · have h1 : Finsupp.weight w aux_sym_1303.1 = d := hT ha
      have h2 : Finsupp.weight w aux_sym_1303.1 + Finsupp.weight w aux_sym_1303.2 = 0 := by rw [← map_add, hab, he]
      omega
  · rfl

private theorem aux_lem_29897 (P : AuxNs3551 g M)
    (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M) :
    (aux_sym_1546 ℚ (mvpolyProdDef_11 (η := P.η) σ₀)).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g) := by
  have h := IsWeightedHomogeneous.prod (w := P.aux_sym_257) Finset.univ
    (fun s => (X (Sum.inl (σ₀ s)) : MvPolynomial P.AuxNs73 ℚ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℚ P.aux_sym_257 (Sum.inl (σ₀ s))
  have hcard : Fintype.card (aux_sym_10374 g 2) = 4 ^ g := by
    simp only [aux_sym_10374, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] at h
  simpa [mvpolyProdDef_11, aux_sym_1546, map_prod] using h

theorem ne_zero_of_mvpoly_ideal_lem_3 {P : AuxNs3551 g M} {m : ℕ} (f : Fin m → MvPolynomial P.AuxNs73 ℤ)
    (hf : ∀ j, f j ∈ P.aux_decl_323) (h_step_26873 : ∀ F ∈ P.aux_decl_323, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M) (n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ)
    (hreg : ∀ x, aux_sym_1546 ℚ (mvpolySumDef_42 (η := P.η) n) * x ∈ mvpolyIdealDef_10 P f σ₀ → x ∈ mvpolyIdealDef_10 P f σ₀) :
    sumDef_171 M n ≠ 0 := by
  intro h0
  have hch : mvpolySumDef_42 (η := P.η) n ∈ P.aux_decl_323 := by
    rw [AuxNs3551.aux_decl_323, RingHom.mem_ker, P.alg_hom_aeval_eq_lem_17, h0, map_zero]
  obtain ⟨N, hN, h_step_27647⟩ := h_step_26873 _ hch
  have h1 : aux_sym_1546 ℚ (N • mvpolySumDef_42 (η := P.η) n) ∈ mvpolyIdealDef_10 P f σ₀ := by
    have h := Ideal.mem_map_of_mem (aux_sym_1546 ℚ) h_step_27647
    rw [Ideal.map_span] at h
    refine Ideal.span_mono ?_ h
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨some j, rfl⟩
  rw [map_nsmul] at h1
  have h2 := Submodule.smul_of_tower_mem _ ((N : ℚ)⁻¹) h1
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN.ne')] at h2
  have aux_sym_3753 : (1 : MvPolynomial P.AuxNs73 ℚ) ∈ mvpolyIdealDef_10 P f σ₀ := hreg 1 (by rwa [mul_one])
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp aux_sym_3753
  rw [Fintype.sum_option] at hc
  have hw := congrArg (fun p => aeval P.auxDef_10981 (weightedHomogeneousComponent P.aux_sym_257 0 p)) hc
  simp only [map_add, map_sum] at hw
  rw [(isWeightedHomogeneous_one (R := ℚ) P.aux_sym_257).weightedHomogeneousComponent_same, map_one] at hw
  have hT : weightedHomogeneousComponent P.aux_sym_257 0
      (c none * Option.elim none (aux_sym_1546 ℚ (mvpolyProdDef_11 (η := P.η) σ₀)) fun j => aux_sym_1546 ℚ (f j)) = 0 := by
    rw [Option.elim_none, mul_comm]
    exact eq_zero_of_mvpoly_lem_21 (aux_lem_29897 P σ₀)
      (by positivity) _
  have aux_sym_5952 : ∀ j, aeval P.auxDef_10981 (weightedHomogeneousComponent P.aux_sym_257 0
      (c (some j) * Option.elim (some j) (aux_sym_1546 ℚ (mvpolyProdDef_11 (η := P.η) σ₀)) fun j => aux_sym_1546 ℚ (f j))) = 0 := by
    intro j
    refine aeval_eq_zero_of_mvpoly_lem_18 P ?_ 0
    rw [Option.elim_some, map_mul, aux_sym_5394, RingHom.mem_ker.mp (hf j), mul_zero]
  simp only [hT, map_zero, zero_add, aux_sym_5952, Finset.sum_const_zero] at hw
  exact one_ne_zero hw.symm

end aux_sym_5167.aux_sym_6953.AuxNs5683
