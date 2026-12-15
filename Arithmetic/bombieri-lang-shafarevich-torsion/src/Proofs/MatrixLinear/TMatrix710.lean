import Proofs.MatrixLinear.TZmodZmod

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def matrixDef_710 (τ : ArtinGaloisNs1088 g) : Submodule ℚ (AbelianHeightsNs14 g ℚ) where
  carrier := {x | artinGaloisDef_132 τ * toR x = toR x * artinGaloisDef_132 τ}
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := show _ = _ by rw [matrix_linear_eq_lem_1430, mul_add, add_mul, ha, hb]
  zero_mem' := by simp [toR]
  smul_mem' c x (hx : _ = _) := show _ = _ by rw [matrix_linear_eq_zero_lem_526, mul_smul_comm, smul_mul_assoc, hx]

theorem core_arithmetic_eq_lem_44 (γ : IsMultiplicativeSpectrumPoint g) : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)

theorem matrix_mem_lem_264 (γ : IsMultiplicativeSpectrumPoint g) : combinatoricsGraphDef_32 γ⁻¹.1 = (combinatoricsGraphDef_32 γ.1)⁻¹ :=
  (inv_eq_left_inv (by rw [← matrix_eq_lem_772, core_arithmetic_eq_lem_44, matrix_eq_lem_1702])).symm

theorem matrix_linear_exists_lem_720 {N e : ℕ} {A B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 (e * N) A B) : TensorLiouvilleNs68 N A B := fun i j =>
  (Int.natCast_dvd_natCast.2 (Dvd.intro_left e rfl)).trans (h i j)

theorem core_arithmetic_eq_of_matrix_zmod_lem (h : IsArtinGaloisExistsPred34) {σ} {τ τ' : ArtinGaloisNs1088 g} {u} (m : SchemesCurvesNs244 σ τ τ' u) {φ : AbelianHeightsNs14 g ℤ} (hφ : combinatoricsGraphDef_32 φ ∈ matrixDef_710 τ) :
    ∃ ψ, combinatoricsGraphDef_32 ψ ∈ matrixDef_710 τ' ∧ ∀ N, 0 < N → TensorLiouvilleNs68 N (u N * φ) (ψ * u N) := by
  obtain ⟨⟨u', -, hu⟩, h2⟩ := h g σ τ τ' u m
  obtain ⟨φ', ⟨D, A, B, hD, e1, e2, c⟩, h3⟩ := h2 _ hφ
  obtain rfl : A = (D : ℤ) • φ := core_arithmetic_exists_lem_626 (by rw [matrix_eq_lem_1510, e1, Int.cast_natCast])
  obtain ⟨ψ, rfl⟩ := (core_arithmetic_eq_zero_lem_196 (N := D) (A := B)).1 (by
    have h1 := matrix_eq_lem_1104.1 (hu D hD)
    have h2 := matrix_eq_lem_1104.1 (c D hD)
    rw [map_mul, map_one] at h1
    rw [map_mul, map_mul, core_arithmetic_eq_zero_lem_196.2 ⟨φ, rfl⟩, mul_zero] at h2
    rw [← mul_one (zmodZmodDef D B), ← mul_eq_one_comm.1 h1, ← mul_assoc, ← h2, zero_mul])
  rw [matrix_eq_lem_1510, Int.cast_natCast] at e2
  obtain rfl := smul_right_injective _ (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne') e2
  refine ⟨ψ, h3, fun N hN => matrix_eq_lem_1104.2 ?_⟩
  have hp := Nat.mul_pos hD hN
  rw [map_mul, map_mul, matrix_eq_lem_1104.1 (m.core_arithmetic_ne_zero_lem_468 N _ hp (Dvd.intro_left D rfl)), ← map_mul, ← map_mul]
  refine matrix_eq_lem_1104.1 fun i j => (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hD.ne')).1 ?_
  have := c _ hp i j
  rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this

theorem sum_ne_zero_of_abs_lem (h3 : ArtinGaloisNs1838) (linear_recurrence_eq_lem_476 : MatrixLinearNs790.CoreArithmeticNs98) (𝔫 : Lie g) (t : AbelianHeightsNs14 g ℤ) : ∃ e : ℕ, 0 < e ∧ ∀ N A, combinatoricsGraphDef_32 A ∈ 𝔫 →
    TensorLiouvilleNs68 (e * N) (t * A) (A * t) → ∃ A₀, combinatoricsGraphDef_32 A₀ ∈ 𝔫 ∧ A₀ * t = t * A₀ ∧ TensorLiouvilleNs68 N A A₀ := by
  classical
  obtain ⟨S, hS⟩ := ((h3 g).1 𝔫.toSubmodule).2
  choose m B hm hB using tensorLiouvilleDef_6 (g := g)
  have linear_recurrence_eq_lem_486 : ∀ A, combinatoricsGraphDef_32 A ∈ 𝔫 ↔ ∀ b ∈ S, (B b * A).trace = 0 := fun A => (hS _).trans (forall₂_congr
    fun b _ => by
      rw [← Int.cast_eq_zero (α := ℚ), ← matrix_linear_eq_lem_4956, matrix_eq_lem_772, hB, smul_mul_assoc, trace_smul,
        smul_eq_zero_iff_right (hm b)])
  have linear_recurrence_eq_lem_500 : ∀ (A : AbelianHeightsNs14 g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun A i j => by rw [matrix_linear_eq_lem_5754, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (linear_recurrence_eq_lem_476 (artinGaloisDef_1040 g)).1 (S.image B ∪ Finset.univ.image fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g =>
    single p.2 p.1 1 * t - t * single p.2 p.1 1)
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, linear_recurrence_eq_lem_500] at H
  refine ⟨e, he, fun N A hA c => ?_⟩
  obtain ⟨A₀, ⟨h1, h2⟩, h3⟩ := H N A ⟨fun b hb => (linear_recurrence_eq_lem_486 A).1 hA b hb ▸ dvd_zero _,
    fun p _ => Nat.cast_mul (α := ℤ) e N ▸ c p.1 p.2⟩
  exact ⟨A₀, (linear_recurrence_eq_lem_486 A₀).2 h1, (sub_eq_zero.1 (Matrix.ext fun i j =>
    h2 (Finset.mem_univ (i, j)))).symm, h3⟩

theorem matrix_linear_iff_of_mvpoly_poly_lem_2 (h2 : ArtinGaloisNs94) (h3 : ArtinGaloisNs1838) (h5 : MatrixLinearNs992) (h_step_hyp_48100 : PolynomialRingsNs1912) (h12 : PolynomialRingsNs2336) (coreArithmeticDef_2204 : IsArtinGaloisExistsPred34) (val_lt_lem_128 : IsFinrankExistsPred106)
    (linear_recurrence_eq_lem_476 : MatrixLinearNs790.CoreArithmeticNs98) (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) : MatrixLinearNs352 := fun g σ τ τ₁ u 𝔫 t X m h dX hw p => by
  obtain ⟨h_step_hyp_35684, h', c0, hr, -, -, c1⟩ := (val_lt_lem_128 g σ τ τ u m).2 𝔫 h
  obtain ⟨τ₁', hw', v, m₁, c2⟩ := c1 τ₁ hw
  have matrix_linear_eq_lem_12938 : CombinatoricsGraphNs26 v (matrix_linear_le_lem_32 𝔫) (matrix_linear_le_lem_32 h_step_hyp_35684) := fun N hN A hA => by
    obtain ⟨γ, -, e1, e2⟩ := c2 N hN
    obtain ⟨B, hB, matrix_linear_eq_lem_9940⟩ := c0 N hN A hA
    obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
    obtain ⟨𝔩, a3⟩ := a1 h_step_hyp_35684
    obtain ⟨-, polynomial_rings_le_lem_1128, -, polynomial_rings_le_lem_1056, -⟩ := (a2 _ _ a3).2.2 τ m.src
    refine ⟨γ.1 * B * γ⁻¹.1, ((h_step_hyp_48100 g 𝔩 _).2 (polynomial_rings_le_lem_1128 h')).2.2 h_step_hyp_35684 τ h'.1 (by
      rw [← polynomial_rings_le_lem_1056, ← funext ((h2 g).1 γ.1), e1]) (by
        rw [matrix_eq_lem_772, matrix_eq_lem_772, matrix_mem_lem_264]; exact (a3 _).1 hB), matrix_eq_lem_1104.2 ?_⟩
    rw [map_mul, map_mul _ _ (v N), matrix_eq_lem_1104.1 e2, ← map_mul _ _ (γ.1 * u N), mul_assoc _ γ⁻¹.1,
      ← mul_assoc γ⁻¹.1, core_arithmetic_eq_lem_44, one_mul, mul_assoc γ.1, map_mul, map_mul _ γ.1, ← matrix_eq_lem_1104.1 matrix_linear_eq_lem_9940,
      map_mul, mul_assoc]
  obtain ⟨v', -, core_arithmetic_eq_lem_15176⟩ := (coreArithmeticDef_2204 g σ τ₁ τ₁' v m₁).1
  obtain ⟨combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := linear_recurrence_eq_lem_486 g v v' 𝔫 h_step_hyp_35684 core_arithmetic_eq_lem_15176 matrix_linear_eq_lem_12938 hr
  obtain ⟨D, hD⟩ := (h5 g h_step_hyp_35684 τ h'.1).2.2.1
  obtain ⟨t', -, polynomial_rings_prop_lem_1164⟩ := core_arithmetic_eq_of_matrix_zmod_lem coreArithmeticDef_2204 m₁ (p.2 _ p.1 rfl)
  have core_arithmetic_le_lem_4728 : ∀ N, 0 < N → zmodZmodDef N (v' N) * zmodZmodDef N (v N) = 1 := fun N hN => by
    rw [← map_mul, matrix_eq_lem_1104.1 (core_arithmetic_eq_lem_15176 N hN), map_one]
  have core_arithmetic_le_lem_2850 := fun N hN => mul_eq_one_comm.1 (core_arithmetic_le_lem_4728 N hN)
  have matrix_linear_prop_lem_1382 := fun N hN => matrix_eq_lem_1104.1 (polynomial_rings_prop_lem_1164 N hN)
  simp only [map_mul] at matrix_linear_prop_lem_1382
  refine ⟨h_step_hyp_35684, t', τ₁', v, h', combinatoricsGraphDef_290 X D dX hD, hw', m₁, ⟨(linear_recurrence_eq_lem_476 (artinGaloisDef_1040 g)).2 h_step_hyp_35684.toSubmodule t' fun N hN => ?_,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (matrix_linear_dvd_lem_14 (core_arithmetic_eq_lem_15176 _ (Nat.succ_pos _))
      (polynomial_rings_prop_lem_1164 _ (Nat.succ_pos _)) (matrix_eq_lem_1104.2 ?_)) (Nat.lt_succ_self _))⟩
  · obtain ⟨B, hB, e⟩ := matrix_linear_eq_lem_12938 N hN t p.1
    refine ⟨B, hB, matrix_eq_lem_1104.2 ?_⟩
    rw [matrix_eq_lem_1104, map_mul, map_mul] at e
    linear_combination (norm := noncomm_ring) (e - matrix_linear_prop_lem_1382 N hN) * zmodZmodDef N (v' N) -
      (zmodZmodDef N t' - zmodZmodDef N B) * core_arithmetic_le_lem_2850 N hN
  · obtain ⟨c, A', hc, e1⟩ := tensorLiouvilleDef_6 A
    refine ((matrixDef_710 τ₁').smul_mem_iff hc).1 (e1 ▸ (linear_recurrence_eq_lem_476 (artinGaloisDef_1040 g)).2 (matrixDef_710 τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := sum_ne_zero_of_abs_lem h3 linear_recurrence_eq_lem_476 𝔫 t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := combinatoricsGraphDef_634 _ hp A' (e1 ▸ h_step_hyp_35684.toSubmodule.smul_mem _ hA)
    obtain ⟨A₀, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := H N B hB (by
      have matrix_linear_eq_lem_9940 := congrArg (zmodZmodDef (e * N)) (core_arithmetic_exists_lem_626 (A := A' * t') (B := t' * A') (by
        rw [matrix_eq_lem_772, matrix_eq_lem_772, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have mvpolyPolyDef_950 := core_arithmetic_le_lem_4728 _ hp
      have core_arithmetic_eq_lem_9840 := core_arithmetic_le_lem_2850 _ hp
      have prop_fld_68 := matrix_linear_prop_lem_1382 _ hp
      simp only [matrix_eq_lem_1104, map_mul] at e2 matrix_linear_eq_lem_9940 ⊢
      generalize zmodZmodDef (e * N) (v _) = a, zmodZmodDef (e * N) (v' _) = a', zmodZmodDef (e * N) t = s, zmodZmodDef (e * N) t' = s',
        zmodZmodDef (e * N) B = b, zmodZmodDef (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, mvpolyPolyDef_950, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← prop_fld_68, ← mul_assoc, mvpolyPolyDef_950, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * core_arithmetic_eq_lem_9840 * b' - b' * core_arithmetic_eq_lem_9840 * s' - matrix_linear_eq_lem_9940) * a)
    obtain ⟨ψ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := core_arithmetic_eq_of_matrix_zmod_lem coreArithmeticDef_2204 m₁ (p.2 _ n1 (by rw [← matrix_eq_lem_772, polynomial_rings_not_lem_24, matrix_eq_lem_772]))
    refine ⟨ψ, witt_subspace_eq_lem_336, matrix_eq_lem_1104.2 ?_⟩
    have f1 := matrix_linear_exists_lem_720 e2
    have f2 := matrix_linear_exists_lem_720 (core_arithmetic_exists_lem_182 _ hp)
    have linear_recurrence_eq_lem_228 := matrix_linear_exists_lem_720 (core_arithmetic_eq_lem_15176 _ hp)
    simp only [matrix_eq_lem_1104, map_mul, map_one] at f1 f2 linear_recurrence_eq_lem_228 convexMeasureDef_106
    rw [← one_mul (zmodZmodDef N A'), ← mul_eq_one_comm.1 linear_recurrence_eq_lem_228, mul_assoc, f1, convexMeasureDef_106, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 linear_recurrence_eq_lem_228, mul_one]
  · rw [map_mul, map_mul, ← mul_one (zmodZmodDef _ t'), ← core_arithmetic_le_lem_2850 _ (Nat.succ_pos _), ← mul_assoc (zmodZmodDef _ t'),
      ← matrix_linear_prop_lem_1382 _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, core_arithmetic_le_lem_4728 _ (Nat.succ_pos _), one_mul]

end MatrixLinearNs2372.MatrixLinearNs1854.T
