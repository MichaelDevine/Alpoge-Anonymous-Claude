import Proofs.PolynomialRings.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace PolynomialRingsNs244

theorem prod_exists_lem_4 {ι : Type} [Fintype ι] (q : ι → ℚ) : ∃ F : ℕ, 0 < F ∧ ∃ r : ι → ℤ, ∀ i, (F : ℚ) * q i = r i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ r : ℤ, ((∏ i, (q i).den : ℕ) : ℚ) * q i = r := fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  choose r hr using this
  exact ⟨r, hr⟩
theorem core_arithmetic_le_lem_102 (A : AbelianHeightsNs14 g ℚ) : ∃ D : ℕ, 0 < D ∧ ∃ B : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 B = (D : ℚ) • A := by
  obtain ⟨F, hF, r, hr⟩ := prod_exists_lem_4 fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => A p.1 p.2
  exact ⟨F, hF, Matrix.of fun i j => r (i, j), by ext i j; exact (hr (i, j)).symm⟩
theorem core_arithmetic_exists_lem_626 {A B : AbelianHeightsNs14 g ℤ} (h : combinatoricsGraphDef_32 A = combinatoricsGraphDef_32 B) : A = B := by
  ext i j; exact Int.cast_injective (α := ℚ) (congrFun (congrFun h i) j)
theorem matrix_linear_eq_lem_6060 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A + B) = combinatoricsGraphDef_32 A + combinatoricsGraphDef_32 B := by ext i j; simp [combinatoricsGraphDef_32]
theorem matrix_linear_eq_lem_9496 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A - B) = combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 B := by ext i j; simp [combinatoricsGraphDef_32]
theorem matrix_eq_lem_1510 (n : ℤ) (A : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (n • A) = (n : ℚ) • combinatoricsGraphDef_32 A := by
  ext i j; simp only [combinatoricsGraphDef_32, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem matrix_sum_exists_lem {ι : Type} (s : Finset ι) (A : ι → AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (∑ i ∈ s, A i) = ∑ i ∈ s, combinatoricsGraphDef_32 (A i) := by
  ext i j; simp [combinatoricsGraphDef_32, Matrix.sum_apply]
theorem matrix_eq_lem_130 {N : ℕ} {A B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N A B) : ∃ Z : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 A - (N : ℚ) • combinatoricsGraphDef_32 Z = combinatoricsGraphDef_32 B := by
  choose z hz using h
  refine ⟨Matrix.of z, ?_⟩
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hz i j)
  simp only [Matrix.sub_apply] at this
  push_cast at this
  simp only [combinatoricsGraphDef_32, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  linarith
theorem sum_eq_lem_1712 (φ : Module.Dual ℚ (AbelianHeightsNs14 g ℚ)) : ∃ F : ℕ, 0 < F ∧ ∃ r : artinGaloisDef_1040 g × artinGaloisDef_1040 g → ℤ,
    ∀ Z : AbelianHeightsNs14 g ℤ, (F : ℚ) * φ (combinatoricsGraphDef_32 Z) = (∑ p, r p * Z p.1 p.2 : ℤ) := by
  obtain ⟨F, hF, r, hr⟩ := prod_exists_lem_4 fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => φ (Matrix.single p.1 p.2 1)
  refine ⟨F, hF, r, fun Z => ?_⟩
  have : combinatoricsGraphDef_32 Z = ∑ p : artinGaloisDef_1040 g × artinGaloisDef_1040 g, (Z p.1 p.2 : ℚ) • Matrix.single p.1 p.2 (1 : ℚ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (combinatoricsGraphDef_32 Z)]
    simp [combinatoricsGraphDef_32]
  rw [this, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← hr p, smul_eq_mul]; ring

theorem sum_ne_zero_of_abs_lem (matrix_linear_eq_lem_7444 : MatrixStruct26) (PP : Set ((AbelianHeightsNs14 g ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ) × Submodule ℚ (AbelianHeightsNs14 g ℚ))) (a : ℕ → AbelianHeightsNs14 g ℤ)
    (h : ∀ p ∈ PP, ∃ E : ℕ, 0 < E ∧ ∀ N : ℕ, 0 < N → ∃ Z : AbelianHeightsNs14 g ℤ,
      (E : ℚ) • p.1 (combinatoricsGraphDef_32 (a N)) - (N : ℚ) • combinatoricsGraphDef_32 Z ∈ p.2) :
    ∃ D : ℕ, 0 < D ∧ ∀ N, 0 < N → ∃ B, (∀ p ∈ PP, p.1 (combinatoricsGraphDef_32 B) ∈ p.2) ∧ TensorLiouvilleNs68 N (a (D * N)) B := by
  let Φ : Set (Module.Dual ℚ (AbelianHeightsNs14 g ℚ)) := {φ | ∃ p ∈ PP, ∃ l ∈ p.2.dualAnnihilator, φ = l ∘ₗ p.1}
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Φ).1
    (IsNoetherian.noetherian (Submodule.span ℚ Φ))
  have row : ∀ φ : T, ∃ F : ℕ, 0 < F ∧ ∃ r : artinGaloisDef_1040 g × artinGaloisDef_1040 g → ℤ,
      (∀ Z : AbelianHeightsNs14 g ℤ, (F : ℚ) * φ.1 (combinatoricsGraphDef_32 Z) = (∑ p, r p * Z p.1 p.2 : ℤ)) ∧
      ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ∑ p, r p * a N p.1 p.2 := by
    intro φ
    obtain ⟨p, hp, l, hl, e⟩ := hT φ.2
    obtain ⟨E, hE, IsConvexMeasureExistsPred82⟩ := h p hp
    obtain ⟨F, hF, r, hr⟩ := sum_eq_lem_1712 φ.1
    obtain ⟨F', hF', r', hr'⟩ := sum_eq_lem_1712 l
    have k : ∀ Z : AbelianHeightsNs14 g ℤ, ((E * F' * F : ℕ) : ℚ) * φ.1 (combinatoricsGraphDef_32 Z) =
        (∑ p, ((E * F' : ℕ) * r p) * Z p.1 p.2 : ℤ) := fun Z => by
      simp only [mul_assoc ((E * F' : ℕ) : ℤ), ← Finset.mul_sum]
      rw [Int.cast_mul, ← hr Z]; push_cast; ring
    refine ⟨E * F' * F, by positivity, fun p => (E * F' : ℕ) * r p, k, fun N hN => ?_⟩
    obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := IsConvexMeasureExistsPred82 N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ IsConvexMeasureExistsPred82
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at z
    refine ⟨F * ∑ p, r' p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
    rw [← k, Int.cast_mul, Int.cast_mul, ← hr' Z, e, LinearMap.comp_apply]
    push_cast
    linear_combination ((F' : ℚ) * F) * z
  choose F hF r hr hd using row
  obtain ⟨D, hD, hy⟩ := matrix_linear_eq_lem_7444 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) T (Matrix.of r)
  refine ⟨D, hD, fun N hN => ?_⟩
  obtain ⟨y, sumDef_200, absDef_186⟩ := hy N (fun p => a (D * N) p.1 p.2) fun i => hd i (D * N) (Nat.mul_pos hD hN)
  refine ⟨Matrix.of fun i j => y (i, j), fun p hp => ?_, fun i j => absDef_186 (i, j)⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff p.2 _).1 fun l hl => ?_
  have m : l ∘ₗ p.1 ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (AbelianHeightsNs14 g ℚ))) :=
    eT ▸ Submodule.subset_span ⟨p, hp, l, hl, rfl⟩
  have : ∀ φ ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (AbelianHeightsNs14 g ℚ))),
      φ (combinatoricsGraphDef_32 (Matrix.of fun i j => y (i, j))) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      have e := hr ⟨φ, hφ⟩ (Matrix.of fun i j => y (i, j))
      have e0 : (∑ p, r ⟨φ, hφ⟩ p * y p : ℤ) = 0 := congrFun sumDef_200 ⟨φ, hφ⟩
      simp only [Matrix.of_apply, Prod.mk.eta, e0, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (hF _).ne')
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
    | smul _ _ _ a => rw [LinearMap.smul_apply, a, smul_zero]
  exact this _ m

theorem matrix_linear_eq_lem_174 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite f]
theorem mvpoly_poly_coeff_lt_lem_20 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : AbelianHeightsNs14 g R) :
    f.mapMatrix (Aᵀ * J (Fin g) R + J (Fin g) R * A) =
      (f.mapMatrix A)ᵀ * J (Fin g) S + J (Fin g) S * f.mapMatrix A := by
  rw [map_add, map_mul, map_mul, matrix_linear_eq_lem_174]; rfl
theorem matrix_linear_iff_lem_1172 {A : AbelianHeightsNs14 g ℤ} : PolynomialRingsNs660 (combinatoricsGraphDef_32 A) ↔ PolynomialRingsNs660 A := by
  have := mvpoly_poly_coeff_lt_lem_20 (Int.castRingHom ℚ) A
  constructor
  · intro h; exact core_arithmetic_exists_lem_626 (this.trans (h.trans (by ext i j; simp [combinatoricsGraphDef_32])))
  · intro h; unfold PolynomialRingsNs660 at h; rw [h, map_zero] at this; exact this.symm
theorem matrix_linear_eq_lem_9104 (N : ℕ) {A : AbelianHeightsNs14 g ℤ} (h : PolynomialRingsNs660 A) : PolynomialRingsNs660 (matrix_linear_exists_lem_470 N A) := by
  have := mvpoly_poly_coeff_lt_lem_20 (Int.castRingHom (ZMod N)) A
  unfold PolynomialRingsNs660 at h; rw [h, map_zero] at this; exact this.symm
theorem matrix_linear_eq_lem_10682 {R : Type} [CommRing R] {u v A : AbelianHeightsNs14 g R} {k : ℤ} (h : u * v = 1)
    (hu : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (hA : PolynomialRingsNs660 A) : PolynomialRingsNs660 (u * A * v) := by
  have h' : vᵀ * uᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have : (u * A * v)ᵀ * J (Fin g) R + J (Fin g) R * (u * A * v) =
      vᵀ * (Aᵀ * (uᵀ * J (Fin g) R * u) + uᵀ * J (Fin g) R * u * A) * v := by
    simp only [transpose_mul, mul_add, add_mul, mul_assoc, h, mul_one]
    rw [← mul_assoc vᵀ uᵀ, h', one_mul]
  unfold PolynomialRingsNs660 at *
  rw [this, hu, mul_smul_comm, smul_mul_assoc, ← smul_add, hA, smul_zero, mul_zero, zero_mul]
theorem matrix_linear_prop_lem_384 {ρ : ℂ ≃+* ℂ} {a b : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (m : SchemesCurvesNs244 ρ a b u) {N : ℕ} (hN : 0 < N)
    {v A : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N (u N * v) 1) (hA : PolynomialRingsNs660 A) : PolynomialRingsNs660 (matrix_linear_exists_lem_470 N (u N * A * v)) := by
  obtain ⟨k, -, c⟩ := m.mul N hN
  have e := matrix_eq_lem_1104.1 c
  have e' := matrix_eq_lem_1104.1 h
  have j : matrix_linear_exists_lem_470 N (J (Fin g) ℤ) = J (Fin g) (ZMod N) := matrix_linear_eq_lem_174 _
  rw [map_mul, map_mul, map_zsmul, j] at e
  rw [map_mul, map_one] at e'
  rw [map_mul, map_mul]
  exact matrix_linear_eq_lem_10682 e' e (matrix_linear_eq_lem_9104 N hA)
theorem matrix_linear_eq_lem_11332 {R : Type} [CommRing R] (W : AbelianHeightsNs14 g R) : PolynomialRingsNs660 (W + J (Fin g) R * Wᵀ * J (Fin g) R) := by
  unfold PolynomialRingsNs660
  simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, add_mul, mul_add, neg_mul, mul_neg,
    neg_neg, mul_assoc, J_squared, mul_one]
  rw [← mul_assoc (J (Fin g) R) (J (Fin g) R), J_squared]; simp
theorem matrix_linear_eq_lem_6722 {R : Type} [CommRing R] {W : AbelianHeightsNs14 g R} (h : PolynomialRingsNs660 W) : J (Fin g) R * Wᵀ * J (Fin g) R = W := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, J_squared]; simp
def matrix_linear_le_of_matrix_lem_2 (Y : AbelianHeightsNs14 g ℚ) : AbelianHeightsNs14 g ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ := LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y
def matrixLinearDef_1320 (g : ℕ) : AbelianHeightsNs14 g ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ :=
  LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ)
theorem matrix_linear_eq_lem_7000 (Y A : AbelianHeightsNs14 g ℚ) : matrix_linear_le_of_matrix_lem_2 Y A = A * Y - Y * A := rfl
theorem submodule_exists_lem_76 (A : AbelianHeightsNs14 g ℚ) : matrixLinearDef_1320 g A = Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A := rfl
theorem submodule_mem_lem_398 {N : ℕ} {A : AbelianHeightsNs14 g ℤ} (h : PolynomialRingsNs660 (matrix_linear_exists_lem_470 N A)) :
    ∃ Z : AbelianHeightsNs14 g ℤ, ((1 : ℕ) : ℚ) • matrixLinearDef_1320 g (combinatoricsGraphDef_32 A) - (N : ℚ) • combinatoricsGraphDef_32 Z ∈ (⊥ : Submodule ℚ (AbelianHeightsNs14 g ℚ)) := by
  have : TensorLiouvilleNs68 N (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) 0 :=
    matrix_eq_lem_1104.2 ((mvpoly_poly_coeff_lt_lem_20 (Int.castRingHom (ZMod N)) A).trans (h.trans (map_zero _).symm))
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_eq_lem_130 this
  have e : combinatoricsGraphDef_32 (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) = matrixLinearDef_1320 g (combinatoricsGraphDef_32 A) := mvpoly_poly_coeff_lt_lem_20 (Int.castRingHom ℚ) A
  refine ⟨Z, ?_⟩
  rw [Nat.cast_one, one_smul, ← e, IsConvexMeasureExistsPred82, Submodule.mem_bot]
  ext i j; simp [combinatoricsGraphDef_32]

end PolynomialRingsNs244
end MatrixLinearNs2372
