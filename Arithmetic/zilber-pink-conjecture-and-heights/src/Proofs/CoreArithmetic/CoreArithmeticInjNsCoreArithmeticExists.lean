import Proofs.ArtinGalois.CoreArithmeticInjNsArtinGaloisEq

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372.ComplexAnalyticNs108
variable {g : ℕ} {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {ζ : ℤ → F} {u : ArtinGaloisFramesNs g → F}

lemma core_arithmetic_exists_lem_1364 {R : Type} [CommRing R] {l : ℤ} {ζ : ℤ → R} {u : ArtinGaloisFramesNs g → R} (S : WittSubspaceNs1120 (2 * l) ζ u) (C : AbelianHeightsNs14 g ℤ) (a : ArtinGaloisFramesNs g) :
    u ((1 + (32 * l) • C) *ᵥ a) = ζ (32 * l * coreArithmeticDef_62 (C *ᵥ a) a) * u a := by
  have : (1 + (32 * l) • C) *ᵥ a = a + (4 * (2 * l)) • ((4 : ℤ) • C *ᵥ a) := by
    rw [add_mulVec, one_mulVec, smul_mulVec]; module
  rw [this, core_arithmetic_eq_lem_23608 S, matrix_linear_eq_lem_5892]; congr 2; ring

lemma core_arithmetic_lt_lem_76 (L : ℕ) (hL : Odd L) (S : WittSubspaceNs1120 (2 * L) ζ u) (H : PolynomialRingsNs300 (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : MatrixLinearNs120 L ζ) (G : CoreArithmeticNs3170 v L u) {A : AbelianHeightsNs14 g ℤ} (hA : PolynomialRingsRingNs 32 A) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) : v (κ - 1) < 1 ∧ ∀ a, u (A *ᵥ a) = u a := by
  have h_eq_hyp_7516 : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  wlog h1 : TensorLiouvilleNs68 32 A 1 generalizing A
  · have c := matrix_eq_lem_980 (hA.resolve_left h1)
    simpa only [neg_mulVec, S.even] using this (.inl c) (by simpa only [neg_mulVec, S.even] using e) c
  have one : TensorLiouvilleNs68 32 (1 : AbelianHeightsNs14 g ℤ) 1 := fun i j => by simp
  have c := artin_galois_prop_lem_2160 hL one h1 (polynomial_rings_prop_lem_1586 v L hL S H h2 hl hP G one h1 hκ fun a => by
    rw [one_mulVec, Valuation.map_sub_swap]; exact e a)
  obtain ⟨C, hC⟩ := matrix_eq_lem_1104.1 c
  have eA : A = 1 + (32 * L : ℤ) • (-C) := by rw [smul_neg, hC]; push_cast; simp
  have k : ∀ a, v (κ * ζ (32 * L * coreArithmeticDef_62 (-C *ᵥ a) a) - 1) < 1 := fun a => by
    obtain ⟨m, hm⟩ := (abelian_heights_prop_of_norm_lem v S H h_eq_hyp_7516 h2 G a).2
    have := e (a + (2 * L : ℤ) • m)
    rw [eA, core_arithmetic_exists_lem_1364 S, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one,
      matrix_linear_eq_lem_12598 S (b := 32 * L * coreArithmeticDef_62 (-C *ᵥ a) a)
        (2 * (coreArithmeticDef_62 (-C *ᵥ a) m + coreArithmeticDef_62 (-C *ᵥ m) a + 2 * L * coreArithmeticDef_62 (-C *ᵥ m) m)) (by
          simp only [mulVec_add, mulVec_smul, matrix_linear_eq_lem_7984, matrix_linear_eq_lem_2212, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_10496]; ring)] at this
    exact this
  have linear_recurrence_eq_lem_476 : v (κ - 1) < 1 := by simpa [S.z0] using k 0
  refine ⟨linear_recurrence_eq_lem_476, fun a => ?_⟩
  rw [eA, core_arithmetic_exists_lem_1364 S, core_arithmetic_ne_zero_lem_206 v (ω := ζ _) hl ?_ ?_, one_mul]
  · rw [← abs_eq_lem_578 S, ← matrix_linear_eq_lem_7680 S (coreArithmeticDef_62 (-C *ᵥ a) a)]; congr 1; ring
  · have : ∀ ω : F, ω - 1 = κ * ω - 1 - (κ - 1) * ω := fun ω => by ring
    rw [this]
    exact v.map_sub_lt (k a) (by rwa [map_mul, core_arithmetic_eq_lem_13824 v S (by omega), mul_one])

end MatrixLinearNs2372.CoreArithmeticInjNs
