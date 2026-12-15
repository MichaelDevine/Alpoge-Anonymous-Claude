module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearNs1432
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Matrix
open scoped Nat

variable {G : ℕ → ℕ}

theorem polynomial_rings_exists_of_mvpoly_poly_lem_64 (hS : IsMvpolyPolyMatrixExistsPred90 G fun Λ _ => IsField Λ) {g : ℕ} {σ μ ι : Type}
    [Fintype σ] [Fintype μ] [Fintype ι] {A : Matrix μ ι (MvPolynomial σ ℤ)} (hA : ConvexMeasurePermNs g A) {p : ℕ}
    (hp : p.Prime) (hpg : G g < p) {b : μ → MvPolynomial σ ℤ} {x : ι → MvPolynomial σ ℤ}
    (hx : A *ᵥ x = p • b) : ∃ x', A *ᵥ x' = b := by
  classical
  have := Fact.mk hp
  obtain ⟨m, B, -, hAB, hB⟩ := hS g σ μ ι A hA
  have hunit : IsUnit ((G g)! : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  have det_exists_lem_30 : A.map (mvpolyPolyIdealDef_42 (ZMod p)) *ᵥ (mvpolyPolyIdealDef_42 (ZMod p) ∘ x) = 0 := by
    funext j
    rw [← RingHom.map_mulVec, hx, Pi.smul_apply, map_nsmul, Pi.zero_apply, nsmul_eq_mul,
      CharP.cast_eq_zero, zero_mul]
  obtain ⟨z, hz⟩ := hB (ZMod p) (Field.toIsField _) hunit _ det_exists_lem_30
  choose w hw using fun i => map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective (z i)
  have hw' : mvpolyPolyIdealDef_42 (ZMod p) ∘ w = z := funext hw
  have log_height_le_lem_26 : ∀ i, C (p : ℤ) ∣ x i - (B *ᵥ w) i := by
    intro i
    rw [C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p : ℤ)
      (fun r => ZMod.intCast_zmod_eq_zero_iff_dvd r p), map_sub]
    change mvpolyPolyIdealDef_42 (ZMod p) (x i) - mvpolyPolyIdealDef_42 (ZMod p) ((B *ᵥ w) i) = 0
    rw [RingHom.map_mulVec, hw', hz, Function.comp_apply, sub_self]
  choose y hy using log_height_le_lem_26
  have hxe : x = B *ᵥ w + (C (p : ℤ) : MvPolynomial σ ℤ) • y := funext fun i => by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hy i, add_sub_cancel]
  refine ⟨y, funext fun j => ?_⟩
  have h_mvpoly_poly_ne_zero_hyp_6 : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact_mod_cast hp.ne_zero
  have h := congrFun hx j
  rw [hxe, mulVec_add, mulVec_mulVec, hAB, zero_mulVec, zero_add, mulVec_smul] at h
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at h
  refine mul_left_cancel₀ h_mvpoly_poly_ne_zero_hyp_6 (h.trans ?_)
  simp

theorem mvpoly_poly_exists_lem_54 (hS : IsMvpolyPolyMatrixExistsPred90 G fun Λ _ => IsField Λ) {g : ℕ} {σ μ ι : Type}
    [Fintype σ] [Fintype μ] [Fintype ι] {A : Matrix μ ι (MvPolynomial σ ℤ)} (hA : ConvexMeasurePermNs g A) (n : ℕ)
    (hn : n ≠ 0) (b : μ → MvPolynomial σ ℤ) (hx : ∃ x, A *ᵥ x = n • b) :
    ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = (G g)! ^ a • b := by
  induction n using induction_on_primes generalizing b with
  | zero => exact absurd rfl hn
  | one =>
    obtain ⟨x, hx⟩ := hx
    exact ⟨0, x, by simpa using hx⟩
  | prime_mul p a hp ih =>
    obtain ⟨x, hx⟩ := hx
    have ha : a ≠ 0 := right_ne_zero_of_mul hn
    by_cases hpg : G g < p
    · rw [mul_smul] at hx
      exact ih ha b (polynomial_rings_exists_of_mvpoly_poly_lem_64 hS hA hp hpg hx)
    · rw [mul_comm, mul_smul] at hx
      obtain ⟨e, x', hx'⟩ := ih ha (p • b) ⟨x, hx⟩
      obtain ⟨c, hc⟩ := (hp.dvd_factorial (n := G g)).2 (not_lt.1 hpg)
      refine ⟨e + 1, c • x', ?_⟩
      rw [mulVec_smul, hx', smul_smul, smul_smul]
      congr 1
      rw [pow_succ, hc]
      ring

theorem polynomial_rings_eq_lem_6148 : IsMatrixLinearEqPred2002 := by
  intro G G' hL hS g σ μ ι _ _ _ A hA n b hn hx
  obtain ⟨a, x, hx⟩ := mvpoly_poly_exists_lem_54 hS hA n hn b hx
  have hG : G g ≤ G' g := hL.le (i := 1) (by simp) (by norm_num)
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hG
  refine ⟨a, c ^ a • x, ?_⟩
  rw [mulVec_smul, hx, smul_smul, hc, mul_pow, mul_comm]

end Arithmetic2.ArtinGaloisNs1256
