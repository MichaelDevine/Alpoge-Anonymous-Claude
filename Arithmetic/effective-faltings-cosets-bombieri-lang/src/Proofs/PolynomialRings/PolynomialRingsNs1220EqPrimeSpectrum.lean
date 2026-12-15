module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.PolynomialRingsNs1220
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

variable {τ K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

private theorem val_eq_of_prime_spectrum_ideal_lem_4 {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem polynomial_rings_ne_zero_lem_100 : z.val 1 = 1 := by rw [val_eq_of_prime_spectrum_ideal_lem_4 z (one_mem _)]; exact map_one z.φ

private theorem polynomial_rings_eq_zero_lem_318 : z.val 0 = 0 := by rw [val_eq_of_prime_spectrum_ideal_lem_4 z (zero_mem _)]; exact map_zero z.φ

theorem witt_subspace_mem_lem_362 {e g : ℕ} {y : τ → K} (hz : IsWittSubspaceMemPred14 e y z) (hg : g ≤ e) {c : K} (hc : AlgOfSize g y c) :
    c ∈ z.A := by
  obtain ⟨H, hH, ⟨hd, hs⟩, core_arithmetic_eq_lem_15176⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, core_arithmetic_eq_lem_15176⟩

theorem artin_galois_mem_lem_22 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [val_eq_of_prime_spectrum_ideal_lem_4 z ha, val_eq_of_prime_spectrum_ideal_lem_4 z hc, val_eq_of_prime_spectrum_ideal_lem_4 z (add_mem ha hc), ← map_add]; rfl

theorem artin_galois_mem_lem_24 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_of_prime_spectrum_ideal_lem_4 z ha, val_eq_of_prime_spectrum_ideal_lem_4 z hc, val_eq_of_prime_spectrum_ideal_lem_4 z (mul_mem ha hc), ← map_mul]; rfl

theorem artin_galois_eq_zero_lem_8 {a : K} (ha : a ∈ z.A) (m : ℕ) : z.val (a ^ m) = z.val a ^ m := by
  rw [val_eq_of_prime_spectrum_ideal_lem_4 z ha, val_eq_of_prime_spectrum_ideal_lem_4 z (pow_mem ha m), ← map_pow]; rfl

theorem abs_ne_zero_lem {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z ha ha', mul_inv_cancel₀ h0, polynomial_rings_ne_zero_lem_100]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem mvpoly_poly_mem_lem_304 {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (z.val ∘ ξ) p := by
  let h_mem_hyp_3112 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_mem_hyp_3112 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_mem_hyp_3112 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_mem_hyp_3112 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_mem_hyp_3112) = z.val ∘ ξ := funext fun i => (val_eq_of_prime_spectrum_ideal_lem_4 z (hξ i)).symm
  rw [val_eq_of_prime_spectrum_ideal_lem_4 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem mvpoly_poly_ne_zero_lem_324 {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) : Specialises ξ (z.val ∘ ξ) := by
  intro f hf
  rw [← mvpoly_poly_mem_lem_304 z hξ f, hf, polynomial_rings_eq_zero_lem_318]

end Arithmetic2.CompleteVarieties.PolynomialRingsNs1220
