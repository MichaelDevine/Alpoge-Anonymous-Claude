module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module

namespace PolynomialRingsNs2132

theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem polynomial_rings_le_lem_1838 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 3 * b ≤ G b := by
  have h1 : 3 * b ≤ (b + 2) ^ 2 := by nlinarith
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 b))

theorem mvpoly_poly_le_lem_240 {G G' : ℕ → ℕ} (hL : Lift G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) : G^[n] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (combinatorics_graph_le_lem_1332 hL.1) hn b).trans (hL.2 b)

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hx
  exact ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6.trans hg, hsum.trans (Nat.pow_le_pow_right (by omega) hg)⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp [MvPolynomial.support_one, Nat.one_le_two_pow]

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {ι A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : ι → A)
    (p : MvPolynomial ι ℤ) : φ (aeval v p) = aeval (fun l => φ (v l)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val, hx]

theorem artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hx', polynomial_rings_eq_lem_4206 z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

theorem mvpoly_poly_mem_lem_304 {ι K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {w : ι → K} (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  let v : ι → z.A := fun l => ⟨w l, hw l⟩
  have he : aeval w p = z.A.subtype (aeval v p) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
    rfl
  refine ⟨he ▸ (aeval v p).2, ?_⟩
  have core_arithmetic_eq_lem_15176 : (fun l => z.val (w l)) = fun l => z.φ (v l) := funext fun l => polynomial_rings_eq_lem_4206 z (hw l)
  rw [core_arithmetic_eq_lem_15176, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_lem_4206 z (he ▸ (aeval v p).2)]
  congr 1
  exact Subtype.ext he

end PolynomialRingsNs2132

open PolynomialRingsNs2132 in
theorem abelian_heights_mem_lem_28 : PolynomialRingsNs2132 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw h_finite_hyp_88 hgen
  obtain ⟨h_step_hyp_33298, h_le_hyp_12378, hwa⟩ := hw
  have hq : ∀ f ∈ S, QuotOfSize (G g) w f := fun f hf =>
    hS.2.2.2.2.1 E g ι w f ⟨h_step_hyp_33298, h_le_hyp_12378, hwa⟩ (h_finite_hyp_88.2 f hf) (hgen f hf)
  choose! num den hnd using hq
  have h_le_hyp_13138 : g ≤ G g := combinatorics_graph_le_lem_1332 hL.1 g
  have val_fld_2938 : G g ≤ G' g := mvpoly_poly_le_lem_240 hL (n := 1) (by omega) g
  have val_fld_4718 : G (G g) ≤ G' g := mvpoly_poly_le_lem_240 hL (n := 2) (by omega) g
  refine ⟨S ∪ Finset.univ.image w ∪ S.image fun f => (aeval w (den f))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · have h1 := Finset.card_union_le (S ∪ Finset.univ.image w) (S.image fun f => (aeval w (den f))⁻¹)
    have h2 := Finset.card_union_le S (Finset.univ.image w)
    have h3 : (Finset.univ.image w).card ≤ g := Finset.card_image_le.trans (by simpa using h_le_hyp_12378)
    have h4 : (S.image fun f => (aeval w (den f))⁻¹).card ≤ g := Finset.card_image_le.trans h_finite_hyp_88.1
    have h5 := polynomial_rings_le_lem_1838 hL.1 g
    have core_arithmetic_eq_lem_23628 := h_finite_hyp_88.1
    omega
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (hx | ⟨l, rfl⟩) | ⟨f, hf, rfl⟩
    · exact artin_galois_prop_lem_3028 (h_le_hyp_13138.trans val_fld_2938) (h_finite_hyp_88.2 x hx)
    · exact artin_galois_prop_lem_3028 (h_le_hyp_13138.trans val_fld_2938) (hwa l)
    · obtain ⟨-, hb, coeff_ne_zero_of_val_lem, -⟩ := hnd f hf
      refine artin_galois_prop_lem_3028 val_fld_4718 ((hS.2.1 E (G g) ι).1 w _ (fun l => artin_galois_prop_lem_3028 h_le_hyp_13138 (hwa l)) ?_)
      exact ⟨1, den f, mvpoly_poly_eq_lem_34 _, hb, coeff_ne_zero_of_val_lem, by rw [map_one, mul_inv_cancel₀ coeff_ne_zero_of_val_lem]⟩
  · intro F _ _ z hz f hf
    have h_step_hyp_3576 : ∀ l, w l ∈ z.A := fun l => hz _ (by simp)
    have hfA : f ∈ z.A := hz _ (by simp [hf])
    have h_step_hyp_3272 : (aeval w (den f))⁻¹ ∈ z.A := hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
    obtain ⟨ha, hb, coeff_ne_zero_of_val_lem, heq⟩ := hnd f hf
    obtain ⟨h_mvpoly_poly_mem_hyp_4, hbv⟩ := mvpoly_poly_mem_lem_304 z h_step_hyp_3576 (den f)
    obtain ⟨-, hav⟩ := mvpoly_poly_mem_lem_304 z h_step_hyp_3576 (num f)
    have matrix_linear_le_lem_796 : z.val (aeval w (den f)) * z.val (aeval w (den f))⁻¹ = 1 := by
      rw [← artin_galois_mem_lem_24 z h_mvpoly_poly_mem_hyp_4 h_step_hyp_3272, mul_inv_cancel₀ coeff_ne_zero_of_val_lem, polynomial_rings_eq_lem_4206 z z.A.one_mem]
      exact map_one z.φ
    have hne' : aeval (fun l => z.val (w l)) (den f) ≠ 0 := hbv ▸ left_ne_zero_of_mul_eq_one matrix_linear_le_lem_796
    have heq' : aeval (fun l => z.val (w l)) (den f) * z.val f = aeval (fun l => z.val (w l)) (num f) := by
      rw [← hbv, ← hav, ← artin_galois_mem_lem_24 z h_mvpoly_poly_mem_hyp_4 hfA, heq]
    have h_eq_hyp_7622 := hQ (G g) F ι (fun l => z.val (w l)) (z.val f) ⟨num f, den f, ha, hb, hne', heq'⟩
    have hsum : 0 ≤ 1 + ∑ l, ht (z.val (w l)) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => log_height_le_lem_88 _)
    exact h_eq_hyp_7622.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast val_fld_4718) hsum)

end Arithmetic2.V.EffectiveForm.Field
