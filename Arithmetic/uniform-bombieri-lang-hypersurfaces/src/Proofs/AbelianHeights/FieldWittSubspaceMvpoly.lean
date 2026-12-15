module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private lemma mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma polynomial_rings_le_lem_1174 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (Function.monotone_iterate_of_id_le (combinatorics_graph_le_lem_1332 hL.1) (by norm_num : 2 ≤ 99) b).trans (hL.2 b)

private lemma log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma mvpoly_poly_mem_lem_304 {ι K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_step_hyp_23128 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_step_hyp_23128 P : K) = aeval w P := comp_aeval_apply h_step_hyp_23128 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_step_hyp_23128 P) = aeval (fun l ↦ z.φ (h_step_hyp_23128 l)) P :=
    comp_aeval_apply h_step_hyp_23128 z.φ.toIntAlgHom P
  have core_arithmetic_eq_lem_15176 : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [CoreArithmeticNs62.val]
  refine ⟨h1 ▸ (aeval h_step_hyp_23128 P).2, ?_⟩
  rw [← h1, core_arithmetic_eq_lem_15176, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (core_arithmetic_eq_lem_15176 (h_step_hyp_23128 l)).symm)

private lemma artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [CoreArithmeticNs62.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma tensor_liouville_eq_zero_lem_2 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  simp only [CoreArithmeticNs62.val, one_mem, dite_true, ← map_one z.φ]
  rfl

theorem abelian_heights_mem_lem_28 : PolynomialRingsNs2132 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw h_finite_hyp_88 h_eq_hyp_4264
  have hq : ∀ f ∈ S, QuotOfSize (G g) w f := fun f hf ↦
    hS.2.2.2.2.1 E g ι w f hw (h_finite_hyp_88.2 f hf) (h_eq_hyp_4264 f hf)
  choose a b ha hb polynomial_rings_eq_lem_496 hab using hq
  let d : S → E.K := fun f ↦ (aeval w (b f.1 f.2))⁻¹
  refine ⟨Finset.univ.image w ∪ S.attach.image d, ⟨?_, ?_⟩, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.univ) (f := w)
    have h2 := Finset.card_image_le (s := S.attach) (f := d)
    rw [Finset.card_univ] at h1
    rw [Finset.card_attach] at h2
    have h3 : g + g ≤ (g + 2) ^ (g + 2) :=
      calc g + g ≤ (g + 2) ^ 2 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hL.1.2 g
    have h5 := combinatorics_graph_le_lem_1332 hL.1 (G g)
    have core_arithmetic_eq_lem_23628 := polynomial_rings_le_lem_1174 hL g
    have h7 := hw.2.1
    have h_dvd_hyp_98 := h_finite_hyp_88.1
    omega
  · have hg : g ≤ G' g := (combinatorics_graph_le_lem_1332 hL.1 g).trans ((combinatorics_graph_le_lem_1332 hL.1 _).trans (polynomial_rings_le_lem_1174 hL g))
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach]
    rintro x (⟨l, rfl⟩ | ⟨f, rfl⟩)
    · exact artin_galois_prop_lem_3028 hg (hw.2.2 l)
    · refine artin_galois_prop_lem_3028 (polynomial_rings_le_lem_1174 hL g) ((hS.2.1 E (G g) ι).1 w (d f)
        (fun l ↦ artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1332 hL.1 g) (hw.2.2 l)) ⟨1, b f.1 f.2, mvpoly_poly_eq_lem_34 _,
          hb f.1 f.2, polynomial_rings_eq_lem_496 f.1 f.2, ?_⟩)
      rw [mul_inv_cancel₀ (polynomial_rings_eq_lem_496 f.1 f.2), map_one]
  · intro F _ _ z hz f hf
    have h_step_hyp_3576 : ∀ l, w l ∈ z.A := fun l ↦
      hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ l)))
    have h_sum_le_hyp_20 : d ⟨f, hf⟩ ∈ z.A :=
      hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_attach S ⟨f, hf⟩)))
    obtain ⟨h_le_hyp_12114, hav⟩ := mvpoly_poly_mem_lem_304 z w h_step_hyp_3576 (a f hf)
    obtain ⟨h_mvpoly_poly_mem_hyp_4, hbv⟩ := mvpoly_poly_mem_lem_304 z w h_step_hyp_3576 (b f hf)
    have hfeq : f = aeval w (a f hf) * d ⟨f, hf⟩ :=
      (eq_mul_inv_iff_mul_eq₀ (polynomial_rings_eq_lem_496 f hf)).2 (by rw [mul_comm]; exact hab f hf)
    have hfA : f ∈ z.A := hfeq ▸ mul_mem h_le_hyp_12114 h_sum_le_hyp_20
    have coeff_ne_zero_of_val_lem : aeval (fun l ↦ z.val (w l)) (b f hf) ≠ 0 := by
      intro h0
      have h := artin_galois_mem_lem_24 z h_mvpoly_poly_mem_hyp_4 h_sum_le_hyp_20
      rw [mul_inv_cancel₀ (polynomial_rings_eq_lem_496 f hf), tensor_liouville_eq_zero_lem_2, hbv, h0, zero_mul] at h
      exact one_ne_zero h
    have hquot : QuotOfSize (G g) (fun l ↦ z.val (w l)) (z.val f) :=
      ⟨a f hf, b f hf, ha f hf, hb f hf, coeff_ne_zero_of_val_lem, by rw [← hbv, ← hav, ← artin_galois_mem_lem_24 z h_mvpoly_poly_mem_hyp_4 hfA, hab f hf]⟩
    refine (hQ (G g) F ι _ _ hquot).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact_mod_cast polynomial_rings_le_lem_1174 hL g
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ ↦ log_height_le_lem_88 _)

end Arithmetic2.V.EffectiveForm.Field
