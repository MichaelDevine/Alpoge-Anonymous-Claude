module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private lemma witt_subspace_le_lem_236 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  calc b + 2 = (b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma combinatorics_graph_le_lem_2280 (hG : CoreArithmeticNs3170 G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := witt_subspace_le_lem_236 hG (G^[i] b)
  omega

private lemma core_arithmetic_le_lem_2330 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  ((hG.1.iterate i) hb).trans (monotone_nat_of_le_succ (fun k => combinatorics_graph_le_lem_2280 hG k b') hij)

private lemma artin_galois_le_lem_2868 (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have deriv_coeff_nat_deg_le_lem_6 : x ^ y ≤ G m := calc
    x ^ y ≤ (m + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  have hsq : (m + 2) * (m + 2) ≤ G m := calc
    (m + 2) * (m + 2) = (m + 2) ^ 2 := (sq _).symm
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  exact ⟨by nlinarith, (Nat.mul_le_mul hx hy).trans (by nlinarith), deriv_coeff_nat_deg_le_lem_6, hG.1 hx⟩

private lemma core_arithmetic_le_lem_6642 (hG : CoreArithmeticNs3170 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (core_arithmetic_le_lem_2330 hG hij le_rfl)

end Bounds

section ConvexMeasureNs2232

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := h
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, hH⟩

private lemma artin_galois_prop_of_mvpoly_poly_lem_104 {τ K : Type} [Field K] {y : τ → K} {S : Finset K} {g g' : ℕ} (h : FewOptimal g y S) (hg : g ≤ g') :
    FewOptimal g' y S :=
  ⟨h.1.trans hg, fun x hx => artin_galois_prop_lem_3028 (h.2 x hx) hg⟩

private lemma artin_galois_prop_lem_80 {τ K : Type} [Field K] {y : τ → K} {S T : Finset K} {g : ℕ} (h : FewOptimal g y S) (hT : T ⊆ S) :
    FewOptimal g y T :=
  ⟨(Finset.card_le_card hT).trans h.1, fun x hx => h.2 x (hT hx)⟩

private lemma artin_galois_prop_lem_998 {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {S T : Finset K} {g g' : ℕ}
    (hS : FewOptimal g y S) (hT : FewOptimal g' y T) : FewOptimal (g + g') y (S ∪ T) := by
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hS.1 hT.1), fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with h | h
  exacts [artin_galois_prop_lem_3028 (hS.2 x h) (Nat.le_add_right _ _), artin_galois_prop_lem_3028 (hT.2 x h) (Nat.le_add_left _ _)]

private lemma polynomial_rings_prop_lem_1226 {g g' : ℕ} {X : PolynomialRingsNs44} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : Sized2 g X y c w) (hg : g ≤ g') : Sized2 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => artin_galois_prop_lem_3028 (h.size.1 j) hg,
    fun l => artin_galois_prop_lem_3028 (h.size.2.1 l) hg, fun i => artin_galois_prop_lem_3028 (h.size.2.2 i) hg⟩

private lemma abelian_heights_prop_lem_492 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : IsMvpolyPolyExistsPred246 e r t) (he : e ≤ e') : IsMvpolyPolyExistsPred246 e' r t := by
  obtain ⟨H, h0, hd, hc, hH⟩ := h
  exact ⟨H, h0, hd.trans he, hc, hH⟩

end ConvexMeasureNs2232

section Values
variable {K F : Type} [Field K] [Field F]

private lemma polynomial_rings_eq_lem_4206 (z : CoreArithmeticNs62 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold CoreArithmeticNs62.val; simp [h]

private lemma artin_galois_eq_zero_lem_6 (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]; exact map_zero z.φ

private lemma tensor_liouville_eq_zero_lem_2 (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem _)]; exact map_one z.φ

private lemma polynomial_rings_ne_zero_lem_4 (z : CoreArithmeticNs62 K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [polynomial_rings_eq_lem_4206 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma artin_galois_ne_zero_lem_378 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {v : ι → K} (h : abelianHeightsDef_608 d v ≠ 0) (i : ι) : v i ≠ 0 := by
  intro hi
  apply h
  unfold abelianHeightsDef_608
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private lemma log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private lemma discr_finrank_log_exists_lem_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (gate : IsWittSubspaceExistsPred102 G) {g : ℕ} {X : PolynomialRingsNs44} {τ γ μ : Type}
    [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K} {c : γ → X.K} {w : μ → X.K} (hS : Sized2 g X y c w)
    (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g) (hξ : ∀ β i, AlgOfSize g y (ξ β i))
    (coeff_ne_zero_of_val_lem : ∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, FewOptimal (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : CoreArithmeticNs62 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          IsMvpolyPolyExistsPred246 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ matrix_eq_zero_lem_168 _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [abelianHeightsDef_608, Matrix.det_isEmpty, tensor_liouville_eq_zero_lem_2]
    have h0 : infPlaceFinPlaceDef_4 (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by simp [infPlaceFinPlaceDef_4]
    rw [h1, h0] at hle
    have hg₁ : (0 : ℝ) ≤ g₁ := Nat.cast_nonneg _
    have prop_fld_1244 : 0 < δ := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hg₁ (not_lt.1 h)
      linarith
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have val_fld_4718 : (2 : ℝ) ≤ G g₂ := by exact_mod_cast (by omega : 2 ≤ g₂ + 2).trans (witt_subspace_le_lem_236 hG g₂)
    have h_lt_hyp_1466 : 0 < J := lt_of_lt_of_le (mul_pos (by linarith) (by linarith [discr_log_abs_le_lem_36 F])) matrix_eq_zero_lem_168
    have := mul_pos (mul_pos prop_fld_1244 hd) h_lt_hyp_1466
    linarith
  · exact gate g X τ γ μ y c w hS hs B ξ hB hξ coeff_ne_zero_of_val_lem

private lemma prime_exists_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) ≤ G^[6] g ∧
    G g + G (G g) + G (g + g * (g + 1) ^ g) + G (G (g + g * (g + 1) ^ g)) + (2 * (g * g + g) + G g) ≤ G^[8] g ∧
    g + g * (g + 1) ^ g + 2 * (g + 1) + G (G (g + g * (g + 1) ^ g)) * (g + 1) ≤ G^[8] g := by
  have convexMeasureDef_642 : ∀ k, g ≤ G^[k] g := fun k => core_arithmetic_le_lem_6642 hG (i := 0) (le_refl g) (Nat.zero_le k)
  have l1 : g + 1 ≤ G^[1] g := by have := witt_subspace_le_lem_236 hG g; exact (by omega : g + 1 ≤ g + 2).trans this
  have prop_fld_1360 : ∀ k, 1 ≤ k → G g ≤ G^[k] g := fun k hk => core_arithmetic_le_lem_6642 hG (i := 1) (le_refl (G g)) hk
  have sqrtNormIntegralDef : G (G g) ≤ G^[2] g := le_rfl
  have core_arithmetic_le_lem_1308 : g + g * (g + 1) ^ g ≤ G^[4] g :=
    (artin_galois_le_lem_2868 hG (convexMeasureDef_642 3) (artin_galois_le_lem_2868 hG (convexMeasureDef_642 2) (artin_galois_le_lem_2868 hG l1 (convexMeasureDef_642 1)).2.2.1).2.1).1
  have core_arithmetic_le_lem_2090 : G (G (g + g * (g + 1) ^ g)) ≤ G^[6] g := (artin_galois_le_lem_2868 hG (artin_galois_le_lem_2868 hG core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308).2.2.2 (artin_galois_le_lem_2868 hG core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308).2.2.2).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · have a2 := (artin_galois_le_lem_2868 hG (artin_galois_le_lem_2868 hG (prop_fld_1360 2 (by omega)) sqrtNormIntegralDef).2.1 (core_arithmetic_le_lem_6642 hG l1 (by omega : 1 ≤ 3))).2.1
    have a3 := (artin_galois_le_lem_2868 hG (prop_fld_1360 4 (by omega)) a2).1
    have polynomial_rings_le_lem_1128 := (artin_galois_le_lem_2868 hG (core_arithmetic_le_lem_6642 hG l1 (by omega : 1 ≤ 4)) (core_arithmetic_le_lem_6642 hG l1 (by omega : 1 ≤ 4))).1
    have polynomial_rings_le_lem_1056 := (artin_galois_le_lem_2868 hG a3 polynomial_rings_le_lem_1128).2.1
    convert polynomial_rings_le_lem_1056 using 2; ring
  · have a1 := (artin_galois_le_lem_2868 hG (prop_fld_1360 2 (by omega)) sqrtNormIntegralDef).1
    have a3 := (artin_galois_le_lem_2868 hG (core_arithmetic_le_lem_6642 hG a1 (by omega : 3 ≤ 5)) (artin_galois_le_lem_2868 hG core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308).2.2.2).1
    have polynomial_rings_le_lem_1128 := (artin_galois_le_lem_2868 hG a3 core_arithmetic_le_lem_2090).1
    have polynomial_rings_eq_lem_4406 := (artin_galois_le_lem_2868 hG (artin_galois_le_lem_2868 hG (convexMeasureDef_642 1) (convexMeasureDef_642 1)).2.1 (convexMeasureDef_642 2)).1
    have polynomial_rings_exists_lem_690 := (artin_galois_le_lem_2868 hG (artin_galois_le_lem_2868 hG polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_4406).1 (prop_fld_1360 4 (by omega))).1
    have c1 := (artin_galois_le_lem_2868 hG polynomial_rings_le_lem_1128 (core_arithmetic_le_lem_6642 hG polynomial_rings_exists_lem_690 (by omega : 5 ≤ 7))).1
    convert c1 using 2; ring
  · have a2 := (artin_galois_le_lem_2868 hG (core_arithmetic_le_lem_6642 hG core_arithmetic_le_lem_1308 (by omega : 4 ≤ 6)) (core_arithmetic_le_lem_6642 hG (artin_galois_le_lem_2868 hG l1 l1).1 (by omega : 2 ≤ 6))).1
    have a3 := (artin_galois_le_lem_2868 hG core_arithmetic_le_lem_2090 (core_arithmetic_le_lem_6642 hG l1 (by omega : 1 ≤ 6))).2.1
    have polynomial_rings_le_lem_1128 := (artin_galois_le_lem_2868 hG a2 a3).1
    convert polynomial_rings_le_lem_1128 using 2; ring

theorem artin_galois_eq_lem_7396 : IsWittSubspaceEqPred932 := by
  intro compare G G' hL h_eq_hyp_746 nat_deg_ne_zero_of_coeff_lem contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n deriv_sum_eq_of_coeff_lem T₀ hT B _ u
    hnB hu hj
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have h_le_hyp_13138 : g + 2 ≤ G^[1] g := witt_subspace_le_lem_236 hG g
  let E : ArtinGaloisNs758 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  obtain ⟨ψ, S, h_step_hyp_48794, hFc, h_step_hyp_9288, h_step_hyp_37090, hcon⟩ := contraction g X τ γ μ y c w hS K₀ hfg ι n deriv_sum_eq_of_coeff_lem T₀ hT B u hnB hu hj
  have h_mem_hyp_3848 : FewOptimal (G g) y S := artin_galois_prop_lem_80 hFc h_step_hyp_37090
  obtain ⟨h_step_hyp_39470, val_fld_1424, hR1⟩ := nat_deg_ne_zero_of_coeff_lem E (G g) γ c S
    ⟨by change card τ ≤ G^[1] g; omega, by change card γ ≤ G^[1] g; omega,
      fun j => artin_galois_prop_lem_3028 (hS.size.1 j) (by change g ≤ G^[1] g; omega)⟩ h_mem_hyp_3848
    (fun f hf => hS.base ▸ h_step_hyp_9288 f hf)
  let B' := {p : B × (Fin X.s → Fin n) // abelianHeightsDef_608 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}
  let ξ : B' → Fin X.s → X.K := fun p => ι ∘ u p.1.1 ∘ p.1.2
  have h_step_hyp_24042 := prime_exists_lem hG g
  set matrixLinearDef_936 := g + g * (g + 1) ^ g
  have h_ideal_norm_ideal_hyp_18 : g ≤ matrixLinearDef_936 := Nat.le_add_right _ _
  have hB' : card B' ≤ matrixLinearDef_936 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : n ^ X.s ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : card B ≤ g := by omega
    calc card B * n ^ X.s ≤ g * (g + 1) ^ g := Nat.mul_le_mul h2 h1
      _ ≤ matrixLinearDef_936 := Nat.le_add_left _ _
  obtain ⟨h_step_hyp_51662, hFg, hgate⟩ := discr_finrank_log_exists_lem_2 hG gate (polynomial_rings_prop_lem_1226 hS h_ideal_norm_ideal_hyp_18) B' ξ hB'
    (fun β i => artin_galois_prop_lem_3028 (hu _ _) h_ideal_norm_ideal_hyp_18) (fun β => β.2)
  have h_le_hyp_8824 : matrixLinearDef_936 ≤ G matrixLinearDef_936 := by have := witt_subspace_le_lem_236 hG matrixLinearDef_936; omega
  obtain ⟨h_step_hyp_36322, val_fld_2760, h_le_hyp_668⟩ := nat_deg_ne_zero_of_coeff_lem E (G matrixLinearDef_936) (γ ⊕ μ) (Sum.elim c w) h_step_hyp_51662
    ⟨by change card τ ≤ G matrixLinearDef_936; omega, by rw [Fintype.card_sum]; omega, fun l => by
      rcases l with j | l
      exacts [artin_galois_prop_lem_3028 (hS.size.1 j) (by omega), artin_galois_prop_lem_3028 (hS.size.2.1 l) (by omega)]⟩ hFg
    (fun f _ => by rw [hS.top]; exact IntermediateField.mem_top)
  let V : Finset X.K := Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
    Finset.univ.image (fun a => ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)))
  have h_le_hyp_6386 : ∀ a i, ι (u a i) ∈ V := fun a i => Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun q : B × Fin n => ι (u q.1 q.2)) (Finset.mem_univ (a, i)))
  have h_ideal_eq_hyp : ∀ a, ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) ∈ V := fun a => Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun a => ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a))) (Finset.mem_univ a))
  have polynomial_rings_le_lem_1622 : ∀ x ∈ V, AlgOfSize g y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
    exacts [hu q.1 q.2, (hj q).2]
  have hVc : V.card ≤ g * g + g := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_image_le).trans ?_)
      ((Finset.card_image_le).trans ?_))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Finset.card_univ]; omega
  have h_step_hyp_61286 : FewOptimal (2 * (g * g + g) + G g) y (V ∪ V.image (·⁻¹)) := by
    refine ⟨(Finset.card_union_le _ _).trans (by have := Finset.card_image_le (s := V) (f := (·⁻¹)); omega),
      fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with h | h
    · exact artin_galois_prop_lem_3028 (polynomial_rings_le_lem_1622 x h) (by omega)
    · obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.1 h
      exact artin_galois_prop_lem_3028 (h_eq_hyp_746.1 E g x x (polynomial_rings_le_lem_1622 x hxV) (polynomial_rings_le_lem_1622 x hxV)).2.2.2.1 (by omega)
  set g₁ := matrixLinearDef_936 + 2 * (g + 1) + G (G matrixLinearDef_936) * (g + 1)
  have h_step_hyp_39190 : G g + G (G g) + G matrixLinearDef_936 + G (G matrixLinearDef_936) + (2 * (g * g + g) + G g) ≤ G' g :=
    h_step_hyp_24042.2.1.trans ((core_arithmetic_le_lem_2330 hG (by omega : 8 ≤ 99) le_rfl).trans (hL.2 g))
  have core_arithmetic_le_lem_6338 : g₁ ≤ G^[8] g := h_step_hyp_24042.2.2
  have hG₁ : G g₁ ≤ G' g :=
    ((artin_galois_le_lem_2868 hG core_arithmetic_le_lem_6338 core_arithmetic_le_lem_6338).2.2.2).trans ((core_arithmetic_le_lem_2330 hG (by omega : 9 ≤ 99) le_rfl).trans (hL.2 g))
  refine ⟨h_step_hyp_48794 ∪ h_step_hyp_39470 ∪ h_step_hyp_51662 ∪ h_step_hyp_36322 ∪ (V ∪ V.image (·⁻¹)),
    artin_galois_prop_of_mvpoly_poly_lem_104 (artin_galois_prop_lem_998 (artin_galois_prop_lem_998 (artin_galois_prop_lem_998 (artin_galois_prop_lem_998 hFc val_fld_1424) hFg) val_fld_2760) h_step_hyp_61286) h_step_hyp_39190, ?_⟩
  intro F _ _ g' r hg' hr z J hz matrix_eq_zero_lem_168 h_step_hyp_17692 h_ideal_hyp_148 a b hab
  have deriv_card_coeff_prop_lem : ∀ f ∈ h_step_hyp_48794, f ∈ z.A := fun f h => hz f (by simp [h])
  have matrix_linear_eq_lem_13028 : ∀ f ∈ h_step_hyp_39470, f ∈ z.A := fun f h => hz f (by simp [h])
  have h_mem_hyp_4080 : ∀ f ∈ h_step_hyp_51662, f ∈ z.A := fun f h => hz f (by simp [h])
  have hz2 : ∀ f ∈ h_step_hyp_36322, f ∈ z.A := fun f h => hz f (by simp [h])
  have hzV : ∀ x ∈ V, x ∈ z.A ∧ x⁻¹ ∈ z.A := fun x hx =>
    ⟨hz x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)),
      hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))⟩
  have hgg' : g ≤ g' := by omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have diff_on_diff_exists_lem_8 := discr_log_abs_le_lem_36 F
  have hM2 : 2 ≤ G' g' := by
    have := witt_subspace_le_lem_236 hG g'
    exact (by omega : 2 ≤ g' + 2).trans (this.trans ((core_arithmetic_le_lem_2330 hG (by omega : 1 ≤ 99) le_rfl).trans (hL.2 g')))
  set M : ℝ := (G' g' : ℝ) with hM
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast (by omega : 1 ≤ G' g')
  have h_matrix_hyp_10 : M ≤ J := calc
    M = M * 1 := (mul_one M).symm
    _ ≤ M * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ J := matrix_eq_zero_lem_168
  have hJ1 : 1 ≤ J := hM1.trans h_matrix_hyp_10
  have h_step_hyp_3808 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    (le_mul_of_one_le_left (log_height_le_lem_88 _) hM1).trans (h_step_hyp_17692 j)
  have h_sum_hyp_240 : M * ∑ j, ht (z.val (c j)) ≤ g * J := by
    rw [Finset.mul_sum]
    calc ∑ j, M * ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_step_hyp_17692 j
      _ = card γ * J := by simp
      _ ≤ g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : card γ ≤ g)) (by linarith)
  have h_le_hyp_1782 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hRS : ∀ f ∈ S, M * ht (z.val f) ≤ G (G g) * (g + 1) * J := fun f hf => by
    have h := hR1 F z matrix_linear_eq_lem_13028 f hf
    calc M * ht (z.val f) ≤ M * (G (G g) * (1 + ∑ j, ht (z.val (c j)))) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = G (G g) * (M + M * ∑ j, ht (z.val (c j))) := by ring
      _ ≤ G (G g) * (J + g * J) := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_1782
      _ = G (G g) * (g + 1) * J := by ring
  have h_eq_hyp_2060 : M * ∑ k : S, ht (z.val k) ≤ G g * (G (G g) * (g + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ k : S, M * ht (z.val k) ≤ ∑ _k : S, G (G g) * (g + 1) * J :=
          Finset.sum_le_sum fun k _ => hRS k k.2
      _ = S.card * (G (G g) * (g + 1) * J) := by simp
      _ ≤ G g * (G (G g) * (g + 1) * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_mem_hyp_3848.1) (by positivity)
  have h_le_hyp_2806 : ((G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast h_step_hyp_24042.1.trans ((core_arithmetic_le_lem_2330 hG (by omega : 6 ≤ 99) hgg').trans (hL.2 g'))
  have h_step_hyp_47216 : (G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)) ≤ J := by
    have hN : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    have h1 : M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1))) ≤ M * J := by
      calc M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)))
          = (M * G g + M * ∑ k : S, ht (z.val k)) * (2 * (g + 1)) := by ring
        _ ≤ (G g * J + G g * (G (G g) * (g + 1) * J)) * (2 * (g + 1)) := by
          have e1 : M * G g ≤ G g * J := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_matrix_hyp_10 hN
          exact mul_le_mul_of_nonneg_right (add_le_add e1 h_eq_hyp_2060) (by positivity)
        _ = (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) * J := by ring
        _ ≤ M * J := mul_le_mul_of_nonneg_right h_le_hyp_2806 (by linarith)
    exact le_of_mul_le_mul_left h1 (by linarith)
  obtain ⟨a', b', hab'⟩ := compare F B B' (Fin n) (Fin X.s) S (fun β => z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i))
    (fun k => z.val k) (z.val ψ) (G g) (hcon F z deriv_card_coeff_prop_lem).1
    (fun β => polynomial_rings_ne_zero_lem_4 z ((map_ne_zero ι).mpr (hj β).1) (hzV _ (h_ideal_eq_hyp β)).1 (hzV _ (h_ideal_eq_hyp β)).2)
    (fun β i => polynomial_rings_ne_zero_lem_4 z ((map_ne_zero ι).mpr (artin_galois_ne_zero_lem_378 (hj β).1 i)) (hzV _ (h_le_hyp_6386 β i)).1
      (hzV _ (h_le_hyp_6386 β i)).2)
    (fun v m hm hk β => by
      obtain ⟨e, coeff_ne_zero_of_val_lem, h1, h2⟩ := (hcon F z deriv_card_coeff_prop_lem).2 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => coeff_ne_zero_of_val_lem (by rw [show abelianHeightsDef_608 X.D (ι ∘ u β ∘ e) = 0 from h0, artin_galois_eq_zero_lem_6])⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  set norm_sum_ne_zero_of_deriv_lem := infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i)) a' b'
  have matrix_eq_lem_1888 : 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J ≤ norm_sum_ne_zero_of_deriv_lem := by
    have hg1 : (0 : ℝ) ≤ g + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hab' hg1
    have h2 := mul_le_mul_of_nonneg_left h_step_hyp_47216 hd.le
    have h3 : (finrank ℚ F : ℝ) * J ≤ 2 * (g + 1) * norm_sum_ne_zero_of_deriv_lem := by linear_combination 2 * hab + 2 * h1 + h2
    rw [show 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J = finrank ℚ F * J / (2 * (g + 1)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hG₂ : G (g₁ + g') ≤ G' g' := by
    have a1 := (artin_galois_le_lem_2868 hG (core_arithmetic_le_lem_6338.trans (core_arithmetic_le_lem_2330 hG le_rfl hgg')) (core_arithmetic_le_lem_6642 hG (le_refl g') (by omega : 0 ≤ 8))).1
    exact (artin_galois_le_lem_2868 hG a1 a1).2.2.2.trans ((core_arithmetic_le_lem_2330 hG (by omega : 10 ≤ 99) le_rfl).trans (hL.2 g'))
  have h_le_hyp_12576 : (G (g₁ + g') : ℝ) ≤ M := by rw [hM]; exact_mod_cast hG₂
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have hrel := hgate g₁ (1 / (2 * ((g : ℝ) + 1))) ((G (G matrixLinearDef_936) * (g + 1) : ℕ) : ℝ) (by omega)
    (by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : 2 * (g + 1) ≤ g₁))
    (by exact_mod_cast (by omega : G (G matrixLinearDef_936) * (g + 1) ≤ g₁))
    F (g₁ + g') r (by omega)
    (by push_cast; rw [add_mul]; linarith [mul_nonneg (Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁) hr0.le])
    z J h_mem_hyp_4080
    (le_trans (mul_le_mul_of_nonneg_right h_le_hyp_12576 (by linarith)) matrix_eq_zero_lem_168)
    (fun j => le_trans (mul_le_mul_of_nonneg_right h_le_hyp_12576 (log_height_le_lem_88 _)) (h_step_hyp_17692 j))
    (fun f hf => by
      have h := h_le_hyp_668 F z hz2 f hf
      rw [Fintype.sum_sum_type] at h
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have mvpoly_poly_supp_mem_lem_114 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
        calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_step_hyp_3808 j
          _ = card γ * J := by simp
      have h_step_hyp_14074 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
        calc ∑ l, ht (z.val (w l)) ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => h_ideal_hyp_148 l
          _ = card μ * J := by simp
      have h_le_hyp_7870 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
      have hH : (0 : ℝ) ≤ G (G matrixLinearDef_936) := Nat.cast_nonneg _
      push_cast
      calc ht (z.val f) ≤ G (G matrixLinearDef_936) * (1 + (∑ j, ht (z.val (c j)) + ∑ l, ht (z.val (w l)))) := h
        _ ≤ G (G matrixLinearDef_936) * ((g + 1) * J) := by
          have h4 : ((card γ : ℝ) + card μ) * J ≤ g * J := mul_le_mul_of_nonneg_right h_le_hyp_7870 (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) hH
        _ = G (G matrixLinearDef_936) * (g + 1) * J := by ring)
    a' b' matrix_eq_lem_1888
  exact abelian_heights_prop_lem_492 hrel hG₁

end Arithmetic2.V.EffectiveForm.Field
