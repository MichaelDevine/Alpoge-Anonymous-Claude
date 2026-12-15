module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F]

private theorem polynomial_rings_eq_lem_4206 (z : CoreArithmeticNs62 K F) {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  unfold CoreArithmeticNs62.val; simp [h]

private theorem artin_galois_eq_zero_lem_6 (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]; exact map_zero z.φ

private theorem tensor_liouville_eq_zero_lem_2 (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem _)]; exact map_one z.φ

private theorem polynomial_rings_ne_zero_lem_4 (z : CoreArithmeticNs62 K F) {x : K} (hx : x ≠ 0) (h : x ∈ z.A) (h' : x⁻¹ ∈ z.A) :
    z.val x ≠ 0 := by
  have key : z.φ ⟨x, h⟩ * z.φ ⟨x⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hx)
  rw [polynomial_rings_eq_lem_4206 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

section Bounds
variable {G G' : ℕ → ℕ}

private theorem witt_subspace_le_lem_1242 (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem combinatorics_graph_le_lem_1332 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  nlinarith [witt_subspace_le_lem_1242 hG b]

private theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem abelian_heights_le_lem_742 (hL : Lift G G') {k b b' : ℕ} (hk : k ≤ 99) (hb : b ≤ b') :
    G^[k] b ≤ G' b' :=
  (combinatorics_graph_le_lem_1586 hL.1 hk hb).trans (hL.2 b')

private theorem abelian_heights_le_lem_614 (hG : CoreArithmeticNs3170 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ 6 * x ≤ G^[i + 1] b := by
  have h := witt_subspace_le_lem_1242 hG (G^[i] b)
  have hxy := Nat.mul_le_mul hx hy
  rw [Function.iterate_succ_apply']
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end Bounds

section ConvexMeasureNs2232

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private theorem polynomial_rings_prop_lem_1226 {g g' : ℕ} {X : PolynomialRingsNs44} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : Sized2 g X y c w) :
    Sized2 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => artin_galois_prop_lem_3028 h (hS.size.1 j),
    fun l => artin_galois_prop_lem_3028 h (hS.size.2.1 l), fun i => artin_galois_prop_lem_3028 h (hS.size.2.2 i)⟩

private theorem artin_galois_prop_lem_80 {g : ℕ} {τ K : Type} [Field K] {y : τ → K} {S S' : Finset K}
    (h : FewOptimal g y S) (hS : S' ⊆ S) : FewOptimal g y S' :=
  ⟨(Finset.card_le_card hS).trans h.1, fun x hx => h.2 x (hS hx)⟩

private abbrev artinGaloisDef_576 (X : PolynomialRingsNs44) {τ : Type} [Fintype τ] (y : τ → X.K)
    (h : AlgebraicIndependent ℚ y) : ArtinGaloisNs758 where
  K := X.K
  τ := τ
  y := y
  indep := h

end ConvexMeasureNs2232

private theorem matrix_linear_ne_zero_lem_130 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] {d : ι → Derivation ℚ K K} {u : ι → K} (h : abelianHeightsDef_608 d u ≠ 0) (i : ι) :
    u i ≠ 0 := by
  intro hi
  apply h
  unfold abelianHeightsDef_608
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private theorem abelian_heights_prop_lem_492 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ}
    {t : σ → F} (h : e ≤ e') (hr : IsMvpolyPolyExistsPred246 e r t) : IsMvpolyPolyExistsPred246 e' r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := hr
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht; positivity

private abbrev FinrankStruct144 (X : PolynomialRingsNs44) {K₀ B : Type} [Field K₀] (ι : K₀ →+* X.K) {n : ℕ}
    (u : B → Fin n → K₀) : Type :=
  {p : B × (Fin X.s → Fin n) // abelianHeightsDef_608 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}

section Arithmetic

private theorem artin_galois_le_lem_1584 {Λ J K t s n g : ℝ} (h_le_hyp_14122 : Λ ≤ J) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hn : n ≤ g)
    (matrix_eq_zero_lem_168 : 0 ≤ J) (ht : t ≤ K * (1 + s)) (hs : Λ * s ≤ n * J) : Λ * t ≤ K * (1 + g) * J := by
  have h1 := mul_le_mul_of_nonneg_left ht hΛ
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add h_le_hyp_14122 (hs.trans (mul_le_mul_of_nonneg_right hn matrix_eq_zero_lem_168))) hK
  linarith

private theorem artin_galois_le_lem_3504 {Λ J N K s m : ℝ} (h_le_hyp_14122 : Λ ≤ J) (hN : 0 ≤ N) (h_step_hyp_28052 : 0 ≤ K * J)
    (hm : m ≤ N) (hs : Λ * s ≤ m * (K * J)) : Λ * (N + s) ≤ (N + N * K) * J := by
  have h1 := mul_le_mul_of_nonneg_right hm h_step_hyp_28052
  have h2 := mul_le_mul_of_nonneg_right h_le_hyp_14122 hN
  linarith

private theorem artin_galois_le_lem_476 {Λ J M A k : ℝ} (hΛ : 0 < Λ) (hk : 0 ≤ k) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hM : k * M ≤ Λ) (hA : Λ * A ≤ M * J) : k * A ≤ J := by
  refine le_of_mul_le_mul_left ?_ hΛ
  have h1 := mul_le_mul_of_nonneg_left hA hk
  have h2 := mul_le_mul_of_nonneg_right hM matrix_eq_zero_lem_168
  linarith

private theorem artin_galois_le_lem_2490 {d J k S S' A : ℝ} (hd : 0 < d) (hk : 0 < k) (h : d * J ≤ k * S)
    (h' : S ≤ S' + d * A) (hA : 2 * k * A ≤ J) : 1 / (2 * k) * d * J ≤ S' := by
  rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left h' hk.le
  have h2 := mul_le_mul_of_nonneg_left hA hd.le
  linarith

private theorem artin_galois_le_lem_1742 {t K s₁ s₂ a b g J : ℝ} (hK : 0 ≤ K) (matrix_eq_zero_lem_168 : 1 ≤ J)
    (ht : t ≤ K * (1 + (s₁ + s₂))) (h₁ : s₁ ≤ a * J) (h₂ : s₂ ≤ b * J) (hab : a + b ≤ g) :
    t ≤ K * (g + 1) * J := by
  have h3 := mul_le_mul_of_nonneg_right hab (by linarith : (0 : ℝ) ≤ J)
  have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 + (s₁ + s₂) ≤ (g + 1) * J) hK
  linarith

end Arithmetic

private theorem discr_finrank_log_exists_lem_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (gate : IsWittSubspaceExistsPred102 G) (g : ℕ) (X : PolynomialRingsNs44)
    {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K)
    (hS : Sized2 g X y c w) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g)
    (hξ : ∀ β i, AlgOfSize g y (ξ β i)) (hj : ∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, FewOptimal (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : CoreArithmeticNs62 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
          G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
          (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b, δ * finrank ℚ F * J ≤
            infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          IsMvpolyPolyExistsPred246 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ matrix_eq_zero_lem_168 _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [abelianHeightsDef_608, Matrix.det_isEmpty, tensor_liouville_eq_zero_lem_2]
    rw [h1] at hle
    have h0 : infPlaceFinPlaceDef_4 (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by
      simp [infPlaceFinPlaceDef_4]
    have prop_fld_1244 : 0 < δ := by
      by_contra h; push Not at h; nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have val_fld_2938 : (1 : ℝ) ≤ G g₂ := by exact_mod_cast (by nlinarith [witt_subspace_le_lem_1242 hG g₂] : 1 ≤ G g₂)
    have hJ1 : 1 ≤ J := by nlinarith [discr_log_abs_le_lem_36 F]
    rw [h0] at hle
    exact absurd hle (not_le.mpr (by positivity))
  · exact gate g X τ γ ι y c w hS hs B ξ hB hξ hj

theorem artin_galois_eq_lem_7396 : IsWittSubspaceEqPred932 := by
  intro compare G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 nat_deg_ne_zero_of_coeff_lem contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n deriv_sum_eq_of_coeff_lem
    T₀ hT B _ u hnB hu h_step_hyp_5298
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have hg0 : g ≤ G g := combinatorics_graph_le_lem_1332 hG g
  obtain ⟨ψ, Sc, h_step_hyp_48794, h_step_hyp_58210, h_step_hyp_41026, h_step_hyp_54726, hcon⟩ :=
    contraction g X τ γ μ y c w hS K₀ hfg ι n deriv_sum_eq_of_coeff_lem T₀ hT B u hnB hu h_step_hyp_5298
  have h_le_hyp_8008 : card (FinrankStruct144 X ι u) ≤ G g := by
    calc card (FinrankStruct144 X ι u) ≤ card (B × (Fin X.s → Fin n)) := Fintype.card_subtype_le _
      _ = card B * n ^ X.s := by simp [Fintype.card_prod]
      _ ≤ (g + 2) * (g + 2) ^ (g + 1) :=
          Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (g + 2) ^ (g + 2) := by ring
      _ ≤ G g := hG.2 g
  obtain ⟨h_step_hyp_51662, h_step_hyp_29300, hgate⟩ := discr_finrank_log_exists_lem_2 hG gate (G g) X y c w (polynomial_rings_prop_lem_1226 hg0 hS) (FinrankStruct144 X ι u)
    (fun β => ι ∘ u β.1.1 ∘ β.1.2) h_le_hyp_8008 (fun β i => artin_galois_prop_lem_3028 hg0 (hu _ _)) fun β => β.2
  obtain ⟨h_step_hyp_39470, h_step_hyp_30560, hR1⟩ := nat_deg_ne_zero_of_coeff_lem (artinGaloisDef_576 X y hS.indep) (G g) γ c Sc
    ⟨show card τ ≤ _ by omega, by omega, fun j => artin_galois_prop_lem_3028 hg0 (hS.size.1 j)⟩
    (artin_galois_prop_lem_80 h_step_hyp_58210 h_step_hyp_54726) fun f hf => by have h := h_step_hyp_41026 f hf; rw [hS.base] at h; exact h
  have hgg : g ≤ G (G g) := hg0.trans (combinatorics_graph_le_lem_1332 hG _)
  obtain ⟨h_step_hyp_36322, h_step_hyp_19368, h_le_hyp_668⟩ := nat_deg_ne_zero_of_coeff_lem (artinGaloisDef_576 X y hS.indep) (G (G g)) (γ ⊕ μ) (Sum.elim c w) h_step_hyp_51662
    ⟨show card τ ≤ _ by omega, by simp only [Fintype.card_sum]; omega,
      fun l => artin_galois_prop_lem_3028 hgg (l.rec (hS.size.1 ·) (hS.size.2.1 ·))⟩
    h_step_hyp_29300 fun f _ => by
      have h : f ∈ (⊤ : IntermediateField ℚ X.K) := IntermediateField.mem_top
      rw [← hS.top] at h; exact h
  obtain ⟨U, h_eq_hyp_734, h_eq_hyp_1366, hU, hUcard⟩ : ∃ U : Finset X.K, (∀ a i, ι (u a i) ∈ U) ∧
      (∀ a, ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) ∈ U) ∧ (∀ x ∈ U, x ≠ 0 ∧ AlgOfSize g y x) ∧
      U.card ≤ g * g + g := by
    refine ⟨Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
      Finset.univ.image (fun a => ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a))), fun a i => Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), fun a => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a)), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨q, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨(map_ne_zero ι).mpr (matrix_linear_ne_zero_lem_130 (h_step_hyp_5298 q.1).1 q.2), hu q.1 q.2⟩
      · exact ⟨(map_ne_zero ι).mpr (h_step_hyp_5298 a).1, (h_step_hyp_5298 a).2⟩
    · calc _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (B × Fin n)).card + (Finset.univ : Finset B).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = card B * n + card B := by simp
        _ ≤ g * g + g := by gcongr <;> omega
  have hi : ∀ i, 1 ≤ i → G g ≤ G^[i] g := fun i h1 =>
    combinatorics_graph_le_lem_1586 (i := 1) hG h1 le_rfl
  have core_arithmetic_le_lem_5274 : G g ≤ G (G g) := hi 2 (by norm_num)
  have core_arithmetic_le_lem_3478 : G g ≤ G (G (G g)) := hi 3 (by norm_num)
  have core_arithmetic_le_lem_2844 : G (G g) ≤ G (G (G g)) := combinatorics_graph_le_lem_1586 (i := 2) (j := 3) hG (by norm_num) le_rfl
  have h_le_hyp_13438 : g * g + g ≤ G (G (G g)) := le_trans (by nlinarith [witt_subspace_le_lem_1242 hG g]) core_arithmetic_le_lem_3478
  have hg1 : 2 * (g + 1) ≤ G g := by nlinarith [witt_subspace_le_lem_1242 hG g]
  refine ⟨h_step_hyp_48794 ∪ h_step_hyp_51662 ∪ h_step_hyp_39470 ∪ h_step_hyp_36322 ∪ U ∪ U.image (·⁻¹), ⟨?_, ?_⟩, ?_⟩
  · calc _ ≤ h_step_hyp_48794.card + h_step_hyp_51662.card + h_step_hyp_39470.card + h_step_hyp_36322.card + U.card + (U.image (·⁻¹)).card := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          exact Finset.card_union_le _ _
      _ ≤ 6 * G (G (G g)) := by
          have := Finset.card_image_le (s := U) (f := (·⁻¹))
          have := h_step_hyp_58210.1
          have := h_step_hyp_29300.1
          have := h_step_hyp_30560.1
          have := h_step_hyp_19368.1
          omega
      _ ≤ G^[4] g := (abelian_heights_le_lem_614 (i := 3) hG le_rfl le_rfl).2.2
      _ ≤ G' g := abelian_heights_le_lem_742 hL (by norm_num) le_rfl
  · intro x hx
    obtain hx | hx | hx | hx | hx | hx :
        x ∈ h_step_hyp_48794 ∨ x ∈ h_step_hyp_51662 ∨ x ∈ h_step_hyp_39470 ∨ x ∈ h_step_hyp_36322 ∨ x ∈ U ∨ x ∈ U.image (·⁻¹) := by
      simpa only [Finset.mem_union, or_assoc] using hx
    · exact artin_galois_prop_lem_3028 (abelian_heights_le_lem_742 (k := 1) hL (by norm_num) le_rfl) (h_step_hyp_58210.2 x hx)
    · exact artin_galois_prop_lem_3028 (abelian_heights_le_lem_742 (k := 2) hL (by norm_num) le_rfl) (h_step_hyp_29300.2 x hx)
    · exact artin_galois_prop_lem_3028 (abelian_heights_le_lem_742 (k := 2) hL (by norm_num) le_rfl) (h_step_hyp_30560.2 x hx)
    · exact artin_galois_prop_lem_3028 (abelian_heights_le_lem_742 (k := 3) hL (by norm_num) le_rfl) (h_step_hyp_19368.2 x hx)
    · exact artin_galois_prop_lem_3028 (abelian_heights_le_lem_742 (k := 0) hL (by norm_num) le_rfl) (hU x hx).2
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      exact artin_galois_prop_lem_3028 (abelian_heights_le_lem_742 (k := 1) hL (by norm_num) le_rfl)
        (witt_subspace_eq_of_mvpoly_poly_lem_350.1 (artinGaloisDef_576 X y hS.indep) g x' x' (hU x' hx').2 (hU x' hx').2).2.2.2.1
  intro F _ _ g' r hg' hr z J h𝒢 hdisc h_step_hyp_17692 h_ideal_hyp_148 a b hab
  have deriv_card_coeff_prop_lem : ∀ f ∈ h_step_hyp_48794, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ hf
  have h_mem_hyp_4080 : ∀ f ∈ h_step_hyp_51662, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_right _ hf
  have matrix_linear_eq_lem_13028 : ∀ f ∈ h_step_hyp_39470, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have hz2 : ∀ f ∈ h_step_hyp_36322, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have h_mem_hyp_1992 : ∀ x ∈ U, z.val x ≠ 0 := fun x hx => polynomial_rings_ne_zero_lem_4 z (hU x hx).1
    (h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    (h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (G' g' : ℝ) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hdisc h_step_hyp_17692
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_le_hyp_7142 : (1 : ℝ) ≤ Λ := by
    rw [← hΛ]
    exact_mod_cast le_trans (by nlinarith [witt_subspace_le_lem_1242 hG g'] : 1 ≤ G g')
      (abelian_heights_le_lem_742 (k := 1) hL (by norm_num) le_rfl)
  have h_le_hyp_14122 : Λ ≤ J := by
    have := mul_le_mul_of_nonneg_left (by linarith [discr_log_abs_le_lem_36 F] :
      (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|) (by linarith : (0 : ℝ) ≤ Λ)
    linarith
  have hJ1 : 1 ≤ J := h_le_hyp_7142.trans h_le_hyp_14122
  have h_step_hyp_3808 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    le_trans (le_mul_of_one_le_left (log_height_le_lem_88 _) h_le_hyp_7142) (h_step_hyp_17692 j)
  obtain ⟨hψ, h_eventually_hyp_128⟩ := hcon F z deriv_card_coeff_prop_lem
  obtain ⟨a', b', hab'⟩ := compare F B (FinrankStruct144 X ι u) (Fin n) (Fin X.s) Sc
    (fun β => z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β)))) (fun β i => z.val (ι (u β i)))
    (fun β => z.val (abelianHeightsDef_608 X.D (ι ∘ u β.1.1 ∘ β.1.2))) (fun β i => z.val ((ι ∘ u β.1.1 ∘ β.1.2) i))
    (fun k => z.val k) (z.val ψ) (G g) hψ (fun β => h_mem_hyp_1992 _ (h_eq_hyp_1366 β)) (fun β i => h_mem_hyp_1992 _ (h_eq_hyp_734 β i))
    (fun v m hm hk β => by
      obtain ⟨e, coeff_ne_zero_of_val_lem, h1, h2⟩ := h_eventually_hyp_128 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => coeff_ne_zero_of_val_lem ((congrArg z.val h0).trans (artin_galois_eq_zero_lem_6 z))⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  have hγ : (card γ : ℝ) ≤ g := by exact_mod_cast (by omega : card γ ≤ g)
  have mvpoly_poly_supp_mem_lem_114 : Λ * ∑ j, ht (z.val (c j)) ≤ card γ * J := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_step_hyp_17692 j
      _ = card γ * J := by simp
  have hSc : Λ * ∑ k : Sc, ht (z.val k) ≤ Sc.card * (G (G g) * (1 + g) * J) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _k : Sc, (G (G g) * (1 + g) * J : ℝ) := Finset.sum_le_sum fun k _ =>
          artin_galois_le_lem_1584 h_le_hyp_14122 (by linarith) (Nat.cast_nonneg _) hγ (by linarith)
            (hR1 F z matrix_linear_eq_lem_13028 k k.2) mvpoly_poly_supp_mem_lem_114
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hA := artin_galois_le_lem_3504 h_le_hyp_14122 (Nat.cast_nonneg (G g))
    (mul_nonneg (by positivity) (by linarith)) (by exact_mod_cast (artin_galois_prop_lem_80 h_step_hyp_58210 h_step_hyp_54726).1) hSc
  have hN1 : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G' g' := by
    have witt_subspace_eq_lem_336 : G (G g) * (1 + g) ≤ G^[3] g :=
      (abelian_heights_le_lem_614 (i := 2) hG le_rfl ((by omega : 1 + g ≤ G g).trans core_arithmetic_le_lem_5274)).2.1
    have core_arithmetic_exists_lem_182 : G g * (G (G g) * (1 + g)) ≤ G^[4] g :=
      (abelian_heights_le_lem_614 (i := 3) hG (hi 3 (by norm_num)) witt_subspace_eq_lem_336).2.1
    have matrix_linear_ne_zero_lem_334 : G g + G g * (G (G g) * (1 + g)) ≤ G^[5] g :=
      (abelian_heights_le_lem_614 (i := 4) hG (hi 4 (by norm_num)) core_arithmetic_exists_lem_182).1
    have core_arithmetic_exists_lem_1208 : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G^[6] g :=
      (abelian_heights_le_lem_614 (i := 5) hG (hg1.trans (hi 5 (by norm_num))) matrix_linear_ne_zero_lem_334).2.1
    exact core_arithmetic_exists_lem_1208.trans (abelian_heights_le_lem_742 hL (by norm_num) (by omega))
  have h_eq_hyp_562 : 2 * ((g : ℝ) + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ Λ := by
    rw [← hΛ]; exact_mod_cast hN1
  have hA2 := artin_galois_le_lem_476 (by linarith) (by positivity) (by linarith) h_eq_hyp_562 hA
  have h_eq_hyp_6426 := artin_galois_le_lem_2490 hd (by positivity) hab hab' hA2
  have hC : ∀ f ∈ h_step_hyp_51662, ht (z.val f) ≤ ((G (G (G g)) * (g + 1) : ℕ) : ℝ) * J := by
    intro f hf
    have h1 := h_le_hyp_668 F z hz2 f hf
    rw [Fintype.sum_sum_type] at h1
    have h2 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
      calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_step_hyp_3808 j
        _ = card γ * J := by simp
    have h3 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
      calc _ ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => h_ideal_hyp_148 l
        _ = card μ * J := by simp
    have h_le_hyp_7870 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact artin_galois_le_lem_1742 (Nat.cast_nonneg _) hJ1 h1 h2 h3 h_le_hyp_7870
  have prop_fld_854 : G (G^[4] g + g') ≤ G' g' := by
    have h5 : G^[4] g + g' ≤ G^[5] g' := (abelian_heights_le_lem_614 (i := 4) hG
      (combinatorics_graph_le_lem_1586 hG le_rfl (by omega))
      (combinatorics_graph_le_lem_1586 (i := 0) hG (by norm_num) le_rfl)).1
    calc G (G^[4] g + g') ≤ G (G^[5] g') := hG.1 h5
      _ = G^[6] g' := (Function.iterate_succ_apply' G 5 g').symm
      _ ≤ G' g' := abelian_heights_le_lem_742 hL (by norm_num) le_rfl
  have h_le_hyp_13606 : (G (G^[4] g + g') : ℝ) ≤ Λ := by rw [← hΛ]; exact_mod_cast prop_fld_854
  have hr0 : 0 ≤ r := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') h.le]
  have hδ1 : (1 : ℝ) ≤ (G^[4] g : ℕ) * (1 / (2 * (g + 1 : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hg1.trans (hi 4 (by norm_num))
  have val_fld_5610 : ((G (G (G g)) * (g + 1) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) := by
    have h : G (G (G g)) * (g + 1) ≤ G^[4] g := (abelian_heights_le_lem_614 (i := 3) hG le_rfl
      ((by omega : g + 1 ≤ G g).trans (hi 3 (by norm_num)))).2.1
    exact_mod_cast h
  have hr1 : (1 : ℝ) ≤ ((G^[4] g + g' : ℕ) : ℝ) * r := by
    rw [Nat.cast_add, add_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (G^[4] g) : (0 : ℝ) ≤ _) hr0]
  have h_discr_log_le_hyp_2 : (G (G^[4] g + g') : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J :=
    (mul_le_mul_of_nonneg_right h_le_hyp_13606 (by linarith [discr_log_abs_le_lem_36 F])).trans hdisc
  have hc1 : ∀ j, (G (G^[4] g + g') : ℝ) * ht (z.val (c j)) ≤ J := fun j =>
    (mul_le_mul_of_nonneg_right h_le_hyp_13606 (log_height_le_lem_88 _)).trans (h_step_hyp_17692 j)
  have hd' : G^[4] g + finrank ℚ F ≤ G^[4] g + g' := by omega
  have hrel := hgate (G^[4] g) (1 / (2 * (g + 1 : ℝ))) ((G (G (G g)) * (g + 1) : ℕ) : ℝ)
    (hi 4 (by norm_num)) hδ1 val_fld_5610 F (G^[4] g + g') r hd' hr1 z J h_mem_hyp_4080 h_discr_log_le_hyp_2 hc1 hC
    a' b' h_eq_hyp_6426
  rw [← Function.iterate_succ_apply' G 4 g] at hrel
  exact abelian_heights_prop_lem_492 (abelian_heights_le_lem_742 hL (by norm_num) le_rfl) hrel

end Arithmetic2.V.EffectiveForm.Field
