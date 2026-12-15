module
public import Proofs.CoreArithmetic.LogCotangentPolynomialRingsNs284
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2
public import Proofs.AbelianHeights.LogCotangentAbelianHeightsLePart2
public import Proofs.PolynomialRings.PolynomialRingsNs262PolynomialRingsEq
public import Proofs.ArtinGalois.PolynomialRingsNs262ArtinGaloisNs3134

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

namespace PolynomialRingsNs262

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {τ : Type} {q : MvPolynomial τ ℤ} (h : Arithmetic2.V.EffectiveForm.Bounded2 g q) (hg : g ≤ g') :
    Arithmetic2.V.EffectiveForm.Bounded2 g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_292 {g g' : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} (h : PolynomialRingsNs1504 g θ ρ ω) (hg : g ≤ g') :
    PolynomialRingsNs1504 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, h_step_hyp_38966, h_step_hyp_47262⟩, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
  refine ⟨h1, ⟨μ, hμ, witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_38966 hg, h_step_hyp_47262⟩, h3.trans hg, h4.trans hg, h5.trans hg, core_arithmetic_eq_lem_23628.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i
    exact ⟨q, witt_subspace_prop_of_mvpoly_poly_lem_190 hq hg, e⟩
  · obtain ⟨q, hq, e⟩ := h_dvd_hyp_98 a b l
    exact ⟨q, witt_subspace_prop_of_mvpoly_poly_lem_190 hq hg, e⟩

theorem abelian_heights_le_lem_908 (g : ℕ) : g ≤ abelianHeightsDef_646 g := by
  unfold abelianHeightsDef_646
  calc g ≤ g + 2 := by omega
    _ = (g + 2) ^ 1 := (pow_one _).symm
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem abelian_heights_le_lem_288 {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ abelianHeightsDef_646 g := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  unfold abelianHeightsDef_646
  calc (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ 2 * ((g + 2) ^ 2) ^ g :=
        Nat.mul_le_mul h1 ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr))
    _ = (g + 2) ^ (2 * g + 2) := by generalize g + 2 = x; ring
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem abelian_heights_le_lem_400 {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g) ≤ abelianHeightsDef_646 g ^ 4 ∧
      (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
        ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2) ≤ abelianHeightsDef_646 g ^ 5 := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : g ^ 2 + g ≤ (g + 2) ^ 2 := by nlinarith
  have h3 : g + 1 ≤ g + 2 := by omega
  have hN : (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ (2 * g) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr)
  have hb : 1 ≤ g + 2 := by omega
  unfold abelianHeightsDef_646
  constructor
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 3 * (g + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 3)) h2
      _ = (g + 2) ^ (6 * g + 4) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ ((4 * g + 16) * 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((g + 2) ^ (4 * g + 16)) ^ 4 := pow_mul _ _ _
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
          ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 2 *
          ((g + 2) ^ (2 * g) * ((g + 2) ^ 2 * (g + 2)) + ((g + 2) ^ (2 * g)) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 2))
            (Nat.add_le_add (Nat.mul_le_mul hN (Nat.mul_le_mul h2 h3)) (Nat.pow_le_pow_left hN 2))
      _ = (g + 2) ^ (6 * g + 5) + (g + 2) ^ (8 * g + 2) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ (20 * g + 79) + (g + 2) ^ (20 * g + 79) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ (g + 2) ^ (20 * g + 79) * (g + 2) := by
          have := Nat.mul_le_mul_left ((g + 2) ^ (20 * g + 79)) (show 2 ≤ g + 2 by omega)
          omega
      _ = (g + 2) ^ (20 * g + 80) := (pow_succ _ _).symm
      _ = ((g + 2) ^ (4 * g + 16)) ^ 5 := by rw [← pow_mul]; congr 1; ring

variable {F : Type} [Field F] {r d : ℕ}

theorem log_height_supp_le_of_finrank_lem [NumberField F] {g : ℕ} (hr : r + 1 ≤ g) {s : Fin (g ^ 2 + 1) → ℕ}
    (w : ∀ d : Fin (g ^ 2 + 1), Fin (s d) → ArtinGaloisNs3134 r d → F)
    (hs : ∀ d, s d ≤ Fintype.card (ArtinGaloisNs3134 r d)) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ d i e, logHeight₁ (w d i e) ≤
      s d * ((g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * finrank ℚ F) + (s d) ^ 2 * finrank ℚ F) :
    ∑ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), ∑ α ∈ (mvpolyPolySumDef_34 (w p.1 p.2)).support,
        logHeight₁ ((mvpolyPolySumDef_34 (w p.1 p.2)).coeff α) ≤
      (abelianHeightsDef_646 g : ℝ) ^ 4 * t + (abelianHeightsDef_646 g : ℝ) ^ 5 * finrank ℚ F := by
  classical
  obtain ⟨hK1, hK2⟩ := abelian_heights_le_lem_400 hr
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (ArtinGaloisNs3134 r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (mvpoly_poly_card_le_lem_70 r d).trans (Nat.pow_le_pow_left (by omega) _)
  have h_card_hyp_128 : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) := by
    rw [Fintype.card_sigma]
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : ℕ, N = (g ^ 2 + 1) ^ (r + 1) := ⟨_, rfl⟩
  rw [← h_step_hyp_57466] at hN h_card_hyp_128 hK1 hK2
  obtain ⟨polynomial_rings_eq_lem_3844, h_step_hyp_2716⟩ : ∃ polynomial_rings_eq_lem_3844 : ℝ, polynomial_rings_eq_lem_3844 = (finrank ℚ F : ℝ) := ⟨_, rfl⟩
  rw [← h_step_hyp_2716] at hw ⊢
  have h_eq_hyp_4166 : 0 ≤ polynomial_rings_eq_lem_3844 := by
    rw [h_step_hyp_2716]
    exact Nat.cast_nonneg _
  obtain ⟨Y, h_step_hyp_54166⟩ : ∃ Y : ℝ, Y = (g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * polynomial_rings_eq_lem_3844 := ⟨_, rfl⟩
  rw [← h_step_hyp_54166] at hw
  have hY : 0 ≤ Y := by
    rw [h_step_hyp_54166]
    have hg : (0 : ℝ) ≤ g ^ 2 + g := add_nonneg (pow_nonneg (Nat.cast_nonneg g) 2) (Nat.cast_nonneg g)
    exact add_nonneg (mul_nonneg hg ht)
      (mul_nonneg (mul_nonneg hg (add_nonneg (Nat.cast_nonneg g) zero_le_one)) h_eq_hyp_4166)
  have hper : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)),
      ∑ α ∈ (mvpolyPolySumDef_34 (w p.1 p.2)).support, logHeight₁ ((mvpolyPolySumDef_34 (w p.1 p.2)).coeff α) ≤
        N * (N * Y + N ^ 2 * polynomial_rings_eq_lem_3844) := by
    rintro ⟨d, i⟩
    have hsN : (s d : ℝ) ≤ N := by exact_mod_cast (hs d).trans (hN d)
    have h_le_hyp_2026 : (Fintype.card (ArtinGaloisNs3134 r d) : ℝ) ≤ N := by exact_mod_cast hN d
    have hX : (s d : ℝ) * Y + (s d : ℝ) ^ 2 * polynomial_rings_eq_lem_3844 ≤ N * Y + N ^ 2 * polynomial_rings_eq_lem_3844 :=
      add_le_add (mul_le_mul_of_nonneg_right hsN hY)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsN 2) h_eq_hyp_4166)
    calc ∑ α ∈ (mvpolyPolySumDef_34 (w d i)).support, logHeight₁ ((mvpolyPolySumDef_34 (w d i)).coeff α)
        ≤ ∑ e, logHeight₁ (w d i e) := log_height_supp_coeff_le_lem_2 _
      _ ≤ ∑ _e : ArtinGaloisNs3134 r d, ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * polynomial_rings_eq_lem_3844) :=
          Finset.sum_le_sum fun e _ => hw d i e
      _ = (Fintype.card (ArtinGaloisNs3134 r d) : ℝ) * ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * polynomial_rings_eq_lem_3844) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * (N * Y + N ^ 2 * polynomial_rings_eq_lem_3844) := mul_le_mul h_le_hyp_2026 hX
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) h_eq_hyp_4166)) (Nat.cast_nonneg _)
  have hcR : (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) ≤ (g ^ 2 + 1) * N := by
    exact_mod_cast h_card_hyp_128
  calc _ ≤ ∑ _p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (N : ℝ) * (N * Y + N ^ 2 * polynomial_rings_eq_lem_3844) :=
        Finset.sum_le_sum fun p _ => hper p
    _ = (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) * (N * (N * Y + N ^ 2 * polynomial_rings_eq_lem_3844)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((g ^ 2 + 1) * N : ℝ) * (N * (N * Y + N ^ 2 * polynomial_rings_eq_lem_3844)) :=
        mul_le_mul_of_nonneg_right hcR (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) h_eq_hyp_4166)))
    _ = ((g ^ 2 + 1) * N ^ 3 * (g ^ 2 + g) : ℝ) * t +
          ((g ^ 2 + 1) * N ^ 2 * (N * ((g ^ 2 + g) * (g + 1)) + N ^ 2) : ℝ) * polynomial_rings_eq_lem_3844 := by
        rw [h_step_hyp_54166]
        ring
    _ ≤ (abelianHeightsDef_646 g : ℝ) ^ 4 * t + (abelianHeightsDef_646 g : ℝ) ^ 5 * polynomial_rings_eq_lem_3844 :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) ht)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hK2) h_eq_hyp_4166)

theorem abelian_heights_le_lem_848 {a c S t δ polynomial_rings_eq_lem_3844 q mvpolyPolyDef_976 AbelianHeightsNs314 : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h_eq_hyp_4166 : 0 ≤ polynomial_rings_eq_lem_3844) (hq : 1 ≤ q)
    (hδ : 1 ≤ δ)
    (hS : S ≤ q ^ 4 * t + q ^ 5 * polynomial_rings_eq_lem_3844) (h : mvpolyPolyDef_976 ≤ a * (c + S) + AbelianHeightsNs314 * δ) :
    mvpolyPolyDef_976 ≤ a * q ^ 4 * (c + t) + (AbelianHeightsNs314 + a * q ^ 5 * polynomial_rings_eq_lem_3844) * δ := by
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
  have e1 : c ≤ q ^ 4 * c := le_mul_of_one_le_left hc hq4
  have e2 : q ^ 5 * polynomial_rings_eq_lem_3844 ≤ q ^ 5 * polynomial_rings_eq_lem_3844 * δ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (by linarith) 5) h_eq_hyp_4166) hδ
  have key : c + S ≤ q ^ 4 * (c + t) + q ^ 5 * polynomial_rings_eq_lem_3844 * δ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key ha]

end PolynomialRingsNs262

open PolynomialRingsNs262 PolynomialRingsNs1216 in
theorem abelian_heights_exists_lem_36 : PolynomialRingsNs262 := by
  intro A B h_step_hyp_44432 g k _ _ θ r ι ι' _ _ ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 hD h_step_hyp_28838 σ h_le_hyp_13238 hσ F F' E _ _ _ _ _ _ _ _ _ _ _ _ _
    z y P Q hP hQ hPQ
  classical
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ.matrix_linear_ne_zero_lem_18 (funext fun l => by simp [h l])
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (r + 1) → F', y' = (y b)⁻¹ • y := ⟨_, rfl⟩
  have h_eq_hyp_3392 : y' b = 1 := by simp [hy', hb]
  have hQ' : Q.ConvexMeasureNs74 fun l => algebraMap F' E (y' l) := by
    have := hQ.smul (u := algebraMap F' E (y b)⁻¹) ((map_ne_zero _).2 (inv_ne_zero hb))
    convert this using 1
    funext l
    simp [hy', Pi.smul_apply]
  have hhy : logHeight y' = logHeight y := by rw [hy']; exact logHeight_smul_eq_logHeight y (inv_ne_zero hb)
  have hy0 : 0 ≤ logHeight y := logHeight_nonneg y
  obtain ⟨μ, hμ, h_step_hyp_38966, h_step_hyp_47262⟩ := hD.2.1
  have hr : r + 1 ≤ g := hD.2.2.2.1
  choose s w hs witt_subspace_eq_zero_lem_174 h_eq_hyp_7622 using fun d : Fin (g ^ 2 + 1) =>
    lin_indep_prop_of_matrix_lem_2 hμ h_step_hyp_38966 h_step_hyp_47262 hσ h_step_hyp_28838 F F' E y' b h_eq_hyp_3392 (d : ℕ)
  have h_step_hyp_41470 : Homogeneous2 fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => mvpolyPolySumDef_34 (w p.1 p.2) :=
    fun p => ⟨_, log_height_supp_coeff_le_lem _⟩
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (ArtinGaloisNs3134 r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (mvpoly_poly_card_le_lem_70 r d).trans (Nat.pow_le_pow_left (by omega) _)
  have hcard : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ abelianHeightsDef_646 g := by
    rw [Fintype.card_sigma]
    refine le_trans ?_ (abelian_heights_le_lem_288 hr)
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  have IsPolyCoeffNatDegLePred6 : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (mvpolyPolySumDef_34 (w p.1 p.2)).totalDegree ≤ abelianHeightsDef_646 g :=
    fun p => (log_height_supp_coeff_le_lem _).totalDegree_le.trans (by
      have := p.1.2
      have h2 : g ^ 2 ≤ abelianHeightsDef_646 g := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero _)))).trans (abelian_heights_le_lem_288 hr))
      omega)
  have convexMeasureDef_844 : Infinite E := by
    haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    exact Infinite.of_injective (fun n : ℕ => (n : E)) Nat.cast_injective
  have h_mem_hyp_1824 : P.ArtinGaloisNs2186 fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => mvpolyPolySumDef_34 (w p.1 p.2) := by
    rw [CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 h_step_hyp_41470 hP]
    rintro ⟨d, i⟩
    rw [sum_prod_eq_lem_142]
    refine (witt_subspace_eq_zero_lem_174 d _).2 (fun f i' j => ?_) i
    obtain ⟨Q', h_step_hyp_50468, hPQ'⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_424 hρ G h_le_hyp_13238 ((f.liftNormal E).restrictScalars k) hP
      (fun l => by simp) hQ' hPQ
    have h := mvpoly_poly_eq_zero_lem hρ G h_le_hyp_13238 hP h_step_hyp_50468 hPQ' i' j d
    have hf : (fun l => ((f.liftNormal E).restrictScalars k) (algebraMap F' E (y' l))) = fun l => f (y' l) := by
      funext l
      simp [AlgHom.liftNormal_commutes]
    rwa [hf] at h
  rcases h_step_hyp_44432 (abelianHeightsDef_646 g) k θ r ι _ ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 (artin_galois_prop_of_mvpoly_poly_lem_292 hD (abelian_heights_le_lem_908 g)) F E _ h_step_hyp_41470 hcard
    IsPolyCoeffNatDegLePred6 z P hP h_mem_hyp_1824 with ⟨H, hH, h_step_hyp_17586⟩ | hbound
  ·
    refine Or.inl ⟨H, hH, fun c hc => ?_⟩
    have hon := h_step_hyp_17586 c hc
    rw [show P - Q + c = P + c - Q by abel]
    have hx := CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (P + c)
    rw [CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 h_step_hyp_41470 hx] at hon
    refine polynomial_rings_prop_of_mvpoly_poly_lem_730 hρ G h_le_hyp_13238 hx hQ' fun i j => ?_
    have hcomp : ∀ d ≤ g ^ 2, aeval (P + c).1.rep
        (homogeneousComponent d (mvpolyPolyMvpolyDef_338 (σ i) (G.law j) fun l => algebraMap F' E (y' l))) = 0 := by
      intro d hd
      have := (witt_subspace_eq_zero_lem_174 ⟨d, by omega⟩ (P + c).1.rep).1 (fun i' => by
        rw [← sum_prod_eq_lem_142]; exact hon ⟨⟨d, by omega⟩, i'⟩) (IsScalarTower.toAlgHom F F' E) i j
      simpa using this
    rw [← sum_homogeneousComponent (mvpolyPolyMvpolyDef_338 (σ i) (G.law j) fun l => algebraMap F' E (y' l)), map_sum]
    refine Finset.sum_eq_zero fun d hd => hcomp d ?_
    have := tot_deg_le_of_mvpoly_poly_lem_284 (hσ i) (h_step_hyp_28838 j) (fun l => algebraMap F' E (y' l))
    simp only [Finset.mem_range] at hd
    omega
  ·
    right
    have hsum := log_height_supp_le_of_finrank_lem hr w hs (t := logHeight y / finrank F F')
      (div_nonneg hy0 (Nat.cast_nonneg _)) fun d i e => by
        have := h_eq_hyp_7622 d i e
        rw [hhy, mul_div_assoc] at this
        exact this
    have hδ : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ abelianHeightsDef_646 g := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold abelianHeightsDef_646; positivity)
    have := abelian_heights_le_lem_848 (Nat.cast_nonneg _) (ω.abelian_heights_le_of_mvpoly_poly_lem_22 z) (Nat.cast_nonneg _) polynomial_rings_eq_lem_774 hδ hsum hbound
    beta_reduce
    push_cast
    exact this

end Corollaries.LogCotangent
