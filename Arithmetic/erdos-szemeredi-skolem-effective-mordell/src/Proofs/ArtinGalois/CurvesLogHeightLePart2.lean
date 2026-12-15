module
public import Proofs.WittSubspace.CurvesDefsBase

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField AbcStatement

namespace ArtinGaloisNs2654

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

theorem sum_le_lem_770 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ height_2 G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _

theorem log_coeff_le_of_mvpoly_poly_lem {F : Type} [Field F] [NumberField F] (G : F[X][X]) {i j : ℕ}
    (hx : (G.coeff i).coeff j ≠ 0) : ht ((G.coeff i).coeff j) ≤ height_2 G := by
  have hi : i ∈ G.support := mem_support_iff.2 fun h => hx (by rw [h, coeff_zero])
  have hj : j ∈ (G.coeff i).support := mem_support_iff.2 hx
  calc ht ((G.coeff i).coeff j) ≤ ∑ j ∈ (G.coeff i).support, ht ((G.coeff i).coeff j) :=
        Finset.single_le_sum (f := fun j => ht ((G.coeff i).coeff j)) (fun _ _ => log_height_le_lem_88 _) hj
    _ ≤ height_2 G := Finset.single_le_sum (f := fun i => ∑ j ∈ (G.coeff i).support, ht ((G.coeff i).coeff j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _) hi

theorem artin_galois_eq_lem_114 {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F)
    (hf : ∀ x, ht (f x) = ht x) (G : F₀[X][X]) : height_2 (G.map (mapRingHom f)) = height_2 G := by
  have hinj : Function.Injective (mapRingHom f) := Polynomial.map_injective f f.injective
  unfold height_2
  rw [support_map_of_injective G hinj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_map, coe_mapRingHom, support_map_of_injective _ f.injective]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_map, hf]

theorem artin_galois_iff_lem_120 {A B : Type} [Field A] [Field B] (f : A →+* B) (G : A[X][X]) (m : ℕ) :
    DegreeLe (G.map (mapRingHom f)) m ↔ DegreeLe G m := by
  have hinj : Function.Injective (mapRingHom f) := Polynomial.map_injective f f.injective
  unfold DegreeLe
  rw [natDegree_map_eq_of_injective hinj]
  simp only [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective f.injective]

theorem poly_eq_lem_362 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : A[X][X]) (a b : A) :
    (G.map (mapRingHom f)).evalEval (f a) (f b) = f (G.evalEval a b) := by
  have h2 : (G.map (mapRingHom f)).eval (C (f b)) = mapRingHom f (G.eval (C b)) := by
    rw [eval_map, eval, hom_eval₂]
    simp
  rw [evalEval, h2, coe_mapRingHom, eval_map, eval₂_at_apply]

theorem witt_subspace_exists_of_supp_lem {F : Type} [Field F] [NumberField F] (E : IntermediateField ℚ F) (G : F[X][X])
    (hG : ∀ i j, (G.coeff i).coeff j ∈ E) : ∃ G₁ : E[X][X], G₁.map (mapRingHom (algebraMap E F)) = G := by
  have hG' : G ∈ lifts (mapRingHom (algebraMap E F)) := by
    refine (lifts_iff_coeff_lifts G).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (f := algebraMap E F) _).1
      ((lifts_iff_coeff_lifts (G.coeff i)).2 fun j => ⟨⟨_, hG i j⟩, rfl⟩)
    exact ⟨q, hq⟩
  exact (mem_lifts G).1 hG'

theorem artin_galois_eq_lem_1584 {F : Type} [Field F] [NumberField F] (S : Set F) :
    adjoin ℚ (((↑) : adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  rw [← lift_inj, lift_adjoin, lift_top, Set.image_preimage_eq_of_subset]
  intro x hx
  exact ⟨⟨x, subset_adjoin ℚ S hx⟩, rfl⟩

theorem artin_galois_exists_lem_408 {n : ℕ → ℕ} (hM : IsConvexMeasureExistsPred10 n) {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {g : ℕ} (hK : MatrixLinearNs232 F K) (hg : genus F K = g) (h2 : 2 ≤ g) :
    ∃ (G₀ : F[X][X]) (t y : K), IsModel G₀ t y ∧ DegreeLe G₀ (n g) ∧
      ∀ (G : F[X][X]) (t' y' : K), IsModel G t' y' → DegreeLe G (n g) → height_2 G₀ ≤ height_2 G + 1 := by
  set S : Set ℝ := {r | ∃ (G : F[X][X]) (t y : K), IsModel G t y ∧ DegreeLe G (n g) ∧ height_2 G = r}
  obtain ⟨G, t, y, h_measurable_hyp_90, h_eq_hyp_7670⟩ := hM F K hK (by rw [hg]; exact h2)
  rw [hg] at h_eq_hyp_7670
  have coeff_ne_zero_of_val_lem : S.Nonempty := ⟨_, G, t, y, h_measurable_hyp_90, h_eq_hyp_7670, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨G, t, y, -, -, rfl⟩; exact sum_le_lem_770 G⟩
  obtain ⟨_, ⟨G₀, t₀, y₀, hm, hd, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt coeff_ne_zero_of_val_lem (lt_add_one (sInf S))
  refine ⟨G₀, t₀, y₀, hm, hd, fun G t' y' hG h_not_hyp_190 => ?_⟩
  have := csInf_le hbdd ⟨G, t', y', hG, h_not_hyp_190, rfl⟩
  linarith

theorem artin_galois_le_lem_2652 {a η₁ η₂ α β₁ β₂ K₁ K₂ h σ X₁ X₂ : ℝ} (ha : 0 ≤ a) (hη₁ : 4 * η₁ * α = 1) (h_le_hyp_10218 : 0 ≤ η₁)
    (hη₂ : (1 + a) * η₂ = η₁) (hX₁ : X₁ ≤ α * (1 + (h + σ)) + β₁) (hX₂ : X₂ ≤ α * (1 + (h + σ)) + β₂)
    (hh : h ≤ η₂ * X₂ + K₂) (hσ : σ ≤ a * h + η₁ * X₁ + K₁) :
    h + σ ≤ 1 + 2 * (η₁ * (β₁ + β₂) + (1 + a) * K₂ + K₁) := by
  have e1 : (1 + a) * h ≤ (1 + a) * (η₂ * X₂ + K₂) := mul_le_mul_of_nonneg_left hh (by linarith)
  have e2 : η₁ * X₁ ≤ η₁ * (α * (1 + (h + σ)) + β₁) := mul_le_mul_of_nonneg_left hX₁ h_le_hyp_10218
  have matrix_linear_eq_lem_9940 : η₁ * X₂ ≤ η₁ * (α * (1 + (h + σ)) + β₂) := mul_le_mul_of_nonneg_left hX₂ h_le_hyp_10218
  have matrix_linear_eq_lem_662 : (1 + a) * (η₂ * X₂ + K₂) = η₁ * X₂ + (1 + a) * K₂ := by
    rw [mul_add, ← mul_assoc, hη₂]
  have matrix_linear_eq_lem_8308 : η₁ * (α * (1 + (h + σ)) + β₁) + η₁ * (α * (1 + (h + σ)) + β₂) =
      (1 + (h + σ)) / 2 + η₁ * (β₁ + β₂) := by
    linear_combination ((1 + (h + σ)) / 2) * hη₁
  linarith

theorem ncard_le_of_card_lem {ι α : Type} (s : Finset ι) (A : ι → Set α) :
    (⋃ i ∈ s, A i).encard ≤ ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

theorem ncard_le_lem_90 {F : Type} {CoreArithmeticOneNs : Set (F × F)} {B : ℕ}
    (h : ∀ P ⊆ CoreArithmeticOneNs, P.Finite → (Prod.fst '' P).encard ≤ B) : (Prod.fst '' CoreArithmeticOneNs).encard ≤ B := by
  by_contra hlt
  have hk : ((B + 1 : ℕ) : ℕ∞) ≤ (Prod.fst '' CoreArithmeticOneNs).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨X, hX, h_card_eq_hyp_30⟩ := Set.exists_subset_encard_eq hk
  have h_fin_place_prod_eq_hyp_2 : X.Finite := Set.finite_of_encard_eq_coe h_card_eq_hyp_30
  obtain ⟨P, h_step_hyp_36616, hPf, h_eq_hyp_7576⟩ := Set.exists_subset_image_finite_and.1 ⟨X, hX, h_fin_place_prod_eq_hyp_2, rfl⟩
  have := h P h_step_hyp_36616 hPf
  rw [← h_eq_hyp_7576, h_card_eq_hyp_30] at this
  norm_cast at this
  omega

variable {n : ℕ → ℕ}

theorem FinrankStruct16 (hF : ArtinGaloisNs2138) (hL : ∀ d, ConvexMeasureConeNs24 {d} fun C L => L + C)
    (hK : ∀ d, SchemesCurvesNs38 n {d} fun C L => L + C) {g : ℕ} (hg : 2 ≤ g) (k : ℕ) :
    ∃ B : ℕ, ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
      (S : Set F) (σ : ℝ) (Q : Set (F × F)), MatrixLinearNs232 F K → genus F K = g → IsModel G₀ t y →
      DegreeLe G₀ (n g) →
      (∀ (G : F[X][X]) (t' y' : K), IsModel G t' y' → DegreeLe G (n g) → height_2 G₀ ≤ height_2 G + 1) →
      finrank ℚ (adjoin ℚ S) = k → 0 ≤ σ → (∀ x ∈ S, ht x ≤ height_2 G₀ + σ) →
      (∀ i j, (G₀.coeff i).coeff j ∈ adjoin ℚ S) →
      (∀ p ∈ Q, p.1 ∈ adjoin ℚ S ∧ p.2 ∈ adjoin ℚ S ∧ G₀.evalEval p.1 p.2 = 0 ∧ σ ≤ ht p.1 + ht p.2) →
      (Prod.fst '' Q).encard ≤ B := by
  obtain ⟨c, hc⟩ := hF.1 k
  obtain ⟨val_fld_682, C₁, hL'⟩ := hL k (n g)
  obtain ⟨C, hC⟩ := hL' k (Set.mem_singleton k)
  set a := |C₁|
  set c' := |c|
  set α := (a + 1) * (c' + 1)
  have ha : 0 ≤ a := abs_nonneg _
  have hc' : 0 ≤ c' := abs_nonneg _
  have hα : 0 < α := by positivity
  set η₁ : ℝ := 1 / (4 * α) with h_step_hyp_60514
  have h_lt_hyp_1060 : 0 < η₁ := by positivity
  have hη₁ : 4 * η₁ * α = 1 := by
    rw [h_step_hyp_60514]
    field_simp
  obtain ⟨mvpolyPolyDef_1138, N₁, hK₁⟩ := hK k g hg η₁ h_lt_hyp_1060
  obtain ⟨h_step_hyp_35292, hC₁⟩ := hK₁ k (Set.mem_singleton k)
  set a' := |mvpolyPolyDef_1138|
  have ha' : 0 ≤ a' := abs_nonneg _
  set η₂ : ℝ := η₁ / (1 + a') with h_step_hyp_41556
  have h_lt_hyp_2022 : 0 < η₂ := by positivity
  have hη₂ : (1 + a') * η₂ = η₁ := by
    rw [h_step_hyp_41556]
    field_simp
  obtain ⟨_, N₂, hK₂⟩ := hK k g hg η₂ h_lt_hyp_2022
  obtain ⟨h_step_hyp_18066, hC₂⟩ := hK₂ k (Set.mem_singleton k)
  set DerivStruct22 := max N₁ N₂
  set M := 1 + 2 * (η₁ * ((a * |C| + |h_step_hyp_35292|) + (a * |C| + |h_step_hyp_18066|)) + (1 + a') * (|h_step_hyp_18066| + 1) + |h_step_hyp_35292|)
  set Λ := a * (1 + M + (c' * (1 + M) + |C|))
  obtain ⟨B, hB⟩ := hF.2.1 k Λ
  refine ⟨val_fld_682 + (DerivStruct22 + B), fun F K _ _ _ _ G₀ t y S σ Q hKc h_le_hyp_4416 hm hd artin_galois_exists_of_submodule_matrix_lem hS hσ h_step_hyp_39428 h_step_hyp_40776 hQ => ?_⟩
  set E := adjoin ℚ S
  set f : E →+* F := algebraMap E F
  have h3 : ∀ x : E, ht (f x) = ht x := hF.2.2 E F f
  obtain ⟨G₁, hG₁⟩ := witt_subspace_exists_of_supp_lem E G₀ h_step_hyp_40776
  have absDef_164 : IsModel (G₁.map (mapRingHom f)) t y := by rw [hG₁]; exact hm
  have IsPolyCoeffNatDegLePred6 : DegreeLe G₁ (n g) := (artin_galois_iff_lem_120 f G₁ _).1 (by rw [hG₁]; exact hd)
  have hh₁ : height_2 G₁ = height_2 G₀ := by rw [← hG₁, artin_galois_eq_lem_114 f h3]
  set h := height_2 G₀
  have h0 : 0 ≤ h := sum_le_lem_770 G₀
  set L := Real.log |(discr E : ℝ)|
  have h_le_hyp_10150 : L ≤ c * (1 + (h + σ)) :=
    hc E (((↑) : E → F) ⁻¹' S) (h + σ) hS.le (artin_galois_eq_lem_1584 S) (by linarith)
      fun x hx => by rw [← h3 x]; exact h_step_hyp_39428 _ hx
  set Q₀ : Set (E × E) := {p | ((p.1 : F), (p.2 : F)) ∈ Q}
  have heval : ∀ p ∈ Q₀, G₁.evalEval p.1 p.2 = 0 := fun p hp =>
    (map_eq_zero_iff f f.injective).1 (by rw [← poly_eq_lem_362, hG₁]; exact (hQ _ hp).2.2.1)
  have h_step_hyp_57380 : ∀ p ∈ Q₀, σ ≤ ht p.1 + ht p.2 := fun p hp => by
    rw [← h3, ← h3]; exact (hQ _ hp).2.2.2
  have h_step_hyp_2524 : Prod.fst '' Q ⊆ f '' (Prod.fst '' Q₀) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p.1, (hQ p hp).1⟩, ⟨(⟨p.1, (hQ p hp).1⟩, ⟨p.2, (hQ p hp).2.1⟩), hp, rfl⟩, rfl⟩
  have h_eq_hyp_6426 := hC E F K G₁ t y hS hKc (by rw [h_le_hyp_4416]; exact hg) absDef_164 IsPolyCoeffNatDegLePred6
  set Λ₀ := a * (1 + h + (c' * (1 + (h + σ)) + |C|))
  have hmax : ∀ C₀ : ℝ, max 0 (L + C₀) ≤ c' * (1 + (h + σ)) + |C₀| := fun C₀ => by
    have e1 : c * (1 + (h + σ)) ≤ c' * (1 + (h + σ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
    have e2 : 0 ≤ c' * (1 + (h + σ)) := mul_nonneg hc' (by linarith)
    exact max_le (by linarith [abs_nonneg C₀]) (by linarith [le_abs_self C₀])
  have h_eq_hyp_6070 : C₁ * (1 + height_2 G₁ + max 0 (L + C)) ≤ Λ₀ := by
    rw [hh₁]
    have h_step_hyp_61424 : 0 ≤ 1 + h + max 0 (L + C) := by linarith [le_max_left 0 (L + C)]
    exact mul_le_mul (le_abs_self C₁) (by linarith [hmax C]) h_step_hyp_61424 ha
  set Small := {p ∈ Q₀ | ht p.1 + ht p.2 ≤ Λ₀}
  have hsplit : Prod.fst '' Q₀ ⊆ Prod.fst '' {p : E × E | G₁.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + height_2 G₁ + max 0 (L + C)) < ht p.1 + ht p.2} ∪ Prod.fst '' Small := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hs : ht p.1 + ht p.2 ≤ Λ₀
    · exact Or.inr ⟨p, ⟨hp, hs⟩, rfl⟩
    · exact Or.inl ⟨p, ⟨heval p hp, lt_of_le_of_lt h_eq_hyp_6070 (not_le.mp hs)⟩, rfl⟩
  have h_step_hyp_47216 : (Prod.fst '' Small).encard ≤ ((DerivStruct22 + B : ℕ) : ℕ∞) := by
    by_cases hN : (DerivStruct22 : ℕ∞) < (Prod.fst '' Small).encard
    · have h_le_hyp_6862 : 0 ≤ Λ₀ := mul_nonneg ha (by
        have := mul_nonneg hc' (by linarith : (0 : ℝ) ≤ 1 + (h + σ))
        linarith [abs_nonneg C])
      have hN₁ : (N₁ : ℕ∞) < (Prod.fst '' Small).encard :=
        lt_of_le_of_lt (by exact_mod_cast le_max_left N₁ N₂) hN
      have hN₂ : (N₂ : ℕ∞) < (Prod.fst '' Small).encard :=
        lt_of_le_of_lt (by exact_mod_cast le_max_right N₁ N₂) hN
      have hT : ∀ p ∈ Small, G₁.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ Λ₀ + h :=
        fun p hp => ⟨heval p hp.1, by linarith [hp.2]⟩
      obtain ⟨-, p, hpT, hp⟩ := hC₁ E F K G₁ t y Small (Λ₀ + h) hS hKc h_le_hyp_4416 absDef_164 IsPolyCoeffNatDegLePred6 (by rw [hh₁]; linarith) hT hN₁
      obtain ⟨⟨G', t', y', hm', hd', hh'⟩, -⟩ := hC₂ E F K G₁ t y Small (Λ₀ + h) hS hKc h_le_hyp_4416 absDef_164 IsPolyCoeffNatDegLePred6
        (by rw [hh₁]; linarith) hT hN₂
      set X₁ := Λ₀ + h + max 0 (L + h_step_hyp_35292)
      set X₂ := Λ₀ + h + max 0 (L + h_step_hyp_18066)
      have h1 : h ≤ height_2 G' + 1 := by
        have := artin_galois_exists_of_submodule_matrix_lem (G'.map (mapRingHom f)) t' y' hm' ((artin_galois_iff_lem_120 f G' _).2 hd')
        rwa [artin_galois_eq_lem_114 f h3] at this
      have h_le_hyp_12442 : height_2 G' ≤ η₂ * X₂ + h_step_hyp_18066 := hh'
      have hp' : ht p.1 + ht p.2 ≤ mvpolyPolyDef_1138 * height_2 G₁ + η₁ * X₁ + h_step_hyp_35292 := hp
      have hX : ∀ C₀ : ℝ, Λ₀ + h + max 0 (L + C₀) ≤ α * (1 + (h + σ)) + (a * |C| + |C₀|) := fun C₀ => by
        have e1 : a * (1 + h) ≤ a * (1 + (h + σ)) := mul_le_mul_of_nonneg_left (by linarith) ha
        have e2 := hmax C₀
        simp only [Λ₀, α]
        nlinarith
      have h_step_hyp_53510 : mvpolyPolyDef_1138 * h ≤ a' * h := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      have h_exp_hyp_84 : h + σ ≤ M := artin_galois_le_lem_2652 ha' hη₁ h_lt_hyp_1060.le hη₂ (hX h_step_hyp_35292) (hX h_step_hyp_18066)
        (by linarith [le_abs_self h_step_hyp_18066]) (by rw [hh₁] at hp'; linarith [h_step_hyp_57380 p hpT.1, le_abs_self h_step_hyp_35292])
      have hΛ : Λ₀ ≤ Λ := by
        have e1 : c' * (1 + (h + σ)) ≤ c' * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hc'
        exact mul_le_mul_of_nonneg_left (by linarith) ha
      have hsub : Prod.fst '' Small ⊆ {x : E | ht x ≤ Λ} := by
        rintro _ ⟨q, hq, rfl⟩
        show ht q.1 ≤ Λ
        linarith [hq.2, log_height_le_lem_88 q.2]
      refine (Set.encard_le_encard hsub).trans ((hB E hS.le).trans ?_)
      exact_mod_cast Nat.le_add_left B DerivStruct22
    · exact (not_lt.mp hN).trans (by exact_mod_cast Nat.le_add_right DerivStruct22 B)
  calc (Prod.fst '' Q).encard ≤ (f '' (Prod.fst '' Q₀)).encard := Set.encard_le_encard h_step_hyp_2524
    _ ≤ (Prod.fst '' Q₀).encard := Set.encard_image_le _ _
    _ ≤ _ := (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((val_fld_682 + (DerivStruct22 + B) : ℕ) : ℕ∞) := by
      push_cast
      exact add_le_add h_eq_hyp_6426 (by exact_mod_cast h_step_hyp_47216)

theorem FinrankStruct42 (hF : ArtinGaloisNs2138) (hL : ∀ d, ConvexMeasureConeNs24 {d} fun C L => L + C)
    (hK : ∀ d, SchemesCurvesNs38 n {d} fun C L => L + C) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    ∃ B : ℕ, ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
      (P : Set (F × F)), finrank ℚ F = d → MatrixLinearNs232 F K → genus F K = g → IsModel G₀ t y → DegreeLe G₀ (n g) →
      (∀ (G : F[X][X]) (t' y' : K), IsModel G t' y' → DegreeLe G (n g) → height_2 G₀ ≤ height_2 G + 1) →
      P.Finite → (∀ p ∈ P, G₀.evalEval p.1 p.2 = 0) → (Prod.fst '' P).encard ≤ B := by
  choose ArtinGaloisNs1484 hBf using FinrankStruct16 hF hL hK hg
  refine ⟨∑ k ∈ Finset.range (d + 1), ArtinGaloisNs1484 k,
    fun F K _ _ _ _ G₀ t y P h_diff_hyp_104 hKc h_le_hyp_4416 hm hd artin_galois_exists_of_submodule_matrix_lem hP h_exists_hyp_20 => ?_⟩
  set s : F × F → ℝ := fun p => ht p.1 + ht p.2
  have hs0 : ∀ p, 0 ≤ s p := fun p => add_nonneg (log_height_le_lem_88 _) (log_height_le_lem_88 _)
  set Z : Set F := {x | ∃ i j, (G₀.coeff i).coeff j = x ∧ x ≠ 0}
  set T : F × F → Set F := fun p => Z ∪ {x | ∃ q ∈ P, s q ≤ s p ∧ (x = q.1 ∨ x = q.2)}
  set Φ : F × F → IntermediateField ℚ F := fun p => adjoin ℚ (T p)
  have hmono : ∀ p q, s p ≤ s q → Φ p ≤ Φ q := fun p q hpq =>
    adjoin.mono _ _ _ (Set.union_subset_union_right _ fun _ ⟨r, hr, hrs, hx⟩ => ⟨r, hr, hrs.trans hpq, hx⟩)
  have hle : ∀ p, finrank ℚ (Φ p) ≤ d := fun p =>
    (finrank_le_of_le_right le_top).trans_eq (finrank_top'.trans h_diff_hyp_104)
  have hcov : Prod.fst '' P ⊆ ⋃ k ∈ Finset.range (d + 1), Prod.fst '' {p ∈ P | finrank ℚ (Φ p) = k} := by
    rintro _ ⟨p, hp, rfl⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle p))) ⟨p, ⟨hp, rfl⟩, rfl⟩
  refine (Set.encard_le_encard hcov).trans ((ncard_le_of_card_lem _ _).trans ?_)
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  set R := {p ∈ P | finrank ℚ (Φ p) = k}
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, Set.image_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨p₀, hp₀, h_step_hyp_4354⟩ := Set.exists_min_image R s (hP.subset (Set.sep_subset _ _)) hR
  have hΦ : ∀ q ∈ R, Φ q = Φ p₀ := fun q hq => by
    rcases le_total (s q) (s p₀) with h' | h'
    · exact IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hq.2.trans hp₀.2.symm)
    · exact (IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hp₀.2.trans hq.2.symm)).symm
  have hT : ∀ x ∈ T p₀, ht x ≤ height_2 G₀ + s p₀ := by
    rintro x (⟨i, j, rfl, hx⟩ | ⟨q, hq, hqs, rfl | rfl⟩)
    · linarith [log_coeff_le_of_mvpoly_poly_lem G₀ hx, hs0 p₀]
    · linarith [log_height_le_lem_88 q.2, sum_le_lem_770 G₀]
    · linarith [log_height_le_lem_88 q.1, sum_le_lem_770 G₀]
  have h_step_hyp_40776 : ∀ i j, (G₀.coeff i).coeff j ∈ Φ p₀ := fun i j => by
    by_cases hx : (G₀.coeff i).coeff j = 0
    · rw [hx]; exact zero_mem _
    · exact subset_adjoin ℚ _ (Or.inl ⟨i, j, rfl, hx⟩)
  have hmem : ∀ q ∈ R, q.1 ∈ Φ p₀ ∧ q.2 ∈ Φ p₀ := fun q hq => by
    rw [← hΦ q hq]
    exact ⟨subset_adjoin ℚ _ (Or.inr ⟨q, hq.1, le_rfl, Or.inl rfl⟩),
      subset_adjoin ℚ _ (Or.inr ⟨q, hq.1, le_rfl, Or.inr rfl⟩)⟩
  exact hBf k F K G₀ t y (T p₀) (s p₀) R hKc h_le_hyp_4416 hm hd artin_galois_exists_of_submodule_matrix_lem hp₀.2 (hs0 p₀) hT h_step_hyp_40776
    fun q hq => ⟨(hmem q hq).1, (hmem q hq).2, h_exists_hyp_20 q hq.1, h_step_hyp_4354 q hq⟩

end ArtinGaloisNs2654

open ArtinGaloisNs2654 in
theorem artin_galois_eq_lem_4812 : ArtinGaloisNs2654 := by
  intro hP hF n hM hL hK g hg d
  obtain ⟨B, hB⟩ := FinrankStruct42 hF hL hK hg d
  obtain ⟨c, hc⟩ := hP (n g)
  refine ⟨c * (B + 1), fun F _ _ h_diff_hyp_104 K _ _ hKc h_le_hyp_4416 => ?_⟩
  obtain ⟨G₀, t, y, hm, hd, artin_galois_exists_of_submodule_matrix_lem⟩ := artin_galois_exists_lem_408 hM hKc h_le_hyp_4416 hg
  have h_exists_hyp_20 : (Prod.fst '' {p : F × F | G₀.evalEval p.1 p.2 = 0}).encard ≤ B :=
    ncard_le_lem_90 fun P h_step_hyp_36616 hPf => hB F K G₀ t y P h_diff_hyp_104 hKc h_le_hyp_4416 hm hd artin_galois_exists_of_submodule_matrix_lem hPf fun p hp => h_step_hyp_36616 hp
  calc (points_2 F K).encard ≤ c * ((Prod.fst '' {p : F × F | G₀.evalEval p.1 p.2 = 0}).encard + 1) :=
        (hc F K G₀ t y hKc hm hd).1
    _ ≤ c * ((B : ℕ∞) + 1) := by gcongr
    _ = ((c * (B + 1) : ℕ) : ℕ∞) := by push_cast; rfl

end Corollaries.Curves
