module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
import Proofs.WittSubspace.CurvesRepArtinGaloisLe
import Proofs.MatrixLinear.CoreArithmeticNs3454ReducedMatrixLinearReduced

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128
open WittSubspaceRepNs

theorem combinatorics_graph_eq_lem_666 : WittSubspaceRepNs := by
  intro zmodDef_48 h_mem_hyp_2074 G G' hlift hrep h_step_hyp_17138 hcover h_step_hyp_9594 N Q err h_step_hyp_26934 F K _ _ _ _ P t₀ y₀ g g' hK hgen absDef_164 IsPolyCoeffNatDegLePred6
    hgg' hQ
  classical
  have hG := hlift.1
  set H := height_2 P with h_step_hyp_47006
  have h_ne_zero_hyp_280 : 0 ≤ H := artin_galois_le_lem_326 P
  set e := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with he
  have he0 : 0 ≤ e := le_max_left _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨𝓑, P₁, y₁, log_height_finrank_log_le_lem_8, h_step_hyp_8772, h_step_hyp_60796⟩ := h_step_hyp_17138 F K P t₀ y₀ g H hK absDef_164 IsPolyCoeffNatDegLePred6 le_rfl
  set g₁ := G g
  set H₁ : ℝ := G g * (1 + H)
  obtain ⟨Ξ, S, hcard, h_step_hyp_60028, hS, hloc⟩ := hcover F K 𝓑 P₁ y₁ g₁ H₁ log_height_finrank_log_le_lem_8
  set g₂ := G g₁
  set H₂ : ℝ := G g₁ * (1 + H₁)
  set g₃ := G g₂
  set H₃ : ℝ := G g₂ * (1 + H₂)
  set g₄ := G g₃
  set H₄ : ℝ := G g₃ * (1 + H₃)
  set matrix_linear_eq_of_cont_lem_18 := g₃ + 4 * g₂ + 1
  have hH₁ : 0 ≤ H₁ := by positivity
  have hH₂ : H₁ ≤ H₂ := witt_subspace_le_lem_422 hH₁ (witt_subspace_le_lem_726 hG g₁)
  have h_le_hyp_5880 : H₂ ≤ H₃ := witt_subspace_le_lem_422 (hH₁.trans hH₂) (witt_subspace_le_lem_726 hG g₂)
  have h_le_hyp_8272 : H₃ ≤ H₄ := witt_subspace_le_lem_422 ((hH₁.trans hH₂).trans h_le_hyp_5880) (witt_subspace_le_lem_726 hG g₃)
  have h_le_hyp_2706 : g₁ ≤ g₂ := abelian_heights_le_lem_8 hG g₁
  have h_le_hyp_5618 : g₂ ≤ g₃ := abelian_heights_le_lem_8 hG g₂
  have h_le_hyp_1276 : g₃ ≤ g₄ := abelian_heights_le_lem_8 hG g₃
  have h_step_hyp_12294 := log_height_finrank_log_le_lem_8.model
  have h_step_hyp_24056 : 𝓑.D 𝓑.t = 1 := 𝓑.prop_fld_716
  obtain ⟨-, h_step_hyp_49838⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₂ H₂ h_step_hyp_12294 h_step_hyp_24056 (artin_galois_prop_lem_2202 log_height_finrank_log_le_lem_8.degree h_le_hyp_2706)
    (log_height_finrank_log_le_lem_8.height_le.trans hH₂)
  obtain ⟨-, h_step_hyp_34726⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₃ H₃ h_step_hyp_12294 h_step_hyp_24056
    (artin_galois_prop_lem_2202 log_height_finrank_log_le_lem_8.degree (h_le_hyp_2706.trans h_le_hyp_5618)) ((log_height_finrank_log_le_lem_8.height_le.trans hH₂).trans h_le_hyp_5880)
  obtain ⟨h_step_hyp_37120, h_step_hyp_27004⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₄ H₄ h_step_hyp_12294 h_step_hyp_24056
    (artin_galois_prop_lem_2202 log_height_finrank_log_le_lem_8.degree ((h_le_hyp_2706.trans h_le_hyp_5618).trans h_le_hyp_1276)) (((log_height_finrank_log_le_lem_8.height_le.trans hH₂).trans h_le_hyp_5880).trans h_le_hyp_8272)
  obtain ⟨hli, -, h_step_hyp_3412, -, -⟩ := h_mem_hyp_2074 F K 𝓑
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by norm_num) (hgen.trans h_step_hyp_3412))
  set s₀ := 𝓑.s a₀
  set s₁ := 𝓑.s a₁
  set r := s₁ * s₀⁻¹ with hr
  have hs₀ : s₀ ≠ 0 := hli.ne_zero a₀
  have h_finrank_le_hyp_54 : 𝓑.D r ≠ 0 := witt_subspace_ne_zero_lem_138 hK 𝓑.D h_step_hyp_24056 (witt_subspace_prop_of_lin_indep_lem hK hli ha)
  have h_le_hyp_13854 : 2 * g₁ ≤ g₂ := (polynomial_rings_le_lem_358 hG g₁).trans' (Nat.le_succ _)
  have h_step_hyp_27422 : ∀ a, CoreArithmeticNs42 F 𝓑.t y₁ g₂ H₂ (𝓑.s a) := fun a => by
    have hd := log_height_finrank_log_le_lem_8.card_le_lem_162 a.1
    have := artin_galois_prop_lem_2042 (hH₁) (log_height_finrank_log_le_lem_8.basis a.1).2 (a.2 : ℕ)
    exact artin_galois_prop_lem_2054 this (by omega) hH₂
  have h_step_hyp_5086 : CoreArithmeticNs42 F 𝓑.t y₁ g₃ H₃ s₀⁻¹ :=
    (h_step_hyp_49838 s₀ s₀ (h_step_hyp_27422 a₀) (h_step_hyp_27422 a₀)).1 _ (Or.inr (Or.inr (Or.inl rfl)))
  have h_step_hyp_49614 : CoreArithmeticNs42 F 𝓑.t y₁ g₄ H₄ r :=
    (h_step_hyp_34726 s₁ s₀⁻¹ (artin_galois_prop_lem_2054 (h_step_hyp_27422 a₁) h_le_hyp_5618 h_le_hyp_5880) h_step_hyp_5086).1 _ (Or.inr (Or.inl rfl))
  have h_le_hyp_13142 : 1 ≤ g₄ := witt_subspace_le_lem_726 hG g₃
  have h_le_hyp_6982 : 0 ≤ H₄ := ((hH₁.trans hH₂).trans h_le_hyp_5880).trans h_le_hyp_8272
  have h_step_hyp_24042 : ∀ f, CoreArithmeticNs42 F 𝓑.t y₁ g₁ H₁ f → CoreArithmeticNs42 F 𝓑.t y₁ g₄ H₄ f := fun f hf =>
    artin_galois_prop_lem_2054 hf ((h_le_hyp_2706.trans h_le_hyp_5618).trans h_le_hyp_1276) ((hH₂.trans h_le_hyp_5880).trans h_le_hyp_8272)
  set CoreArithmeticNs3170 : Set (points_2 F K) := {O | (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
    (∀ l, value_2 O (𝓑.ω l) ≠ 0 ∧ value_2 O (𝓑.dual l) ≠ 0) ∧
    (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (value_2 O 𝓑.t) ≠ 0 ∧ value_2 O s₀ ≠ 0 ∧
    ht (value_2 O 𝓑.t) ≤ G g₄ * (1 + H₄ + ht (value_2 O r)) ∧
    ∀ b, b = y₁ ∨ b = t₀ ∨ b = y₀ → ht (value_2 O b) ≤ G g₄ * (1 + H₄ + ht (value_2 O 𝓑.t))} with h_step_hyp_55074
  set β : ℕ := G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 with hβ
  have h_step_hyp_23802 : CoreArithmeticNs3170ᶜ.encard ≤ β := by
    have norm_le_lem_26 : ∀ a, CoreArithmeticNs42 F 𝓑.t y₁ g₄ H₄ a → a ≠ 0 → {O : points_2 F K | value_2 O a = 0}.encard ≤ G g₄ :=
      fun a ha ha0 => (Set.encard_le_encard fun O hO => Or.inl hO).trans ((h_step_hyp_27004 a a ha ha).2.1 ha0)
    have hc3 : ∀ a b, CoreArithmeticNs42 F 𝓑.t y₁ g₄ H₄ a → CoreArithmeticNs42 F 𝓑.t y₁ g₄ H₄ b → 𝓑.D a ≠ 0 →
        {O : points_2 F K | (G g₄ : ℝ) * (1 + H₄ + ht (value_2 O a)) < ht (value_2 O b)}.encard ≤ G g₄ :=
      fun a b ha hb h_eq_hyp_8248 => (h_step_hyp_27004 a b ha hb).2.2 h_eq_hyp_8248
    have h_step_hyp_22596 : ∀ a, CoreArithmeticNs42 F 𝓑.t y₁ g₄ H₄ (𝓑.s a) := fun a =>
      artin_galois_prop_lem_2054 (h_step_hyp_27422 a) (h_le_hyp_5618.trans h_le_hyp_1276) (h_le_hyp_5880.trans h_le_hyp_8272)
    have log_height_finrank_eq_zero_of_mvpoly_poly_lem : CoreArithmeticNs42 F 𝓑.t y₁ g₄ H₄ 𝓑.t := coeff_eq_lem_526 h_le_hyp_13142 h_le_hyp_6982
    have h_step_hyp_59334 : CoreArithmeticNs42 F 𝓑.t y₁ g₄ H₄ y₁ := coeff_lt_lem_10 h_le_hyp_13142 h_le_hyp_6982
    have h_step_hyp_19442 : 𝓑.D 𝓑.t ≠ 0 := by rw [h_step_hyp_24056]; exact one_ne_zero
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Basis.finiteDimensional_of_finite 𝓑.ω
    have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    have hm : 𝓑.m + 1 ≤ g₁ := by
      rw [← hrank, ← h_step_hyp_12294.natDegree_eq]
      exact log_height_finrank_log_le_lem_8.degree.1
    set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hp
    have hp0 : p ≠ 0 := matrix_det_ne_zero_lem_78 𝓑
    have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₁) := by
      refine (Arithmetic2.CoreArithmeticNs3454.MatrixLinearReducedNs2.det_nat_deg_le_of_poly_matrix_lem_2 _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
      exact Arithmetic2.CoreArithmeticNs3454.MatrixLinearReducedNs2.nat_deg_le_lem_110 𝓑 log_height_finrank_log_le_lem_8.card_le_lem_162 l l' 0
    have hroots : {O : points_2 F K | p.eval (value_2 O 𝓑.t) = 0}.encard ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
      calc {O : points_2 F K | p.eval (value_2 O 𝓑.t) = 0}.encard
          ≤ (⋃ c ∈ p.roots.toFinset, {O : points_2 F K | value_2 O 𝓑.t = c}).encard := by
            refine Set.encard_le_encard fun O hO => ?_
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
            exact ⟨_, (mem_roots hp0).2 hO, rfl⟩
        _ ≤ ∑ c ∈ p.roots.toFinset, {O : points_2 F K | value_2 O 𝓑.t = c}.encard :=
            Finset.set_encard_biUnion_le _ _
        _ ≤ ∑ c ∈ p.roots.toFinset, ((2 * (𝓑.m + 1) : ℕ) : ℕ∞) := Finset.sum_le_sum fun c _ => by
            have := (zmodDef_48 F K).2 𝓑.t 𝓑.transcendental hfin c
            rwa [hrank] at this
        _ = (p.roots.toFinset.card * (2 * (𝓑.m + 1)) : ℕ) := by simp
        _ ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
            have := (Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hpdeg)
            exact_mod_cast Nat.mul_le_mul_right _ this
    have hbasis : ∀ l, CoreArithmeticNs42 F 𝓑.t y₁ g₄ H₄ (𝓑.ω l) ∧ CoreArithmeticNs42 F 𝓑.t y₁ g₄ H₄ (𝓑.dual l) := fun l =>
      ⟨h_step_hyp_24042 _ (log_height_finrank_log_le_lem_8.basis l).1, h_step_hyp_24042 _ (log_height_finrank_log_le_lem_8.basis l).2⟩
    have h_step_hyp_2520 : ∀ l, 𝓑.ω l ≠ 0 := fun l => 𝓑.ω.ne_zero l
    have h_ne_zero_hyp_990 : ∀ l, 𝓑.dual l ≠ 0 := fun l h => by
      have := 𝓑.artin_galois_eq_lem_924 l l
      simp [h] at this
    have val_fld_4958 : (⋃ l, {O : points_2 F K | value_2 O (𝓑.ω l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => norm_le_lem_26 _ (hbasis l).1 (h_step_hyp_2520 l)).trans ?_
      simp
    have polynomial_rings_le_lem_644 : (⋃ l, {O : points_2 F K | value_2 O (𝓑.dual l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => norm_le_lem_26 _ (hbasis l).2 (h_ne_zero_hyp_990 l)).trans ?_
      simp
    set WittSubspaceNs1172 := {O : points_2 F K | ¬ (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
    set CoreArithmeticNs626 := {O : points_2 F K | p.eval (value_2 O 𝓑.t) = 0}
    set ArtinGaloisNs1758 := {O : points_2 F K | value_2 O s₀ = 0}
    set MatrixLinearNs1630 := {O : points_2 F K | (G g₄ : ℝ) * (1 + H₄ + ht (value_2 O r)) < ht (value_2 O 𝓑.t)}
    set C : K → Set (points_2 F K) := fun b => {O | (G g₄ : ℝ) * (1 + H₄ + ht (value_2 O 𝓑.t)) < ht (value_2 O b)}
    have hsub : CoreArithmeticNs3170ᶜ ⊆ WittSubspaceNs1172 ∪ (⋃ l, {O : points_2 F K | value_2 O (𝓑.ω l) = 0}) ∪
        (⋃ l, {O : points_2 F K | value_2 O (𝓑.dual l) = 0}) ∪ CoreArithmeticNs626 ∪ ArtinGaloisNs1758 ∪ MatrixLinearNs1630 ∪ C y₁ ∪ C t₀ ∪ C y₀ := by
      intro O hO
      by_contra hn
      apply hO
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, core_arithmetic_eq_lem_23628⟩, h7⟩, h_dvd_hyp_98⟩, h_eq_hyp_32⟩ := hn
      refine ⟨not_not.1 h1, fun l => ⟨h2 l, h3 l⟩, h4, h5, not_lt.1 core_arithmetic_eq_lem_23628, fun b hb => ?_⟩
      rcases hb with rfl | rfl | rfl
      · exact not_lt.1 h7
      · exact not_lt.1 h_dvd_hyp_98
      · exact not_lt.1 h_eq_hyp_32
    have key : ∀ (s t : Set (points_2 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤ a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    have matrix_linear_eq_lem_662 := norm_le_lem_26 s₀ (h_step_hyp_22596 a₀) hs₀
    have matrix_linear_eq_lem_8308 := hc3 r 𝓑.t h_step_hyp_49614 log_height_finrank_eq_zero_of_mvpoly_poly_lem h_finrank_le_hyp_54
    have h_eq_hyp_5750 := hc3 𝓑.t y₁ log_height_finrank_eq_zero_of_mvpoly_poly_lem h_step_hyp_59334 h_step_hyp_19442
    have witt_subspace_eq_lem_2668 := hc3 𝓑.t t₀ log_height_finrank_eq_zero_of_mvpoly_poly_lem (h_step_hyp_24042 _ h_step_hyp_8772) h_step_hyp_19442
    have core_arithmetic_eq_lem_2660 := hc3 𝓑.t y₀ log_height_finrank_eq_zero_of_mvpoly_poly_lem (h_step_hyp_24042 _ h_step_hyp_60796) h_step_hyp_19442
    refine (Set.encard_le_encard hsub).trans ((key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _
      (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ h_step_hyp_37120 val_fld_4958) polynomial_rings_le_lem_644) hroots) matrix_linear_eq_lem_662) matrix_linear_eq_lem_8308) h_eq_hyp_5750) witt_subspace_eq_lem_2668) core_arithmetic_eq_lem_2660).trans ?_)
    have hA : (𝓑.m + 1) * G g₄ ≤ g₁ * G g₄ := Nat.mul_le_mul_right _ hm
    have hB : (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ 4 * g₁ ^ 3 := by
      calc (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ g₁ * (2 * g₁) * (2 * g₁) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ hm)
        _ = 4 * g₁ ^ 3 := by ring
    have h_step_hyp_13094 : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (g₁ * G g₄) := by ring
    have hβ' : G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) + G g₄ +
        G g₄ + G g₄ + G g₄ + G g₄ ≤ β := by
      rw [hβ, h_step_hyp_13094]
      omega
    exact_mod_cast hβ'
  set ConvexMeasureConeNs24 : Set (points_2 F K) := {O | G' g * (1 + H + e) < ht (value_2 O t₀) + ht (value_2 O y₀)} with h_step_hyp_1820
  by_contra h_eq_hyp_6070
  rw [not_le] at h_eq_hyp_6070
  set T := ConvexMeasureConeNs24 ∩ CoreArithmeticNs3170 with hT
  have h_card_hyp_132 : G (matrix_linear_eq_of_cont_lem_18 + N g') + β ≤ G' (g + N g') ∧ G matrix_linear_eq_of_cont_lem_18 ≤ g' ∧ 64 * (1 + G (g₄ + matrix_linear_eq_of_cont_lem_18)) ^ 8 ≤ G' g := by
    have hle := abelian_heights_le_lem_8 hG
    have h2 := polynomial_rings_le_lem_358 hG
    have hmono := hG.1
    have matrix_linear_eq_lem_662 : g₄ = G^[4] g := rfl
    have hgB : matrix_linear_eq_of_cont_lem_18 ≤ g₄ := by
      have h3 : (g₃ + 2) ^ 2 ≤ (g₃ + 2) ^ (g₃ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 := hG.2 g₃
      have h5 : g₂ ≤ g₃ := hle g₂
      have core_arithmetic_eq_lem_23628 : g₃ + 4 * g₂ + 1 ≤ (g₃ + 2) ^ 2 := by
        have h_eq_hyp_32 : (g₃ + 2) ^ 2 = g₃ * g₃ + 4 * g₃ + 4 := by ring
        have h_step_hyp_48100 := Nat.le_mul_self g₃
        rw [h_eq_hyp_32]
        linarith
      change g₃ + 4 * g₂ + 1 ≤ G g₃
      omega
    have h_eq_hyp_192 : G (g₄ + matrix_linear_eq_of_cont_lem_18) ≤ G^[6] g := by
      have : g₄ + matrix_linear_eq_of_cont_lem_18 ≤ G g₄ := by have := h2 g₄; omega
      change G (g₄ + matrix_linear_eq_of_cont_lem_18) ≤ G (G (G (G (G (G g)))))
      exact hmono this
    have h_exp_hyp_140 : 9 ≤ G (g₄ + matrix_linear_eq_of_cont_lem_18) := by
      have := witt_subspace_le_lem_744 hG (b := g₄ + matrix_linear_eq_of_cont_lem_18) (by omega)
      omega
    have h_step_hyp_53004 : ∀ b, G^[7] b ≤ G' b := fun b => (combinatorics_graph_le_lem_1586 hG b (by norm_num)).trans (hlift.2 b)
    refine ⟨?_, ?_, ?_⟩
    · set c := g + N g'
      have matrix_linear_mem_lem_2216 : g ≤ c := Nat.le_add_right _ _
      have val_fld_3474 : matrix_linear_eq_of_cont_lem_18 ≤ G^[4] c := hgB.trans ((hmono.iterate 4) matrix_linear_mem_lem_2216)
      have val_fld_5996 : N g' ≤ G^[4] c := (Nat.le_add_left _ _).trans (combinatorics_graph_le_lem_1586 hG c (Nat.zero_le 4))
      have hs : matrix_linear_eq_of_cont_lem_18 + N g' ≤ G^[5] c := by
        have := h2 (G^[4] c)
        rw [Function.iterate_succ_apply']
        omega
      have val_fld_5570 : G (matrix_linear_eq_of_cont_lem_18 + N g') ≤ G^[6] c := by
        rw [Function.iterate_succ_apply']
        exact hmono hs
      have hβ : β ≤ G^[6] c := by
        have artin_galois_eq_lem_1364 : 27 ≤ G g₄ := witt_subspace_le_lem_744 hG (by have := witt_subspace_le_lem_744 hG (b := g₃ + 1) (by omega); omega)
        have h_le_hyp_14130 : g₁ ≤ G g₄ := (hle _).trans ((hle _).trans ((hle _).trans (hle _)))
        have h_step_hyp_36490 := witt_subspace_le_lem_114 (G g₄) (by omega)
        have val_fld_3692 := hG.2 (G g₄)
        have hb : β ≤ 12 * (G g₄) ^ 3 := by
          change G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 ≤ 12 * (G g₄) ^ 3
          have h7 : g₁ ^ 3 ≤ (G g₄) ^ 3 := Nat.pow_le_pow_left h_le_hyp_14130 3
          have h_dvd_hyp_98 : G g₄ * g₁ ≤ G g₄ * G g₄ := Nat.mul_le_mul_left _ h_le_hyp_14130
          have h_eq_hyp_32 : G g₄ * G g₄ ≤ G g₄ ^ 3 := by
            calc G g₄ * G g₄ = G g₄ ^ 2 := (sq _).symm
              _ ≤ G g₄ ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have h_step_hyp_48100 : G g₄ ≤ G g₄ * G g₄ := Nat.le_mul_of_pos_right _ (by omega)
          have h_step_hyp_13094 : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (G g₄ * g₁) := by ring
          rw [h_step_hyp_13094]
          linarith
        have core_arithmetic_eq_lem_23628 : G (G g₄) ≤ G^[6] c := (hmono.iterate 6) matrix_linear_mem_lem_2216
        exact hb.trans (h_step_hyp_36490.trans (val_fld_3692.trans core_arithmetic_eq_lem_23628))
      have h7 := h2 (G^[6] c)
      have h_dvd_hyp_98 : G (G^[6] c) = G^[7] c := (Function.iterate_succ_apply' G 6 c).symm
      have := h_step_hyp_53004 c
      omega
    · have : G matrix_linear_eq_of_cont_lem_18 ≤ G^[5] g := hmono hgB
      have h5 : G^[5] g ≤ G^[7] g := combinatorics_graph_le_lem_1586 hG g (by norm_num)
      have := h_step_hyp_53004 g
      omega
    · have h1 := MatrixStruct106 _ h_exp_hyp_140
      have h3 := hG.2 (G (g₄ + matrix_linear_eq_of_cont_lem_18))
      have h4 : G (G (g₄ + matrix_linear_eq_of_cont_lem_18)) ≤ G^[7] g := by
        rw [Function.iterate_succ_apply']
        exact hmono h_eq_hyp_192
      have := h_step_hyp_53004 g
      omega
  have hTcard : (G (matrix_linear_eq_of_cont_lem_18 + N g') : ℕ∞) < T.encard := by
    have h1 : ConvexMeasureConeNs24.encard ≤ T.encard + CoreArithmeticNs3170ᶜ.encard := by
      refine (Set.encard_le_encard ?_).trans (Set.encard_union_le _ _)
      intro O hO
      by_cases h : O ∈ CoreArithmeticNs3170
      · exact Or.inl ⟨hO, h⟩
      · exact Or.inr h
    by_contra hle
    rw [not_lt] at hle
    have h2 : ((G (matrix_linear_eq_of_cont_lem_18 + N g') : ℕ) : ℕ∞) + (β : ℕ∞) ≤ (G' (g + N g') : ℕ∞) := by exact_mod_cast h_card_hyp_132.1
    exact absurd ((h_eq_hyp_6070.trans_le h1).trans_le ((add_le_add hle h_step_hyp_23802).trans h2)) (lt_irrefl _)
  set 𝒰 : Finset K := Ξ ∪ Ξ.image 𝓑.D with h_step_hyp_10620
  have h𝒰 : ∀ u ∈ 𝒰, u ≠ 0 ∧ CoreArithmeticNs42 F 𝓑.t y₁ matrix_linear_eq_of_cont_lem_18 H₃ u := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · refine ⟨fun h0 => (h_step_hyp_60028 u hu).1 (by rw [h0, map_zero]), artin_galois_prop_lem_2054 (h_step_hyp_60028 u hu).2 (by omega) h_le_hyp_5880⟩
    · obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨(h_step_hyp_60028 v core_arithmetic_eq_lem_15176).1, artin_galois_prop_lem_2054 ((h_step_hyp_49838 v v (h_step_hyp_60028 v core_arithmetic_eq_lem_15176).2 (h_step_hyp_60028 v core_arithmetic_eq_lem_15176).2).1 _ (Or.inr (Or.inr (Or.inr rfl))))
        (by omega) le_rfl⟩
  have h_card_le_hyp_340 : 𝒰.card ≤ 2 * Ξ.card := (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := Ξ) (f := 𝓑.D)
    omega)
  have h_step_hyp_24332 : Fintype.card Unit + Fintype.card 𝒰 + 𝒰.card + S.card ≤ matrix_linear_eq_of_cont_lem_18 := by
    have h1 : Fintype.card 𝒰 = 𝒰.card := by simp
    have h2 := hcard
    rw [Fintype.card_unit, h1]
    omega
  obtain ⟨x, z, hx, matrix_linear_eq_of_mvpoly_poly_lem_12, hz, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := h_step_hyp_9594 N Q err h_step_hyp_26934 F K P₁ 𝓑.t y₁ 𝓑.D matrix_linear_eq_of_cont_lem_18 g' H₃ Empty Unit 𝒰
    (prodDef_26 𝓑.D) Empty.elim Subtype.val 𝒰 S T h_step_hyp_12294 h_step_hyp_24056 (artin_galois_prop_lem_2202 log_height_finrank_log_le_lem_8.degree (by omega))
    ((log_height_finrank_log_le_lem_8.height_le.trans hH₂).trans h_le_hyp_5880) (fun j => j.elim) h_step_hyp_24332
    (fun f => (h𝒰 f.1 f.2).2) (fun u hu => ⟨(h𝒰 u hu).1, witt_subspace_prop_lem_110 (i := ((), ⟨u, hu⟩)) (by omega) rfl⟩)
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2.trans h_le_hyp_5880⟩) h_card_hyp_132.2.1 hQ hTcard
  obtain ⟨⟨h_step_hyp_48764, h_step_hyp_21776⟩, hΦ, -⟩ := hx ()
  set O := x () with h_step_hyp_53412
  obtain ⟨⟨h_mem_hyp_2992, h_mem_hyp_2612, h_step_hyp_11110⟩, h_mem_hyp_572, h_det_mem_hyp_4, h_step_hyp_3358, hτ, hb⟩ := h_step_hyp_21776
  obtain ⟨h_step_hyp_36700, h_mem_hyp_3136, h_step_hyp_42148, h_step_hyp_35052⟩ := (zmodDef_48 F K).1 O
  have h_mem_hyp_3120 : ∀ u ∈ 𝒰, u ∈ O.1 := fun u hu => hΦ ⟨u, hu⟩
  have h_ideal_hyp_2 : ∀ f ∈ O.1, z.val f = value_2 O f := fun f hf => (matrix_linear_eq_of_mvpoly_poly_lem_12.mem (Sum.inr ()) f hf).2
  have h_ne_zero_hyp_624 : ∀ u ∈ Ξ, value_2 O u ≠ 0 ∧ value_2 O (𝓑.D u) ≠ 0 := fun u hu =>
    ⟨h_ideal_hyp_2 u (h_mem_hyp_3120 u (Finset.mem_union_left _ hu)) ▸ hz u (Finset.mem_union_left _ hu),
      h_ideal_hyp_2 _ (h_mem_hyp_3120 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) ▸
        hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))⟩
  have h_mem_hyp_3264 : ∀ l, 𝓑.ω l ∈ O.1 ∧ 𝓑.dual l ∈ O.1 := fun l =>
    ⟨witt_subspace_mem_lem_248 (h_mem_hyp_572 l).1, witt_subspace_mem_lem_248 (h_mem_hyp_572 l).2⟩
  have h_mem_hyp_3066 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem h_mem_hyp_2992 _) (h_mem_hyp_3264 a.1).2
  have h_eq_hyp_8324 := h_mem_hyp_3066 a₀
  have h_mem_hyp_2260 : s₀⁻¹ ∈ O.1 := h_step_hyp_35052 s₀ h_step_hyp_3358
  have h_step_hyp_51020 : value_2 O r = value_2 O s₁ / value_2 O s₀ := by
    rw [hr, witt_subspace_eq_lem_1742 h_mem_hyp_3136 (h_mem_hyp_3066 a₁) h_mem_hyp_2260, witt_subspace_eq_lem_964 h_mem_hyp_3136 h_eq_hyp_8324 h_mem_hyp_2260 hs₀, div_eq_mul_inv]
  have h_step_hyp_59736 : ∀ u ∈ Ξ, 𝓑.D u / u ∈ O.1 ∧ value_2 O (𝓑.D u / u) = value_2 O (𝓑.D u) / value_2 O u := by
    intro u hu
    have h_mem_hyp_922 := h_mem_hyp_3120 u (Finset.mem_union_left _ hu)
    have h_mem_hyp_642 := h_mem_hyp_3120 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
    have h_step_hyp_29152 := h_step_hyp_35052 u (h_ne_zero_hyp_624 u hu).1
    have hu0 : u ≠ 0 := fun h0 => (h_step_hyp_60028 u hu).1 (by rw [h0, map_zero])
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem h_mem_hyp_642 h_step_hyp_29152, ?_⟩
    rw [div_eq_mul_inv, witt_subspace_eq_lem_1742 h_mem_hyp_3136 h_mem_hyp_642 h_step_hyp_29152, witt_subspace_eq_lem_964 h_mem_hyp_3136 h_mem_hyp_922 h_step_hyp_29152 hu0, div_eq_mul_inv]
  set H' := ht (value_2 O 𝓑.t) + ht (value_2 O y₁) + ∑ l, (ht (value_2 O (𝓑.ω l)) + ht (value_2 O (𝓑.dual l)))
  have h_step_hyp_19724 : ∀ l, ht (value_2 O (𝓑.ω l)) + ht (value_2 O (𝓑.dual l)) ≤
      ∑ l, (ht (value_2 O (𝓑.ω l)) + ht (value_2 O (𝓑.dual l))) := fun l =>
    Finset.single_le_sum (f := fun l => ht (value_2 O (𝓑.ω l)) + ht (value_2 O (𝓑.dual l)))
      (fun _ _ => add_nonneg (log_height_le_lem_12 _) (log_height_le_lem_12 _)) (Finset.mem_univ l)
  have h_step_hyp_25914 : WittSubspaceSystemNs 𝓑 y₁ H' O := by
    refine ⟨h_step_hyp_11110, h_det_mem_hyp_4, fun f hf => ?_⟩
    have h0 := log_height_le_lem_12 (value_2 O 𝓑.t)
    have h1 := log_height_le_lem_12 (value_2 O y₁)
    have h2 : 0 ≤ ∑ l, (ht (value_2 O (𝓑.ω l)) + ht (value_2 O (𝓑.dual l))) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (log_height_le_lem_12 _) (log_height_le_lem_12 _)
    rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨h_mem_hyp_2992, by linarith⟩
    · exact ⟨h_mem_hyp_2612, by linarith⟩
    · have := h_step_hyp_19724 l
      have := log_height_le_lem_12 (value_2 O (𝓑.dual l))
      exact ⟨(h_mem_hyp_3264 l).1, by linarith⟩
    · have := h_step_hyp_19724 l
      have := log_height_le_lem_12 (value_2 O (𝓑.ω l))
      exact ⟨(h_mem_hyp_3264 l).2, by linarith⟩
  have hcov := hloc O H' h_step_hyp_25914 fun u hu => (h_ne_zero_hyp_624 u hu).1
  set E := (G matrix_linear_eq_of_cont_lem_18 : ℝ) * (1 + H₃ + ∑ i : Unit, (ht (value_2 (x i) 𝓑.t) + ht (value_2 (x i) y₁))) / (g' + 1) + e
    with hE
  have h_step_hyp_30618 := polynomial_rings_eq_of_mvpoly_poly_lem_560 (fun _ => Ξ) ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun i u hu =>
    ⟨(h_step_hyp_60028 u hu).1, fun j hj => absurd hj (lt_irrefl 0)⟩⟩ fun i u hu =>
    ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  have h_norm_lt_hyp_26 := witt_subspace_prop_lem_932 Ξ (value_2 O) (fun k => value_2 O (𝓑.D k)) S (G g₁) E (x₁ := value_2 O s₁)
    (x₂ := value_2 O s₀) h_step_hyp_3358 h_ne_zero_hyp_624
    (fun w ν hν h_sum_hyp_278 => by
      obtain ⟨u, hu, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := (hcov w).1 ν hν h_sum_hyp_278
      exact ⟨u, hu, by rw [← (h_step_hyp_59736 u hu).2]; exact supp_coeff_le_of_mvpoly_poly_lem_80 a₁, by rw [← (h_step_hyp_59736 u hu).2]; exact supp_coeff_le_of_mvpoly_poly_lem_80 a₀⟩)
    (fun w hw hS1 => by
      obtain ⟨u, hu, hu1, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := (hcov w).2 hw hS1
      exact ⟨u, hu, hu1, (supp_coeff_le_of_mvpoly_poly_lem_80 a₁ a₁).1, (supp_coeff_le_of_mvpoly_poly_lem_80 a₀ a₀).1⟩)
    (fun a b ha hb hunit => by
      have h := h_step_hyp_30618 (fun _ => a) (fun _ => b) (fun _ v => ha v) (fun _ w => hb w) (fun w hw _ => by
        have hw' : ∀ c ∈ S, w c = 1 := fun c hc => by
          have h2 : z.val (algebraMap F K c) = c := (matrix_linear_eq_of_mvpoly_poly_lem_12.const c).2
          rw [← h2]
          exact hw _ (Finset.mem_map_of_mem _ hc)
        rw [h_ideal_hyp_2 _ (h_mem_hyp_3120 _ (Finset.mem_union_left _ (hb w)))]
        exact hunit w hw')
      simp only [Finset.univ_unique, Finset.sum_singleton] at h
      have e1 : ∀ k ∈ Ξ, z.val (𝓑.D k / k) = value_2 O (𝓑.D k) / value_2 O k := fun k hk => by
        rw [← (h_step_hyp_59736 k hk).2]
        exact h_ideal_hyp_2 _ (h_step_hyp_59736 k hk).1
      have ha' : (fun v => value_2 O (𝓑.D (a v)) / value_2 O (a v)) = fun v => z.val (𝓑.D (a v) / a v) :=
        funext fun v => (e1 _ (ha v)).symm
      have hb' : (fun w => value_2 O (𝓑.D (b w)) / value_2 O (b w)) = fun w => z.val (𝓑.D (b w) / b w) :=
        funext fun w => (e1 _ (hb w)).symm
      rw [ha', hb']
      exact h)
  rw [← h_step_hyp_51020] at h_norm_lt_hyp_26
  have hunit : ∑ i : Unit, (ht (value_2 (x i) 𝓑.t) + ht (value_2 (x i) y₁)) = ht (value_2 O 𝓑.t) + ht (value_2 O y₁) := by
    simp [h_step_hyp_53412]
  rw [hE, hunit] at h_norm_lt_hyp_26
  have hsS : ∑ c ∈ S, ht c ≤ (G g₁ : ℝ) * H₂ := by
    have h1 : ∑ c ∈ S, ht c ≤ S.card • H₂ := Finset.sum_le_card_nsmul _ _ _ fun c hc => (hS c hc).2
    rw [nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hH₁.trans hH₂))
    exact_mod_cast (Nat.le_add_left _ _).trans hcard
  set M := G (g₄ + matrix_linear_eq_of_cont_lem_18) with h_step_hyp_22732
  have h_step_hyp_18768 := hG.1
  have h_le_hyp_15442 : ∀ b, b ≤ g₄ + matrix_linear_eq_of_cont_lem_18 → (G b : ℝ) ≤ M := fun b hb => by exact_mod_cast h_step_hyp_18768 hb
  have h_le_hyp_2890 : g ≤ g₁ := abelian_heights_le_lem_8 hG g
  have hD : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ (g' : ℝ) + 1 := by
    have : 64 * (1 + M) ^ 8 ≤ g' := h_card_hyp_132.2.2.trans hgg'
    have : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ g' := by exact_mod_cast this
    linarith
  have hL : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ G' g := by exact_mod_cast h_card_hyp_132.2.2
  exact witt_subspace_prop_of_log_lem (M := M) (c₁ := G g) (c₂ := G g₁) (c₃ := G g₂) (c₄ := G g₃) (val_fld_1698 := G g₄) (CardStruct150 := G matrix_linear_eq_of_cont_lem_18)
    (Nat.cast_nonneg _) h_ne_zero_hyp_280 he0
    ⟨Nat.cast_nonneg _, h_le_hyp_15442 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_le_hyp_15442 _ (by omega)⟩
    ⟨Nat.cast_nonneg _, h_le_hyp_15442 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_le_hyp_15442 _ (by omega)⟩
    ⟨Nat.cast_nonneg _, h_le_hyp_15442 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_le_hyp_15442 _ (by omega)⟩ hD hL hsS
    (Finset.sum_nonneg fun _ _ => log_height_le_lem_12 _) (log_height_le_lem_12 _) (log_height_le_lem_12 _) (log_height_le_lem_12 _) h_norm_lt_hyp_26 hτ
    (hb y₁ (Or.inl rfl)) (hb t₀ (Or.inr (Or.inl rfl))) (hb y₀ (Or.inr (Or.inr rfl))) h_step_hyp_48764

end Corollaries.Curves
