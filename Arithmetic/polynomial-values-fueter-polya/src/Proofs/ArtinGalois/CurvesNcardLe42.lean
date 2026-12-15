module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
public import Proofs.ArtinGalois.CurvesLogHeightLePart2

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128

namespace ArtinGaloisNs876

private theorem ncard_le_lem_42 {α β : Type} (f : α → β) {A : Set α} {B : ℕ}
    (h : ∀ P ⊆ A, P.Finite → (f '' P).encard ≤ B) : (f '' A).encard ≤ B := by
  by_contra hlt
  have hk : ((B + 1 : ℕ) : ℕ∞) ≤ (f '' A).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨X, hX, h_card_eq_hyp_30⟩ := Set.exists_subset_encard_eq hk
  have h_fin_place_prod_eq_hyp_2 : X.Finite := Set.finite_of_encard_eq_coe h_card_eq_hyp_30
  obtain ⟨P, h_step_hyp_36616, hPf, h_eq_hyp_7576⟩ := Set.exists_subset_image_finite_and.1 ⟨X, hX, h_fin_place_prod_eq_hyp_2, rfl⟩
  have := h P h_step_hyp_36616 hPf
  rw [← h_eq_hyp_7576, h_card_eq_hyp_30] at this
  norm_cast at this
  omega

private theorem witt_subspace_le_lem_1242 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : x ≤ G x := by
  have := witt_subspace_le_lem_1242 hG x
  nlinarith

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤
    b') :
    G^[i] b ≤ G^[j] b' := by
  refine ((hG.1.iterate i) hb).trans ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => combinatorics_graph_le_lem_1332 hG x) m _

private theorem abelian_heights_le_lem_4 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij :
    i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (combinatorics_graph_le_lem_1586 hG hij le_rfl)

private theorem artin_galois_le_lem_3310 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := witt_subspace_le_lem_1242 hG (G^[i] b)
  nlinarith

private theorem artin_galois_le_lem_1806 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := witt_subspace_le_lem_1242 hG (G^[i] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem artin_galois_le_lem_438 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem core_arithmetic_le_lem_3744 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x : ℕ} (b : ℕ) (hx : x ≤ 4) : x ≤ G^[1]
    b := by
  have := witt_subspace_le_lem_1242 hG b
  have h4 : 2 ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [Function.iterate_one]
  omega

private theorem artin_galois_le_lem_3074 {a e c κ h σ m w u E₁ p : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hm0 : 0 ≤ m) (hw : 4 * (a + 2) * a * w ≤ 1 + h + σ)
    (hm : m ≤ w + e) (hκ : 4 * (a + 2) ^ 2 ≤ κ) (hu : u * κ = a * (1 + h + m) + h) (hE : E₁ = u + a
        * m + c)
    (matrix_linear_exists_lem_288 : σ ≤ a * h + E₁) (absDef_164 : h ≤ p + 1) (hp : p ≤ E₁) :
    h + σ ≤ 1 + 2 * (a * e + (a + 2) * (a * e + c) + a + 1) := by
  have h_le_hyp_5262 : 0 < κ := by nlinarith
  have haw : a * w ≤ 1 + h + σ := by nlinarith
  have hH : a * (1 + h + m) + h ≤ (a + 2) * (1 + h + σ) + a * e := by
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have hu0 : 0 ≤ u := by
    by_contra hneg
    have : u * κ < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) h_le_hyp_5262
    nlinarith [mul_nonneg ha hm0]
  have h1 : (a + 2) * u * (4 * (a + 2) ^ 2) ≤ (a + 2) * u * κ :=
    mul_le_mul_of_nonneg_left hκ (by positivity)
  have h2 : (a + 2) * u * κ = (a + 2) * (a * (1 + h + m) + h) := by rw [mul_assoc, hu]
  have h3 : (a + 2) * (a * (1 + h + m) + h) ≤ (a + 2) * ((a + 2) * (1 + h + σ) + a * e) :=
    mul_le_mul_of_nonneg_left hH (by linarith)
  have h4 : (a + 2) * (a * e) ≤ 4 * (a + 2) ^ 2 * (a * e) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg ha he)
  have hu' : (a + 2) * u ≤ (1 + h + σ) / 4 + a * e := by
    by_contra hlt
    have h5 := mul_lt_mul_of_pos_right (not_le.mp hlt) (by positivity : (0 : ℝ) < 4 * (a + 2) ^ 2)
    nlinarith
  have h_le_hyp_6598 : (a + 2) * (a * w) ≤ (1 + h + σ) / 4 := by nlinarith
  have h_exp_le_hyp_114 : (a + 2) * E₁ ≤ (a + 2) * u + (a + 2) * (a * w) + (a + 2) * (a * e + c) := by
    rw [hE]
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have core_arithmetic_eq_lem_23628 : (a + 1) * h ≤ (a + 1) * (E₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by
      linarith)
  nlinarith


private def core_arithmetic_lt_lem_562 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (matrix_linear_eq_lem_1754 g)

private def artinGaloisDef_156 (G : ℕ → ℕ) (g : ℕ) : ℕ := 4 * (core_arithmetic_lt_lem_562 G g + 2) ^ 2

private def artinGaloisDef_572 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G g + k) + 4 * (core_arithmetic_lt_lem_562 G g + 2) * core_arithmetic_lt_lem_562 G g * G k

private def artinGaloisDef_468 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  1 + 2 * (core_arithmetic_lt_lem_562 G g * G (artinGaloisDef_572 G g k) +
    (core_arithmetic_lt_lem_562 G g + 2) * (core_arithmetic_lt_lem_562 G g * G (artinGaloisDef_572 G g k) + G (matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G
        g)) +
      core_arithmetic_lt_lem_562 G g + 1)

private def coreArithmeticDef_1096 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  core_arithmetic_lt_lem_562 G g * (1 + G k) * (1 + artinGaloisDef_468 G g k) + core_arithmetic_lt_lem_562 G g * G (artinGaloisDef_572 G g k)

private def IsArtinGaloisLePred28 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (matrix_linear_eq_lem_1754 g) + (G (matrix_linear_eq_lem_1754 g + G (artinGaloisDef_572 G g k)) +
    (G (matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G g + G (artinGaloisDef_572 G g k)) + G (k + coreArithmeticDef_1096 G g k)))

private theorem artin_galois_le_lem_56 {a c γ X : ℝ} (hγ : 0 < γ) (hX : 0 ≤ X) (h : 4 * (a + 2) * a * c ≤
    γ) :
    4 * (a + 2) * a * (c * X / γ) ≤ X := by
  rw [mul_div_assoc', div_le_iff₀ hγ]
  nlinarith [mul_le_mul_of_nonneg_right h hX]

private theorem artin_galois_le_lem_2054 {L c X γ e : ℝ} (hγ : 0 < γ) (h_subset_hyp_160 : 0 ≤ c * X) (he : 0 ≤ e)
    (hL : L ≤ c * X) : max 0 (L / γ + e) ≤ c * X / γ + e :=
  max_le (by positivity) (by linarith [div_le_div_of_nonneg_right hL hγ.le])

private theorem artin_galois_le_lem_3168 {a c e h σ m M : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (hm : m ≤ c * (1 + h + σ) + e) (hM : h + σ ≤ M) : a * (1 + h + m) ≤ a * (1 + c) * (1 + M) + a *
        e := by
  have e0 : c * (1 + h + σ) ≤ c * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hc
  have e1 : 1 + h + m ≤ (1 + c) * (1 + M) + e := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e1 ha]

private theorem card_norm_sum_le_lem_10 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hW : DiscrFinrankLogStruct6 G) (hK : IsDiscrFinrankLogLePred G)
    (hB : IsWittSubspaceLePred134 G) {g : ℕ} (hg : 2 ≤ g) {E K₀ : Type} [Field E] [NumberField E] [Field K₀]
    [Algebra E K₀] (G₁ : E[X][X]) (t₀ y₀ : K₀) (hK₀ : MatrixLinearNs232 E K₀) (hg₀ : genus E K₀ = g)
    (hm₀ : IsModel G₁ t₀ y₀) (IsPolyCoeffNatDegLePred6 : DegreeLe G₁ (matrix_linear_eq_lem_1754 g)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_le_hyp_10150 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + height_2 G₁ + σ))
    (artin_galois_exists_of_submodule_matrix_lem : ∀ (P : E[X][X]) (t' y' : K₀), IsModel P t' y' → DegreeLe P (matrix_linear_eq_lem_1754 g) →
      height_2 G₁ ≤ height_2 P + 1) :
    ((fun O => value_2 O t₀) '' {O : points_2 E K₀ | σ ≤ ht (value_2 O t₀) + ht (value_2 O y₀) ∧
      ht (value_2 O t₀) + ht (value_2 O y₀) ≤ G (matrix_linear_eq_lem_1754 g) * (1 + height_2 G₁ +
        max 0 (Real.log |(discr E : ℝ)| / ((artinGaloisDef_572 G g (finrank ℚ E) : ℝ) + 1) +
          G (artinGaloisDef_572 G g (finrank ℚ E))))}).encard ≤
      ((G (matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G g + G (artinGaloisDef_572 G g (finrank ℚ E))) +
        G (finrank ℚ E + coreArithmeticDef_1096 G g (finrank ℚ E)) : ℕ) : ℕ∞) := by
  set n := matrix_linear_eq_lem_1754 g with hn
  set k := finrank ℚ E with hk
  set a := G n with ha
  set c := G k with hc
  set k' := artinGaloisDef_156 G g with hk'
  set g' := artinGaloisDef_572 G g k with hg'
  set e := G g' with he
  set MatrixLinearNs650 := G (n + k') with h_step_hyp_30102
  set h := height_2 G₁ with h_step_hyp_46598
  have h0 : 0 ≤ h := ArtinGaloisNs2654.sum_le_lem_770 G₁
  have h_eq_hyp_6070 : n + k' + k ≤ g' := (combinatorics_graph_le_lem_1332 hG _).trans (Nat.le_add_right _ _)
  have h_lt_hyp_224 : k ≤ g' := by omega
  have h_le_hyp_5968 : MatrixLinearNs650 ≤ g' := (hG.1 (by omega : n + k' ≤ n + k' + k)).trans (Nat.le_add_right _ _)
  have hgg : 4 * (a + 2) * a * c ≤ g' := Nat.le_add_left _ _
  set L := Real.log |(discr E : ℝ)| with h_log_abs_hyp_20
  set m := max 0 (L / ((g' : ℝ) + 1) + (e : ℝ)) with h_step_hyp_22828
  have hm0 : 0 ≤ m := le_max_left _ _
  set Λ₀ := (a : ℝ) * (1 + h + m) with h_le_hyp_13046
  set Small := {O : points_2 E K₀ | σ ≤ ht (value_2 O t₀) + ht (value_2 O y₀) ∧
    ht (value_2 O t₀) + ht (value_2 O y₀) ≤ Λ₀} with h_step_hyp_12804
  by_cases hN : ((G (n + k' + e)) : ℕ∞) < Small.encard
  · have h_le_hyp_6862 : 0 ≤ Λ₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    set H := Λ₀ + h with hH
    set E₁ := H / ((k' : ℝ) + 1) + (a : ℝ) * m + (MatrixLinearNs650 : ℝ) with h_step_hyp_23638
    obtain ⟨⟨P', t', y', h_step_hyp_54500, h_coeff_hyp_86, h_step_hyp_58402⟩, O, h_prod_mem_hyp_44, hO⟩ := hK G (fun g d => d ≤ g)
      (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀ n k' g' H E₁ Small hK₀ (by rw [hg₀]; exact
          hg) hm₀ IsPolyCoeffNatDegLePred6
      (by linarith) (fun O hO => by linarith [hO.2, ArtinGaloisNs2654.log_height_le_lem_88 (value_2 O y₀)]) h_le_hyp_5968
          h_lt_hyp_224 hN le_rfl
    rw [hg₀] at h_coeff_hyp_86
    have h_eventually_hyp_196 := artin_galois_exists_of_submodule_matrix_lem P' t' y' h_step_hyp_54500 h_coeff_hyp_86
    have hX : 0 ≤ 1 + h + σ := by linarith
    have hγ : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hgg' : 4 * ((a : ℝ) + 2) * a * c ≤ (g' : ℝ) + 1 := by
      have : ((4 * (a + 2) * a * c : ℕ) : ℝ) ≤ g' := by exact_mod_cast hgg
      push_cast at this
      linarith
    have h_subset_hyp_160 : (0 : ℝ) ≤ c * (1 + h + σ) := mul_nonneg (Nat.cast_nonneg _) hX
    have hw := artin_galois_le_lem_56 hγ hX hgg'
    have hmw : m ≤ c * (1 + h + σ) / ((g' : ℝ) + 1) + e :=
      artin_galois_le_lem_2054 hγ h_subset_hyp_160 (Nat.cast_nonneg _) h_le_hyp_10150
    have hκ : 4 * ((a : ℝ) + 2) ^ 2 ≤ (k' : ℝ) + 1 := by
      have : (k' : ℝ) = 4 * ((a : ℝ) + 2) ^ 2 := by simp [hk', artinGaloisDef_156, core_arithmetic_lt_lem_562, ha, hn]
      linarith
    have hu : H / ((k' : ℝ) + 1) * ((k' : ℝ) + 1) = a * (1 + h + m) + h :=
      div_mul_cancel₀ _ (by positivity)
    have hsum := artin_galois_le_lem_3074 (e := (e : ℝ)) (c := (MatrixLinearNs650 : ℝ)) (Nat.cast_nonneg a) (Nat.cast_nonneg
        e)
      h0 hσ hm0 hw hmw hκ hu rfl (by linarith [h_prod_mem_hyp_44.1]) h_eventually_hyp_196 h_step_hyp_58402
    have hM : h + σ ≤ artinGaloisDef_468 G g k := by
      have : (artinGaloisDef_468 G g k : ℝ) = 1 + 2 * (a * e + (a + 2) * (a * e + MatrixLinearNs650) + a + 1) := by
        simp [artinGaloisDef_468, core_arithmetic_lt_lem_562, ha, he, h_step_hyp_30102, hk', hg', hn]
      linarith
    have hm' : m ≤ c * (1 + h + σ) + e := by
      have : c * (1 + h + σ) / ((g' : ℝ) + 1) ≤ c * (1 + h + σ) :=
        div_le_self h_subset_hyp_160 (by linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')])
      linarith
    have hΛ : Λ₀ ≤ coreArithmeticDef_1096 G g k := by
      have core_arithmetic_eq_lem_15176 : (coreArithmeticDef_1096 G g k : ℝ) = a * (1 + c) * (1 + artinGaloisDef_468 G g k) + a * e := by
        simp [coreArithmeticDef_1096, core_arithmetic_lt_lem_562, ha, hc, he, hg', hn]
      rw [core_arithmetic_eq_lem_15176]
      exact artin_galois_le_lem_3168 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hσ hm' hM
    have hsub : (fun O => value_2 O t₀) '' Small ⊆ {x : E | ht x ≤ (coreArithmeticDef_1096 G g k : ℕ)} := by
      rintro _ ⟨O, hO, rfl⟩
      change ht (value_2 O t₀) ≤ _
      linarith [hO.2, ArtinGaloisNs2654.log_height_le_lem_88 (value_2 O y₀)]
    refine (Set.encard_le_encard hsub).trans (((hW E).2 _).trans ?_)
    exact_mod_cast Nat.le_add_left _ _
  · refine (Set.encard_image_le _ _).trans ((not_lt.mp hN).trans ?_)
    exact_mod_cast Nat.le_add_right _ _

private theorem artin_galois_prop_lem_1754 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hF : ArtinGaloisNs2138) (hW :
    DiscrFinrankLogStruct6 G)
    (hSub : NcardStruct8 G) (hL : IsDiscrFinrankLogLePred8 G) (hK : IsDiscrFinrankLogLePred G) (hB : IsWittSubspaceLePred134 G) {g : ℕ}
        (hg : 2 ≤ g)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K) (T :
        Set F) (σ : ℝ)
    (Q : Set (points_2 F K)) (hKc : MatrixLinearNs232 F K) (h_le_hyp_4416 : genus F K = g) (hm : IsModel G₀ t y)
    (hd : DegreeLe G₀ (matrix_linear_eq_lem_1754 g))
    (artin_galois_exists_of_submodule_matrix_lem : ∀ (P : F[X][X]) (t' y' : K), IsModel P t' y' → DegreeLe P (matrix_linear_eq_lem_1754 g) →
      height_2 G₀ ≤ height_2 P + 1)
    (hσ : 0 ≤ σ) (hT : ∀ x ∈ T, ht x ≤ height_2 G₀ + σ) (h_step_hyp_40776 : ∀ i j, (G₀.coeff i).coeff j ∈ adjoin
        ℚ T)
    (hQ : ∀ O ∈ Q, value_2 O t ∈ adjoin ℚ T ∧ value_2 O y ∈ adjoin ℚ T ∧ σ ≤ ht (value_2 O t) + ht (value_2
        O y)) :
    ((fun O => value_2 O t) '' Q).encard ≤ IsArtinGaloisLePred28 G g (finrank ℚ (adjoin ℚ T)) := by
  set E := adjoin ℚ T
  set f : E →+* F := algebraMap E F with hf
  have h3 : ∀ x : E, ht (f x) = ht x := hF.2.2 E F f
  obtain ⟨G₁, hG₁⟩ := ArtinGaloisNs2654.witt_subspace_exists_of_supp_lem E G₀ h_step_hyp_40776
  have absDef_164 : IsModel (G₁.map (mapRingHom (algebraMap E F))) t y := by rw [hG₁]; exact hm
  have IsPolyCoeffNatDegLePred6 : DegreeLe G₁ (matrix_linear_eq_lem_1754 g) := 
    (ArtinGaloisNs2654.artin_galois_iff_lem_120 f G₁ _).1 (by rw [hG₁]; exact hd)
  have hh₁ : height_2 G₁ = height_2 G₀ := by rw [← hG₁, ArtinGaloisNs2654.artin_galois_eq_lem_114 f h3]
  obtain ⟨K₀, _, _, t₀, y₀, B, hK₀, hm₀, hgen, hBc, h_eq_hyp_3838, h_mem_hyp_2430⟩ :=
    hSub E F K G₁ t y (matrix_linear_eq_lem_1754 g) hKc IsPolyCoeffNatDegLePred6 absDef_164
  have hg₀ : genus E K₀ = g := hgen.trans h_le_hyp_4416
  have h2 : 2 ≤ genus E K₀ := by rw [hg₀]; exact hg
  have h_le_hyp_10150 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + height_2 G₁ + σ) := by
    have := (hW E).1 (((↑) : E → F) ⁻¹' T) (height_2 G₀ + σ) (ArtinGaloisNs2654.artin_galois_eq_lem_1584
        T)
      (by linarith [ArtinGaloisNs2654.sum_le_lem_770 G₀]) fun x hx => by rw [← h3 x]; exact hT _ hx
    rw [hh₁]
    linarith
  have h_step_hyp_44682 : ∀ (P : E[X][X]) (t' y' : K₀), IsModel P t' y' → DegreeLe P (matrix_linear_eq_lem_1754 g) →
      height_2 G₁ ≤ height_2 P + 1 := by
    intro P t' y' hP h_eq_hyp_4996
    obtain ⟨t'', y'', h_lt_hyp_580⟩ := h_eq_hyp_3838 P t' y' hP
    have := artin_galois_exists_of_submodule_matrix_lem _ t'' y'' h_lt_hyp_580 ((ArtinGaloisNs2654.artin_galois_iff_lem_120 f P _).2 h_eq_hyp_4996)
    rwa [ArtinGaloisNs2654.artin_galois_eq_lem_114 f h3, ← hh₁] at this
  have h_eq_hyp_6070 : matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G g + finrank ℚ E ≤ artinGaloisDef_572 G g (finrank ℚ E) :=
    (combinatorics_graph_le_lem_1332 hG _).trans (Nat.le_add_right _ _)
  have h_step_hyp_55716 : G (matrix_linear_eq_lem_1754 g) ≤ artinGaloisDef_572 G g (finrank ℚ E) :=
    (hG.1 (by omega)).trans (Nat.le_add_right _ _)
  have h_step_hyp_47216 := card_norm_sum_le_lem_10 hG hW hK hB hg G₁ t₀ y₀ hK₀ hg₀ hm₀ IsPolyCoeffNatDegLePred6 hσ h_le_hyp_10150 h_step_hyp_44682
  have h_eq_hyp_6426 := hL G (fun g d => d ≤ g) (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀
      (matrix_linear_eq_lem_1754 g)
    (artinGaloisDef_572 G g (finrank ℚ E)) hK₀ h2 hm₀ IsPolyCoeffNatDegLePred6 h_step_hyp_55716 (show finrank ℚ E ≤ _ by omega)
  set Λ₀ : ℝ := G (matrix_linear_eq_lem_1754 g) * (1 + height_2 G₁ +
    max 0 (Real.log |(discr E : ℝ)| / ((artinGaloisDef_572 G g (finrank ℚ E) : ℝ) + 1) +
      G (artinGaloisDef_572 G g (finrank ℚ E)))) with h_le_hyp_13046
  set s : points_2 E K₀ → ℝ := fun O => ht (value_2 O t₀) + ht (value_2 O y₀) with hs
  have hsub : (fun O => value_2 O t) '' Q ⊆ (fun O => value_2 O t) '' B ∪
      f '' ((fun O => value_2 O t₀) '' {O | Λ₀ < s O} ∪
        (fun O => value_2 O t₀) '' {O | σ ≤ s O ∧ s O ≤ Λ₀}) := by
    rintro _ ⟨O, h_eq_hyp_5074, rfl⟩
    by_cases h_mem_hyp_3058 : O ∈ B
    · exact Or.inl ⟨O, h_mem_hyp_3058, rfl⟩
    · right
      obtain ⟨ht', hy', h_mem_hyp_918⟩ := hQ O h_eq_hyp_5074
      obtain ⟨h_step_hyp_54108, e1, e2⟩ := h_mem_hyp_2430 O h_mem_hyp_3058 ⟨value_2 O t, ht'⟩ ⟨value_2 O y, hy'⟩ rfl rfl
      refine ⟨value_2 h_step_hyp_54108 t₀, ?_, by rw [e1]; rfl⟩
      have h_eq_hyp_2826 : σ ≤ s h_step_hyp_54108 := by
        have matrix_linear_eq_lem_9940 : ht (value_2 h_step_hyp_54108 t₀) = ht (value_2 O t) := by rw [e1, ← h3]; rfl
        have matrix_linear_eq_lem_662 : ht (value_2 h_step_hyp_54108 y₀) = ht (value_2 O y) := by rw [e2, ← h3]; rfl
        change σ ≤ ht (value_2 h_step_hyp_54108 t₀) + ht (value_2 h_step_hyp_54108 y₀)
        rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
        exact h_mem_hyp_918
      by_cases hΛ : s h_step_hyp_54108 ≤ Λ₀
      · exact Or.inr ⟨h_step_hyp_54108, ⟨h_eq_hyp_2826, hΛ⟩, rfl⟩
      · exact Or.inl ⟨h_step_hyp_54108, not_le.mp hΛ, rfl⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
  refine (add_le_add ((Set.encard_image_le _ _).trans hBc)
    ((Set.encard_image_le _ _).trans ((Set.encard_union_le _ _).trans
      (add_le_add ((Set.encard_image_le _ _).trans h_eq_hyp_6426) h_step_hyp_47216)))).trans ?_
  simp only [IsArtinGaloisLePred28]
  push_cast
  exact le_rfl

private theorem artin_galois_prop_of_finrank_lem_10 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hF : ArtinGaloisNs2138) (hW : DiscrFinrankLogStruct6 G)
    (hSub : NcardStruct8 G) (hL : IsDiscrFinrankLogLePred8 G) (hK : IsDiscrFinrankLogLePred G) (hB : IsWittSubspaceLePred134 G) {g : ℕ}
        (hg : 2 ≤ g)
    (d : ℕ) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
    (h_diff_hyp_104 : finrank ℚ F = d) (hKc : MatrixLinearNs232 F K) (h_le_hyp_4416 : genus F K = g) (hm : IsModel G₀ t y)
    (hd : DegreeLe G₀ (matrix_linear_eq_lem_1754 g))
    (artin_galois_exists_of_submodule_matrix_lem : ∀ (P : F[X][X]) (t' y' : K), IsModel P t' y' → DegreeLe P (matrix_linear_eq_lem_1754 g) →
      height_2 G₀ ≤ height_2 P + 1)
    (S : Set (points_2 F K)) (hS : S.Finite) :
    ((fun O => value_2 O t) '' S).encard ≤ ∑ k ∈ Finset.range (d + 1), IsArtinGaloisLePred28 G g k := by
  set s : points_2 F K → ℝ := fun O => ht (value_2 O t) + ht (value_2 O y) with h_step_hyp_2560
  have hs0 : ∀ O, 0 ≤ s O := fun O => add_nonneg (ArtinGaloisNs2654.log_height_le_lem_88 _)
      (ArtinGaloisNs2654.log_height_le_lem_88 _)
  set Z : Set F := {x | ∃ i j, (G₀.coeff i).coeff j = x ∧ x ≠ 0}
  set T : points_2 F K → Set F :=
    fun O => Z ∪ {x | ∃ O' ∈ S, s O' ≤ s O ∧ (x = value_2 O' t ∨ x = value_2 O' y)}
  set Φ : points_2 F K → IntermediateField ℚ F := fun O => adjoin ℚ (T O)
  have hmono : ∀ O O', s O ≤ s O' → Φ O ≤ Φ O' := fun O O' h_step_hyp_1184 =>
    adjoin.mono _ _ _ (Set.union_subset_union_right _ fun _ ⟨r, hr, hrs, hx⟩ => ⟨r, hr, hrs.trans
        h_step_hyp_1184, hx⟩)
  have hle : ∀ O, finrank ℚ (Φ O) ≤ d := fun O =>
    (finrank_le_of_le_right le_top).trans_eq (finrank_top'.trans h_diff_hyp_104)
  have hcov : (fun O => value_2 O t) '' S ⊆
      ⋃ k ∈ Finset.range (d + 1), (fun O => value_2 O t) '' {O ∈ S | finrank ℚ (Φ O) = k} := by
    rintro _ ⟨O, hO, rfl⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle O))) ⟨O, ⟨hO, rfl⟩, rfl⟩
  refine (Set.encard_le_encard hcov).trans ((ArtinGaloisNs2654.ncard_le_of_card_lem _ _).trans ?_)
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  set R := {O ∈ S | finrank ℚ (Φ O) = k}
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, Set.image_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨h_step_hyp_54108, h_le_hyp_7466, h_step_hyp_4354⟩ := Set.exists_min_image R s (hS.subset (Set.sep_subset _ _)) hR
  have hΦ : ∀ O ∈ R, Φ O = Φ h_step_hyp_54108 := fun O hO => by
    rcases le_total (s O) (s h_step_hyp_54108) with h' | h'
    · exact IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hO.2.trans h_le_hyp_7466.2.symm)
    · exact (IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (h_le_hyp_7466.2.trans hO.2.symm)).symm
  have hT : ∀ x ∈ T h_step_hyp_54108, ht x ≤ height_2 G₀ + s h_step_hyp_54108 := by
    rintro x (⟨i, j, rfl, hx⟩ | ⟨O, hO, h_step_hyp_35704, rfl | rfl⟩)
    · linarith [ArtinGaloisNs2654.log_coeff_le_of_mvpoly_poly_lem G₀ hx, hs0 h_step_hyp_54108]
    · linarith [ArtinGaloisNs2654.log_height_le_lem_88 (value_2 O y), ArtinGaloisNs2654.sum_le_lem_770 G₀]
    · linarith [ArtinGaloisNs2654.log_height_le_lem_88 (value_2 O t), ArtinGaloisNs2654.sum_le_lem_770 G₀]
  have h_step_hyp_40776 : ∀ i j, (G₀.coeff i).coeff j ∈ Φ h_step_hyp_54108 := fun i j => by
    by_cases hx : (G₀.coeff i).coeff j = 0
    · rw [hx]
      exact zero_mem _
    · exact subset_adjoin ℚ _ (Or.inl ⟨i, j, rfl, hx⟩)
  have hmem : ∀ O ∈ R, value_2 O t ∈ Φ h_step_hyp_54108 ∧ value_2 O y ∈ Φ h_step_hyp_54108 := fun O hO => by
    rw [← hΦ O hO]
    exact ⟨subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inl rfl⟩),
      subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inr rfl⟩)⟩
  have := artin_galois_prop_lem_1754 hG hF hW hSub hL hK hB hg G₀ t y (T h_step_hyp_54108) (s h_step_hyp_54108) R hKc h_le_hyp_4416 hm hd
      artin_galois_exists_of_submodule_matrix_lem
    (hs0 h_step_hyp_54108) hT h_step_hyp_40776 fun O hO => ⟨(hmem O hO).1, (hmem O hO).2, h_step_hyp_4354 O hO⟩
  rwa [show finrank ℚ (adjoin ℚ (T h_step_hyp_54108)) = k from h_le_hyp_7466.2] at this

private theorem artin_galois_le_lem_3290 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g k b : ℕ} (hgb : g ≤ b) (abs_eq_lem_1206 : k ≤ b) :
    IsArtinGaloisLePred28 G g k ≤ G^[28] b := by
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => abelian_heights_le_lem_4 hG
      hx hij
  have hg0 : g ≤ G^[0] b := hgb
  have core_arithmetic_exists_lem_758 : k ≤ G^[0] b := abs_eq_lem_1206
  have h4 : 4 ≤ G^[1] b := core_arithmetic_le_lem_3744 hG b le_rfl
  have h1 : 1 ≤ G^[1] b := core_arithmetic_le_lem_3744 hG b (by norm_num)
  have h2 : 2 ≤ G^[1] b := core_arithmetic_le_lem_3744 hG b (by norm_num)
  have hgg : g * g ≤ G^[1] b := artin_galois_le_lem_1806 hG hg0 hg0
  have h_le_hyp_9620 : g * g * g ≤ G^[2] b := artin_galois_le_lem_1806 hG hgg (up hg0 (by norm_num))
  have h_norm_lt_hyp_22 : 4 * 4 ≤ G^[2] b := artin_galois_le_lem_1806 hG h4 h4
  have hn : matrix_linear_eq_lem_1754 g ≤ G^[3] b := by
    have := artin_galois_le_lem_1806 hG h_norm_lt_hyp_22 h_le_hyp_9620
    calc matrix_linear_eq_lem_1754 g = 12 * (g * g * g) := by simp only [matrix_linear_eq_lem_1754]; ring
      _ ≤ 4 * 4 * (g * g * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := this
  have ha : G (matrix_linear_eq_lem_1754 g) ≤ G^[4] b := artin_galois_le_lem_438 hG hn
  have hc : G k ≤ G^[1] b := artin_galois_le_lem_438 hG core_arithmetic_exists_lem_758
  have matrix_linear_eq_lem_2406 : G (matrix_linear_eq_lem_1754 g) + 2 ≤ G^[5] b := artin_galois_le_lem_3310 hG ha (up h2 (by norm_num))
  have hsq : (G (matrix_linear_eq_lem_1754 g) + 2) ^ 2 ≤ G^[6] b := by
    rw [pow_two]
    exact artin_galois_le_lem_1806 hG matrix_linear_eq_lem_2406 matrix_linear_eq_lem_2406
  have hk' : artinGaloisDef_156 G g ≤ G^[7] b := artin_galois_le_lem_1806 hG (up h4 (by norm_num)) hsq
  have h_le_hyp_2898 : matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G g ≤ G^[8] b := artin_galois_le_lem_3310 hG (up hn (by norm_num)) hk'
  have h_le_hyp_7836 : matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G g + k ≤ G^[9] b := artin_galois_le_lem_3310 hG h_le_hyp_2898 (up core_arithmetic_exists_lem_758 (by
      norm_num))
  have h_le_hyp_6776 : 4 * (G (matrix_linear_eq_lem_1754 g) + 2) ≤ G^[6] b := artin_galois_le_lem_1806 hG (up h4 (by norm_num)) matrix_linear_eq_lem_2406
  have h_step_hyp_4170 : 4 * (G (matrix_linear_eq_lem_1754 g) + 2) * G (matrix_linear_eq_lem_1754 g) ≤ G^[7] b :=
    artin_galois_le_lem_1806 hG h_le_hyp_6776 (up ha (by norm_num))
  have h_step_hyp_29406 : 4 * (G (matrix_linear_eq_lem_1754 g) + 2) * G (matrix_linear_eq_lem_1754 g) * G k ≤ G^[8] b :=
    artin_galois_le_lem_1806 hG h_step_hyp_4170 (up hc (by norm_num))
  have hg' : artinGaloisDef_572 G g k ≤ G^[11] b :=
    artin_galois_le_lem_3310 hG (up (artin_galois_le_lem_438 hG h_le_hyp_7836) (by norm_num)) (up h_step_hyp_29406 (by norm_num))
  have he : G (artinGaloisDef_572 G g k) ≤ G^[12] b := artin_galois_le_lem_438 hG hg'
  have h_eq_hyp_6426 : G (matrix_linear_eq_lem_1754 g + G (artinGaloisDef_572 G g k)) ≤ G^[14] b :=
    artin_galois_le_lem_438 hG (artin_galois_le_lem_3310 hG (up hn (by norm_num)) he)
  have h_eq_hyp_322 : G (matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G g + G (artinGaloisDef_572 G g k)) ≤ G^[14] b :=
    artin_galois_le_lem_438 hG (artin_galois_le_lem_3310 hG (up h_le_hyp_2898 (by norm_num)) he)
  have hKc : G (matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G g) ≤ G^[9] b := artin_galois_le_lem_438 hG h_le_hyp_2898
  have hae : G (matrix_linear_eq_lem_1754 g) * G (artinGaloisDef_572 G g k) ≤ G^[13] b := artin_galois_le_lem_1806 hG (up ha (by
      norm_num)) he
  have hs1 : G (matrix_linear_eq_lem_1754 g) * G (artinGaloisDef_572 G g k) + G (matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G g) ≤ G^[14]
      b :=
    artin_galois_le_lem_3310 hG hae (up hKc (by norm_num))
  have det_eq_lem_132 : (G (matrix_linear_eq_lem_1754 g) + 2) *
      (G (matrix_linear_eq_lem_1754 g) * G (artinGaloisDef_572 G g k) + G (matrix_linear_eq_lem_1754 g + artinGaloisDef_156 G g)) ≤ G^[15] b :=
    artin_galois_le_lem_1806 hG (up matrix_linear_eq_lem_2406 (by norm_num)) hs1
  have h_le_hyp_13608 := artin_galois_le_lem_3310 hG (up hae (by norm_num)) det_eq_lem_132
  have h_le_hyp_1842 := artin_galois_le_lem_3310 hG h_le_hyp_13608 (up ha (by norm_num))
  have h_le_hyp_10968 := artin_galois_le_lem_3310 hG h_le_hyp_1842 (up h1 (by norm_num))
  have h_lt_hyp_2168 := artin_galois_le_lem_1806 hG (up h2 (by norm_num)) h_le_hyp_10968
  have hM : artinGaloisDef_468 G g k ≤ G^[20] b := artin_galois_le_lem_3310 hG (up h1 (by norm_num)) h_lt_hyp_2168
  have hc1 : 1 + G k ≤ G^[5] b := artin_galois_le_lem_3310 hG (up h1 (by norm_num)) (up hc (by norm_num))
  have hac : G (matrix_linear_eq_lem_1754 g) * (1 + G k) ≤ G^[6] b := artin_galois_le_lem_1806 hG (up ha (by norm_num)) hc1
  have hM1 : 1 + artinGaloisDef_468 G g k ≤ G^[21] b := artin_galois_le_lem_3310 hG (up h1 (by norm_num)) hM
  have h_eq_hyp_4398 := artin_galois_le_lem_1806 hG (up hac (by norm_num)) hM1
  have hΛ : coreArithmeticDef_1096 G g k ≤ G^[23] b := artin_galois_le_lem_3310 hG h_eq_hyp_4398 (up hae (by norm_num))
  have h_step_hyp_28702 : G (k + coreArithmeticDef_1096 G g k) ≤ G^[25] b :=
    artin_galois_le_lem_438 hG (artin_galois_le_lem_3310 hG (up core_arithmetic_exists_lem_758 (by norm_num)) hΛ)
  have core_arithmetic_le_lem_4728 := artin_galois_le_lem_3310 hG (up h_eq_hyp_322 (by norm_num)) h_step_hyp_28702
  have core_arithmetic_le_lem_2850 := artin_galois_le_lem_3310 hG (up h_eq_hyp_6426 (by norm_num)) core_arithmetic_le_lem_4728
  exact artin_galois_le_lem_3310 hG (up ha (by norm_num)) core_arithmetic_le_lem_2850

private theorem witt_subspace_le_lem_1034 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), IsArtinGaloisLePred28 G g k) * (2 * matrix_linear_eq_lem_1754 g) ≤ G^[99] (g + d) := by
  set b := g + d
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => abelian_heights_le_lem_4 hG
      hx hij
  have hsum : ∑ k ∈ Finset.range (d + 1), IsArtinGaloisLePred28 G g k ≤ (d + 1) * G^[28] b := by
    calc ∑ k ∈ Finset.range (d + 1), IsArtinGaloisLePred28 G g k ≤ ∑ _k ∈ Finset.range (d + 1), G^[28] b :=
          Finset.sum_le_sum fun k hk => artin_galois_le_lem_3290 hG (by omega)
            (by have := Finset.mem_range.1 hk; omega)
      _ = (d + 1) * G^[28] b := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have core_arithmetic_eq_lem_3242 : d + 1 ≤ G^[2] b := artin_galois_le_lem_3310 hG (up (show d ≤ G^[0] b by simp [b]) (by norm_num))
    (core_arithmetic_le_lem_3744 hG b (by norm_num))
  have hs := artin_galois_le_lem_1806 hG (up core_arithmetic_eq_lem_3242 (by norm_num)) (le_refl (G^[28] b))
  have hg0 : g ≤ G^[0] b := by simp [b]
  have hgg : g * g ≤ G^[1] b := artin_galois_le_lem_1806 hG hg0 hg0
  have h_le_hyp_9620 : g * g * g ≤ G^[2] b := artin_galois_le_lem_1806 hG hgg (up hg0 (by norm_num))
  have h4 : 4 ≤ G^[1] b := core_arithmetic_le_lem_3744 hG b le_rfl
  have h_norm_lt_hyp_22 : 4 * 4 ≤ G^[2] b := artin_galois_le_lem_1806 hG h4 h4
  have h2 : 2 ≤ G^[1] b := core_arithmetic_le_lem_3744 hG b (by norm_num)
  have h2n : 2 * matrix_linear_eq_lem_1754 g ≤ G^[4] b := by
    have h_eq_hyp_4908 := artin_galois_le_lem_1806 hG h_norm_lt_hyp_22 h_le_hyp_9620
    have := artin_galois_le_lem_1806 hG (up h2 (by norm_num)) h_eq_hyp_4908
    calc 2 * matrix_linear_eq_lem_1754 g = 2 * (12 * (g * g * g)) := by simp only [matrix_linear_eq_lem_1754]; ring
      _ ≤ 2 * (4 * 4 * (g * g * g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
      _ ≤ _ := this
  have mvpoly_poly_tot_deg_le_lem_206 := artin_galois_le_lem_1806 hG (hsum.trans hs) (up h2n (by norm_num))
  exact up mvpoly_poly_tot_deg_le_lem_206 (by norm_num)

end ArtinGaloisNs876

theorem artin_galois_eq_lem_1256 : ArtinGaloisNs876 := by
  intro hV hM hF G G' hGG' hW hSub hL hK hB F _ _ K _ _ hKc hg2
  obtain ⟨hG, hG'⟩ := hGG'
  obtain ⟨G₀, t, y, hm, IsPolyCoeffNatDegLePred6, artin_galois_exists_of_submodule_matrix_lem⟩ := ArtinGaloisNs2654.artin_galois_exists_lem_408 hM hKc rfl hg2
  set n := matrix_linear_eq_lem_1754 (genus F K) with hn
  set AbelianHeightsNs314 := ∑ k ∈ Finset.range (finrank ℚ F + 1), ArtinGaloisNs876.IsArtinGaloisLePred28 G (genus F K) k
      with h_step_hyp_16512
  have h_step_hyp_30842 : ((fun O : points_2 F K => value_2 O t) '' Set.univ).encard ≤ AbelianHeightsNs314 :=
    ArtinGaloisNs876.ncard_le_lem_42 _ fun S _ hS =>
      ArtinGaloisNs876.artin_galois_prop_of_finrank_lem_10 hG hF hW hSub hL hK hB hg2 _ G₀ t y rfl hKc rfl hm IsPolyCoeffNatDegLePred6
          artin_galois_exists_of_submodule_matrix_lem S hS
  have hfin : ((fun O : points_2 F K => value_2 O t) '' Set.univ).Finite := Set.finite_of_encard_le_coe
      h_step_hyp_30842
  have hpos : 0 < finrank F⟮t⟯ K := by
    rw [← hm.natDegree_eq]
    exact hm.natDegree_pos
  have hfd : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have h_step_hyp_26934 : ∀ c : F, {O : points_2 F K | value_2 O t = c}.encard ≤ ((2 * n : ℕ) : ℕ∞) := by
    intro c
    refine ((hV F K).2 t hm.transcendental hfd c).trans ?_
    have : finrank F⟮t⟯ K ≤ n := by
      rw [← hm.natDegree_eq]
      exact IsPolyCoeffNatDegLePred6.1
    exact_mod_cast (by omega : 2 * finrank F⟮t⟯ K ≤ 2 * n)
  have hcover : (Set.univ : Set (points_2 F K)) ⊆ ⋃ c ∈ hfin.toFinset, {O | value_2 O t = c} := by
    intro O _
    exact Set.mem_biUnion (hfin.mem_toFinset.2 ⟨O, trivial, rfl⟩) rfl
  have h_card_hyp_132 : (points_2 F K).encard ≤ ((AbelianHeightsNs314 * (2 * n) : ℕ) : ℕ∞) := by
    have e1 : (points_2 F K).encard = (Set.univ : Set (points_2 F K)).encard := by
      rw [Set.encard_univ]
      rfl
    rw [e1]
    refine (Set.encard_le_encard hcover).trans ((ArtinGaloisNs2654.ncard_le_of_card_lem _ _).trans ?_)
    refine (Finset.sum_le_sum fun c _ => h_step_hyp_26934 c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (hfin.toFinset.card : ℕ∞) ≤ AbelianHeightsNs314 := by
      rw [← Set.Finite.encard_eq_coe_toFinset_card]
      exact h_step_hyp_30842
    push_cast
    gcongr
  refine h_card_hyp_132.trans ?_
  exact_mod_cast (ArtinGaloisNs876.witt_subspace_le_lem_1034 hG (genus F K) (finrank ℚ F)).trans (hG' _)

end Corollaries.Curves
