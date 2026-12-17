module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe49

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892

namespace AuxNs2101

private theorem aux_le_lem_3999 {α β : Type} (f : α → β) {A : Set α} {B : ℕ}
    (h : ∀ P ⊆ A, P.Finite → (f '' P).encard ≤ B) : (f '' A).encard ≤ B := by
  by_contra hlt
  have hk : ((B + 1 : ℕ) : ℕ∞) ≤ (f '' A).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨X, hX, h_step_18364⟩ := Set.exists_subset_encard_eq hk
  have h_step_35875 : X.Finite := Set.finite_of_encard_eq_coe h_step_18364
  obtain ⟨P, h_step_32314, hPf, h_step_43411⟩ := Set.exists_subset_image_finite_and.1 ⟨X, hX, h_step_35875, rfl⟩
  have := h P h_step_32314 hPf
  rw [← h_step_43411, h_step_18364] at this
  norm_cast at this
  omega

private theorem aux_le_lem_9836 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : x ≤ G x := by
  have := aux_le_lem_9836 hG x
  nlinarith

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤
    b') :
    G^[i] b ≤ G^[j] b' := by
  refine ((hG.1.iterate i) hb).trans ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => aux_sym_5016 hG x) m _

private theorem aux_le_lem_11 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij :
    i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (aux_le_lem_5421 hG hij le_rfl)

private theorem aux_le_lem_9459 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := aux_le_lem_9836 hG (G^[i] b)
  nlinarith

private theorem aux_le_lem_5201 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := aux_le_lem_9836 hG (G^[i] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem aux_le_lem_1331 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem aux_le_lem_5717 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x : ℕ} (b : ℕ) (hx : x ≤ 4) : x ≤ G^[1]
    b := by
  have := aux_le_lem_9836 hG b
  have h4 : 2 ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [Function.iterate_one]
  omega

private theorem aux_le_lem_8759 {a e c κ h σ m w u E₁ p : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hm0 : 0 ≤ m) (hw : 4 * (a + 2) * a * w ≤ 1 + h + σ)
    (hm : m ≤ w + e) (hκ : 4 * (a + 2) ^ 2 ≤ κ) (hu : u * κ = a * (1 + h + m) + h) (hE : E₁ = u + a
        * m + c)
    (aux_sym_2202 : σ ≤ a * h + E₁) (aux_sym_3024 : h ≤ p + 1) (hp : p ≤ E₁) :
    h + σ ≤ 1 + 2 * (a * e + (a + 2) * (a * e + c) + a + 1) := by
  have h_step_18868 : 0 < κ := by nlinarith
  have haw : a * w ≤ 1 + h + σ := by nlinarith
  have hH : a * (1 + h + m) + h ≤ (a + 2) * (1 + h + σ) + a * e := by
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have hu0 : 0 ≤ u := by
    by_contra hneg
    have : u * κ < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) h_step_18868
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
  have h_step_23612 : (a + 2) * (a * w) ≤ (1 + h + σ) / 4 := by nlinarith
  have h_step_42058 : (a + 2) * E₁ ≤ (a + 2) * u + (a + 2) * (a * w) + (a + 2) * (a * e + c) := by
    rw [hE]
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have aux_sym_10106 : (a + 1) * h ≤ (a + 1) * (E₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by
      linarith)
  nlinarith


private def aux_decl_798 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (aux_decl_521 g)

private def auxDef_971 (G : ℕ → ℕ) (g : ℕ) : ℕ := 4 * (aux_decl_798 G g + 2) ^ 2

private def auxDef_4902 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (aux_decl_521 g + auxDef_971 G g + k) + 4 * (aux_decl_798 G g + 2) * aux_decl_798 G g * G k

private def auxDef_3825 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  1 + 2 * (aux_decl_798 G g * G (auxDef_4902 G g k) +
    (aux_decl_798 G g + 2) * (aux_decl_798 G g * G (auxDef_4902 G g k) + G (aux_decl_521 g + auxDef_971 G
        g)) +
      aux_decl_798 G g + 1)

private def aux_sym_4085 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  aux_decl_798 G g * (1 + G k) * (1 + auxDef_3825 G g k) + aux_decl_798 G g * G (auxDef_4902 G g k)

private def auxDef_2935 (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (aux_decl_521 g) + (G (aux_decl_521 g + G (auxDef_4902 G g k)) +
    (G (aux_decl_521 g + auxDef_971 G g + G (auxDef_4902 G g k)) + G (k + aux_sym_4085 G g k)))

private theorem aux_le_lem_228 {a c γ X : ℝ} (hγ : 0 < γ) (hX : 0 ≤ X) (h : 4 * (a + 2) * a * c ≤
    γ) :
    4 * (a + 2) * a * (c * X / γ) ≤ X := by
  rw [mul_div_assoc', div_le_iff₀ hγ]
  nlinarith [mul_le_mul_of_nonneg_right h hX]

private theorem aux_le_lem_5838 {L c X γ e : ℝ} (hγ : 0 < γ) (h_step_31711 : 0 ≤ c * X) (he : 0 ≤ e)
    (hL : L ≤ c * X) : max 0 (L / γ + e) ≤ c * X / γ + e :=
  max_le (by positivity) (by linarith [div_le_div_of_nonneg_right hL hγ.le])

private theorem aux_le_lem_9028 {a c e h σ m M : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (hm : m ≤ c * (1 + h + σ) + e) (hM : h + σ ≤ M) : a * (1 + h + m) ≤ a * (1 + c) * (1 + M) + a *
        e := by
  have e0 : c * (1 + h + σ) ≤ c * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hc
  have e1 : 1 + h + m ≤ (1 + c) * (1 + M) + e := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e1 ha]

private theorem aux_le_lem_8550 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hW : intermediateFieldNumberFieldFinrankDef_5 G) (hK : numberFieldPolyFinrankDef_2 G)
    (hB : auxDef_8823 G) {g : ℕ} (hg : 2 ≤ g) {E K₀ : Type} [Field E] [NumberField E] [Field K₀]
    [Algebra E K₀] (G₁ : E[X][X]) (t₀ y₀ : K₀) (hK₀ : AuxNs699 E K₀) (hg₀ : aux_sym_2928 E K₀ = g)
    (hm₀ : AuxNs6188 G₁ t₀ y₀) (aux_sym_8921 : auxDef_682 G₁ (aux_decl_521 g)) {σ : ℝ} (hσ : 0 ≤ σ)
    (h_step_36174 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + aux_decl_136 G₁ + σ))
    (aux_sym_2099 : ∀ (P : E[X][X]) (t' y' : K₀), AuxNs6188 P t' y' → auxDef_682 P (aux_decl_521 g) →
      aux_decl_136 G₁ ≤ aux_decl_136 P + 1) :
    ((fun O => aux_sym_42 O t₀) '' {O : aux_decl_252 E K₀ | σ ≤ ht (aux_sym_42 O t₀) + ht (aux_sym_42 O y₀) ∧
      ht (aux_sym_42 O t₀) + ht (aux_sym_42 O y₀) ≤ G (aux_decl_521 g) * (1 + aux_decl_136 G₁ +
        max 0 (Real.log |(discr E : ℝ)| / ((auxDef_4902 G g (finrank ℚ E) : ℝ) + 1) +
          G (auxDef_4902 G g (finrank ℚ E))))}).encard ≤
      ((G (aux_decl_521 g + auxDef_971 G g + G (auxDef_4902 G g (finrank ℚ E))) +
        G (finrank ℚ E + aux_sym_4085 G g (finrank ℚ E)) : ℕ) : ℕ∞) := by
  set n := aux_decl_521 g with hn
  set k := finrank ℚ E with hk
  set a := G n with ha
  set c := G k with hc
  set k' := auxDef_971 G g with hk'
  set g' := auxDef_4902 G g k with hg'
  set e := G g' with he
  set aux_sym_2312 := G (n + k') with h_step_26581
  set h := aux_decl_136 G₁ with h_step_41166
  have h0 : 0 ≤ h := AuxNs5774.aux_sym_5700 G₁
  have h_step_34892 : n + k' + k ≤ g' := (aux_sym_5016 hG _).trans (Nat.le_add_right _ _)
  have h_step_5822 : k ≤ g' := by omega
  have h_step_21421 : aux_sym_2312 ≤ g' := (hG.1 (by omega : n + k' ≤ n + k' + k)).trans (Nat.le_add_right _ _)
  have hgg : 4 * (a + 2) * a * c ≤ g' := Nat.le_add_left _ _
  set L := Real.log |(discr E : ℝ)| with h_step_47527
  set m := max 0 (L / ((g' : ℝ) + 1) + (e : ℝ)) with h_step_20199
  have hm0 : 0 ≤ m := le_max_left _ _
  set Λ₀ := (a : ℝ) * (1 + h + m) with h_step_46987
  set Small := {O : aux_decl_252 E K₀ | σ ≤ ht (aux_sym_42 O t₀) + ht (aux_sym_42 O y₀) ∧
    ht (aux_sym_42 O t₀) + ht (aux_sym_42 O y₀) ≤ Λ₀} with h_step_11312
  by_cases hN : ((G (n + k' + e)) : ℕ∞) < Small.encard
  · have h_step_24673 : 0 ≤ Λ₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    set H := Λ₀ + h with hH
    set E₁ := H / ((k' : ℝ) + 1) + (a : ℝ) * m + (aux_sym_2312 : ℝ) with h_step_20940
    obtain ⟨⟨P', t', y', h_step_48261, h_step_53420, h_step_51688⟩, O, h_step_50906, hO⟩ := hK G (fun g d => d ≤ g)
      (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀ n k' g' H E₁ Small hK₀ (by rw [hg₀]; exact
          hg) hm₀ aux_sym_8921
      (by linarith) (fun O hO => by linarith [hO.2, AuxNs5774.aux_sym_6339 (aux_sym_42 O y₀)]) h_step_21421
          h_step_5822 hN le_rfl
    rw [hg₀] at h_step_53420
    have h_step_48220 := aux_sym_2099 P' t' y' h_step_48261 h_step_53420
    have hX : 0 ≤ 1 + h + σ := by linarith
    have hγ : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hgg' : 4 * ((a : ℝ) + 2) * a * c ≤ (g' : ℝ) + 1 := by
      have : ((4 * (a + 2) * a * c : ℕ) : ℝ) ≤ g' := by exact_mod_cast hgg
      push_cast at this
      linarith
    have h_step_31711 : (0 : ℝ) ≤ c * (1 + h + σ) := mul_nonneg (Nat.cast_nonneg _) hX
    have hw := aux_le_lem_228 hγ hX hgg'
    have hmw : m ≤ c * (1 + h + σ) / ((g' : ℝ) + 1) + e :=
      aux_le_lem_5838 hγ h_step_31711 (Nat.cast_nonneg _) h_step_36174
    have hκ : 4 * ((a : ℝ) + 2) ^ 2 ≤ (k' : ℝ) + 1 := by
      have : (k' : ℝ) = 4 * ((a : ℝ) + 2) ^ 2 := by simp [hk', auxDef_971, aux_decl_798, ha, hn]
      linarith
    have hu : H / ((k' : ℝ) + 1) * ((k' : ℝ) + 1) = a * (1 + h + m) + h :=
      div_mul_cancel₀ _ (by positivity)
    have hsum := aux_le_lem_8759 (e := (e : ℝ)) (c := (aux_sym_2312 : ℝ)) (Nat.cast_nonneg a) (Nat.cast_nonneg
        e)
      h0 hσ hm0 hw hmw hκ hu rfl (by linarith [h_step_50906.1]) h_step_48220 h_step_51688
    have hM : h + σ ≤ auxDef_3825 G g k := by
      have : (auxDef_3825 G g k : ℝ) = 1 + 2 * (a * e + (a + 2) * (a * e + aux_sym_2312) + a + 1) := by
        simp [auxDef_3825, aux_decl_798, ha, he, h_step_26581, hk', hg', hn]
      linarith
    have hm' : m ≤ c * (1 + h + σ) + e := by
      have : c * (1 + h + σ) / ((g' : ℝ) + 1) ≤ c * (1 + h + σ) :=
        div_le_self h_step_31711 (by linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')])
      linarith
    have hΛ : Λ₀ ≤ aux_sym_4085 G g k := by
      have aux_sym_6589 : (aux_sym_4085 G g k : ℝ) = a * (1 + c) * (1 + auxDef_3825 G g k) + a * e := by
        simp [aux_sym_4085, aux_decl_798, ha, hc, he, hg', hn]
      rw [aux_sym_6589]
      exact aux_le_lem_9028 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hσ hm' hM
    have hsub : (fun O => aux_sym_42 O t₀) '' Small ⊆ {x : E | ht x ≤ (aux_sym_4085 G g k : ℕ)} := by
      rintro _ ⟨O, hO, rfl⟩
      change ht (aux_sym_42 O t₀) ≤ _
      linarith [hO.2, AuxNs5774.aux_sym_6339 (aux_sym_42 O y₀)]
    refine (Set.encard_le_encard hsub).trans (((hW E).2 _).trans ?_)
    exact_mod_cast Nat.le_add_left _ _
  · refine (Set.encard_image_le _ _).trans ((not_lt.mp hN).trans ?_)
    exact_mod_cast Nat.le_add_right _ _

private theorem finrank_le_of_number_field_poly_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hF : AuxNs4628) (hW :
    intermediateFieldNumberFieldFinrankDef_5 G)
    (hSub : numberFieldAlgHomDef_21 G) (hL : numberFieldPolyFinrankDef_33 G) (hK : numberFieldPolyFinrankDef_2 G) (hB : auxDef_8823 G) {g : ℕ}
        (hg : 2 ≤ g)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K) (T :
        Set F) (σ : ℝ)
    (Q : Set (aux_decl_252 F K)) (hKc : AuxNs699 F K) (h_step_16155 : aux_sym_2928 F K = g) (hm : AuxNs6188 G₀ t y)
    (hd : auxDef_682 G₀ (aux_decl_521 g))
    (aux_sym_2099 : ∀ (P : F[X][X]) (t' y' : K), AuxNs6188 P t' y' → auxDef_682 P (aux_decl_521 g) →
      aux_decl_136 G₀ ≤ aux_decl_136 P + 1)
    (hσ : 0 ≤ σ) (hT : ∀ x ∈ T, ht x ≤ aux_decl_136 G₀ + σ) (h_step_36023 : ∀ i j, (G₀.coeff i).coeff j ∈ adjoin
        ℚ T)
    (hQ : ∀ O ∈ Q, aux_sym_42 O t ∈ adjoin ℚ T ∧ aux_sym_42 O y ∈ adjoin ℚ T ∧ σ ≤ ht (aux_sym_42 O t) + ht (aux_sym_42
        O y)) :
    ((fun O => aux_sym_42 O t) '' Q).encard ≤ auxDef_2935 G g (finrank ℚ (adjoin ℚ T)) := by
  set E := adjoin ℚ T
  set f : E →+* F := algebraMap E F with hf
  have h3 : ∀ x : E, ht (f x) = ht x := hF.2.2 E F f
  obtain ⟨G₁, hG₁⟩ := AuxNs5774.aux_eq_lem_5312 E G₀ h_step_36023
  have aux_sym_3024 : AuxNs6188 (G₁.map (mapRingHom (algebraMap E F))) t y := by rw [hG₁]; exact hm
  have aux_sym_8921 : auxDef_682 G₁ (aux_decl_521 g) := 
    (AuxNs5774.iff_of_poly_ring_hom_lem f G₁ _).1 (by rw [hG₁]; exact hd)
  have hh₁ : aux_decl_136 G₁ = aux_decl_136 G₀ := by rw [← hG₁, AuxNs5774.eq_of_number_field_ring_hom_lem_2 f h3]
  obtain ⟨K₀, _, _, t₀, y₀, B, hK₀, hm₀, hgen, hBc, h_step_21725, h_step_31441⟩ :=
    hSub E F K G₁ t y (aux_decl_521 g) hKc aux_sym_8921 aux_sym_3024
  have hg₀ : aux_sym_2928 E K₀ = g := hgen.trans h_step_16155
  have h2 : 2 ≤ aux_sym_2928 E K₀ := by rw [hg₀]; exact hg
  have h_step_36174 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + aux_decl_136 G₁ + σ) := by
    have := (hW E).1 (((↑) : E → F) ⁻¹' T) (aux_decl_136 G₀ + σ) (AuxNs5774.aux_eq_lem_2756
        T)
      (by linarith [AuxNs5774.aux_sym_5700 G₀]) fun x hx => by rw [← h3 x]; exact hT _ hx
    rw [hh₁]
    linarith
  have h_step_39457 : ∀ (P : E[X][X]) (t' y' : K₀), AuxNs6188 P t' y' → auxDef_682 P (aux_decl_521 g) →
      aux_decl_136 G₁ ≤ aux_decl_136 P + 1 := by
    intro P t' y' hP h_step_28935
    obtain ⟨t'', y'', h_step_15273⟩ := h_step_21725 P t' y' hP
    have := aux_sym_2099 _ t'' y'' h_step_15273 ((AuxNs5774.iff_of_poly_ring_hom_lem f P _).2 h_step_28935)
    rwa [AuxNs5774.eq_of_number_field_ring_hom_lem_2 f h3, ← hh₁] at this
  have h_step_34892 : aux_decl_521 g + auxDef_971 G g + finrank ℚ E ≤ auxDef_4902 G g (finrank ℚ E) :=
    (aux_sym_5016 hG _).trans (Nat.le_add_right _ _)
  have h_step_49339 : G (aux_decl_521 g) ≤ auxDef_4902 G g (finrank ℚ E) :=
    (hG.1 (by omega)).trans (Nat.le_add_right _ _)
  have h_step_41736 := aux_le_lem_8550 hG hW hK hB hg G₁ t₀ y₀ hK₀ hg₀ hm₀ aux_sym_8921 hσ h_step_36174 h_step_39457
  have h_step_37040 := hL G (fun g d => d ≤ g) (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀
      (aux_decl_521 g)
    (auxDef_4902 G g (finrank ℚ E)) hK₀ h2 hm₀ aux_sym_8921 h_step_49339 (show finrank ℚ E ≤ _ by omega)
  set Λ₀ : ℝ := G (aux_decl_521 g) * (1 + aux_decl_136 G₁ +
    max 0 (Real.log |(discr E : ℝ)| / ((auxDef_4902 G g (finrank ℚ E) : ℝ) + 1) +
      G (auxDef_4902 G g (finrank ℚ E)))) with h_step_46987
  set s : aux_decl_252 E K₀ → ℝ := fun O => ht (aux_sym_42 O t₀) + ht (aux_sym_42 O y₀) with hs
  have hsub : (fun O => aux_sym_42 O t) '' Q ⊆ (fun O => aux_sym_42 O t) '' B ∪
      f '' ((fun O => aux_sym_42 O t₀) '' {O | Λ₀ < s O} ∪
        (fun O => aux_sym_42 O t₀) '' {O | σ ≤ s O ∧ s O ≤ Λ₀}) := by
    rintro _ ⟨O, h_step_29458, rfl⟩
    by_cases h_step_39395 : O ∈ B
    · exact Or.inl ⟨O, h_step_39395, rfl⟩
    · right
      obtain ⟨ht', hy', h_step_11270⟩ := hQ O h_step_29458
      obtain ⟨h_step_47882, e1, e2⟩ := h_step_31441 O h_step_39395 ⟨aux_sym_42 O t, ht'⟩ ⟨aux_sym_42 O y, hy'⟩ rfl rfl
      refine ⟨aux_sym_42 h_step_47882 t₀, ?_, by rw [e1]; rfl⟩
      have h_step_16278 : σ ≤ s h_step_47882 := by
        have aux_sym_7858 : ht (aux_sym_42 h_step_47882 t₀) = ht (aux_sym_42 O t) := by rw [e1, ← h3]; rfl
        have aux_sym_755 : ht (aux_sym_42 h_step_47882 y₀) = ht (aux_sym_42 O y) := by rw [e2, ← h3]; rfl
        change σ ≤ ht (aux_sym_42 h_step_47882 t₀) + ht (aux_sym_42 h_step_47882 y₀)
        rw [aux_sym_7858, aux_sym_755]
        exact h_step_11270
      by_cases hΛ : s h_step_47882 ≤ Λ₀
      · exact Or.inr ⟨h_step_47882, ⟨h_step_16278, hΛ⟩, rfl⟩
      · exact Or.inl ⟨h_step_47882, not_le.mp hΛ, rfl⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
  refine (add_le_add ((Set.encard_image_le _ _).trans hBc)
    ((Set.encard_image_le _ _).trans ((Set.encard_union_le _ _).trans
      (add_le_add ((Set.encard_image_le _ _).trans h_step_37040) h_step_41736)))).trans ?_
  simp only [auxDef_2935]
  push_cast
  exact le_rfl

private theorem finset_sum_le_of_number_field_lem_3 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hF : AuxNs4628) (hW : intermediateFieldNumberFieldFinrankDef_5 G)
    (hSub : numberFieldAlgHomDef_21 G) (hL : numberFieldPolyFinrankDef_33 G) (hK : numberFieldPolyFinrankDef_2 G) (hB : auxDef_8823 G) {g : ℕ}
        (hg : 2 ≤ g)
    (d : ℕ) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
    (h_step_55963 : finrank ℚ F = d) (hKc : AuxNs699 F K) (h_step_16155 : aux_sym_2928 F K = g) (hm : AuxNs6188 G₀ t y)
    (hd : auxDef_682 G₀ (aux_decl_521 g))
    (aux_sym_2099 : ∀ (P : F[X][X]) (t' y' : K), AuxNs6188 P t' y' → auxDef_682 P (aux_decl_521 g) →
      aux_decl_136 G₀ ≤ aux_decl_136 P + 1)
    (S : Set (aux_decl_252 F K)) (hS : S.Finite) :
    ((fun O => aux_sym_42 O t) '' S).encard ≤ ∑ k ∈ Finset.range (d + 1), auxDef_2935 G g k := by
  set s : aux_decl_252 F K → ℝ := fun O => ht (aux_sym_42 O t) + ht (aux_sym_42 O y) with h_step_2211
  have hs0 : ∀ O, 0 ≤ s O := fun O => add_nonneg (AuxNs5774.aux_sym_6339 _)
      (AuxNs5774.aux_sym_6339 _)
  set Z : Set F := {x | ∃ i j, (G₀.coeff i).coeff j = x ∧ x ≠ 0}
  set T : aux_decl_252 F K → Set F :=
    fun O => Z ∪ {x | ∃ O' ∈ S, s O' ≤ s O ∧ (x = aux_sym_42 O' t ∨ x = aux_sym_42 O' y)}
  set Φ : aux_decl_252 F K → IntermediateField ℚ F := fun O => adjoin ℚ (T O)
  have hmono : ∀ O O', s O ≤ s O' → Φ O ≤ Φ O' := fun O O' h_step_1008 =>
    adjoin.mono _ _ _ (Set.union_subset_union_right _ fun _ ⟨r, hr, hrs, hx⟩ => ⟨r, hr, hrs.trans
        h_step_1008, hx⟩)
  have hle : ∀ O, finrank ℚ (Φ O) ≤ d := fun O =>
    (finrank_le_of_le_right le_top).trans_eq (finrank_top'.trans h_step_55963)
  have hcov : (fun O => aux_sym_42 O t) '' S ⊆
      ⋃ k ∈ Finset.range (d + 1), (fun O => aux_sym_42 O t) '' {O ∈ S | finrank ℚ (Φ O) = k} := by
    rintro _ ⟨O, hO, rfl⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle O))) ⟨O, ⟨hO, rfl⟩, rfl⟩
  refine (Set.encard_le_encard hcov).trans ((AuxNs5774.i_union_le_lem _ _).trans ?_)
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  set R := {O ∈ S | finrank ℚ (Φ O) = k}
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, Set.image_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨h_step_47882, h_step_26703, h_step_3824⟩ := Set.exists_min_image R s (hS.subset (Set.sep_subset _ _)) hR
  have hΦ : ∀ O ∈ R, Φ O = Φ h_step_47882 := fun O hO => by
    rcases le_total (s O) (s h_step_47882) with h' | h'
    · exact IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hO.2.trans h_step_26703.2.symm)
    · exact (IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (h_step_26703.2.trans hO.2.symm)).symm
  have hT : ∀ x ∈ T h_step_47882, ht x ≤ aux_decl_136 G₀ + s h_step_47882 := by
    rintro x (⟨i, j, rfl, hx⟩ | ⟨O, hO, h_step_31496, rfl | rfl⟩)
    · linarith [AuxNs5774.coeff_le_lem_3 G₀ hx, hs0 h_step_47882]
    · linarith [AuxNs5774.aux_sym_6339 (aux_sym_42 O y), AuxNs5774.aux_sym_5700 G₀]
    · linarith [AuxNs5774.aux_sym_6339 (aux_sym_42 O t), AuxNs5774.aux_sym_5700 G₀]
  have h_step_36023 : ∀ i j, (G₀.coeff i).coeff j ∈ Φ h_step_47882 := fun i j => by
    by_cases hx : (G₀.coeff i).coeff j = 0
    · rw [hx]
      exact zero_mem _
    · exact subset_adjoin ℚ _ (Or.inl ⟨i, j, rfl, hx⟩)
  have hmem : ∀ O ∈ R, aux_sym_42 O t ∈ Φ h_step_47882 ∧ aux_sym_42 O y ∈ Φ h_step_47882 := fun O hO => by
    rw [← hΦ O hO]
    exact ⟨subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inl rfl⟩),
      subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inr rfl⟩)⟩
  have := finrank_le_of_number_field_poly_lem hG hF hW hSub hL hK hB hg G₀ t y (T h_step_47882) (s h_step_47882) R hKc h_step_16155 hm hd
      aux_sym_2099
    (hs0 h_step_47882) hT h_step_36023 fun O hO => ⟨(hmem O hO).1, (hmem O hO).2, h_step_3824 O hO⟩
  rwa [show finrank ℚ (adjoin ℚ (T h_step_47882)) = k from h_step_26703.2] at this

private theorem aux_le_lem_9420 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g k b : ℕ} (hgb : g ≤ b) (aux_sym_8713 : k ≤ b) :
    auxDef_2935 G g k ≤ G^[28] b := by
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => aux_le_lem_11 hG
      hx hij
  have hg0 : g ≤ G^[0] b := hgb
  have aux_sym_6142 : k ≤ G^[0] b := aux_sym_8713
  have h4 : 4 ≤ G^[1] b := aux_le_lem_5717 hG b le_rfl
  have h1 : 1 ≤ G^[1] b := aux_le_lem_5717 hG b (by norm_num)
  have h2 : 2 ≤ G^[1] b := aux_le_lem_5717 hG b (by norm_num)
  have hgg : g * g ≤ G^[1] b := aux_le_lem_5201 hG hg0 hg0
  have h_step_34275 : g * g * g ≤ G^[2] b := aux_le_lem_5201 hG hgg (up hg0 (by norm_num))
  have h_step_17156 : 4 * 4 ≤ G^[2] b := aux_le_lem_5201 hG h4 h4
  have hn : aux_decl_521 g ≤ G^[3] b := by
    have := aux_le_lem_5201 hG h_step_17156 h_step_34275
    calc aux_decl_521 g = 12 * (g * g * g) := by simp only [aux_decl_521]; ring
      _ ≤ 4 * 4 * (g * g * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := this
  have ha : G (aux_decl_521 g) ≤ G^[4] b := aux_le_lem_1331 hG hn
  have hc : G k ≤ G^[1] b := aux_le_lem_1331 hG aux_sym_6142
  have aux_sym_2090 : G (aux_decl_521 g) + 2 ≤ G^[5] b := aux_le_lem_9459 hG ha (up h2 (by norm_num))
  have hsq : (G (aux_decl_521 g) + 2) ^ 2 ≤ G^[6] b := by
    rw [pow_two]
    exact aux_le_lem_5201 hG aux_sym_2090 aux_sym_2090
  have hk' : auxDef_971 G g ≤ G^[7] b := aux_le_lem_5201 hG (up h4 (by norm_num)) hsq
  have h_step_10645 : aux_decl_521 g + auxDef_971 G g ≤ G^[8] b := aux_le_lem_9459 hG (up hn (by norm_num)) hk'
  have h_step_28016 : aux_decl_521 g + auxDef_971 G g + k ≤ G^[9] b := aux_le_lem_9459 hG h_step_10645 (up aux_sym_6142 (by
      norm_num))
  have h_step_24319 : 4 * (G (aux_decl_521 g) + 2) ≤ G^[6] b := aux_le_lem_5201 hG (up h4 (by norm_num)) aux_sym_2090
  have h_step_3665 : 4 * (G (aux_decl_521 g) + 2) * G (aux_decl_521 g) ≤ G^[7] b :=
    aux_le_lem_5201 hG h_step_24319 (up ha (by norm_num))
  have h_step_25977 : 4 * (G (aux_decl_521 g) + 2) * G (aux_decl_521 g) * G k ≤ G^[8] b :=
    aux_le_lem_5201 hG h_step_3665 (up hc (by norm_num))
  have hg' : auxDef_4902 G g k ≤ G^[11] b :=
    aux_le_lem_9459 hG (up (aux_le_lem_1331 hG h_step_28016) (by norm_num)) (up h_step_25977 (by norm_num))
  have he : G (auxDef_4902 G g k) ≤ G^[12] b := aux_le_lem_1331 hG hg'
  have h_step_37040 : G (aux_decl_521 g + G (auxDef_4902 G g k)) ≤ G^[14] b :=
    aux_le_lem_1331 hG (aux_le_lem_9459 hG (up hn (by norm_num)) he)
  have h_step_2030 : G (aux_decl_521 g + auxDef_971 G g + G (auxDef_4902 G g k)) ≤ G^[14] b :=
    aux_le_lem_1331 hG (aux_le_lem_9459 hG (up h_step_10645 (by norm_num)) he)
  have hKc : G (aux_decl_521 g + auxDef_971 G g) ≤ G^[9] b := aux_le_lem_1331 hG h_step_10645
  have hae : G (aux_decl_521 g) * G (auxDef_4902 G g k) ≤ G^[13] b := aux_le_lem_5201 hG (up ha (by
      norm_num)) he
  have hs1 : G (aux_decl_521 g) * G (auxDef_4902 G g k) + G (aux_decl_521 g + auxDef_971 G g) ≤ G^[14]
      b :=
    aux_le_lem_9459 hG hae (up hKc (by norm_num))
  have aux_sym_4074 : (G (aux_decl_521 g) + 2) *
      (G (aux_decl_521 g) * G (auxDef_4902 G g k) + G (aux_decl_521 g + auxDef_971 G g)) ≤ G^[15] b :=
    aux_le_lem_5201 hG (up aux_sym_2090 (by norm_num)) hs1
  have h_step_49251 := aux_le_lem_9459 hG (up hae (by norm_num)) aux_sym_4074
  have h_step_6837 := aux_le_lem_9459 hG h_step_49251 (up ha (by norm_num))
  have h_step_39230 := aux_le_lem_9459 hG h_step_6837 (up h1 (by norm_num))
  have h_step_52984 := aux_le_lem_5201 hG (up h2 (by norm_num)) h_step_39230
  have hM : auxDef_3825 G g k ≤ G^[20] b := aux_le_lem_9459 hG (up h1 (by norm_num)) h_step_52984
  have hc1 : 1 + G k ≤ G^[5] b := aux_le_lem_9459 hG (up h1 (by norm_num)) (up hc (by norm_num))
  have hac : G (aux_decl_521 g) * (1 + G k) ≤ G^[6] b := aux_le_lem_5201 hG (up ha (by norm_num)) hc1
  have hM1 : 1 + auxDef_3825 G g k ≤ G^[21] b := aux_le_lem_9459 hG (up h1 (by norm_num)) hM
  have h_step_25122 := aux_le_lem_5201 hG (up hac (by norm_num)) hM1
  have hΛ : aux_sym_4085 G g k ≤ G^[23] b := aux_le_lem_9459 hG h_step_25122 (up hae (by norm_num))
  have h_step_25358 : G (k + aux_sym_4085 G g k) ≤ G^[25] b :=
    aux_le_lem_1331 hG (aux_le_lem_9459 hG (up aux_sym_6142 (by norm_num)) hΛ)
  have aux_sym_7635 := aux_le_lem_9459 hG (up h_step_2030 (by norm_num)) h_step_25358
  have aux_sym_4725 := aux_le_lem_9459 hG (up h_step_37040 (by norm_num)) aux_sym_7635
  exact aux_le_lem_9459 hG (up ha (by norm_num)) aux_sym_4725

private theorem aux_le_lem_8173 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), auxDef_2935 G g k) * (2 * aux_decl_521 g) ≤ G^[99] (g + d) := by
  set b := g + d
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => aux_le_lem_11 hG
      hx hij
  have hsum : ∑ k ∈ Finset.range (d + 1), auxDef_2935 G g k ≤ (d + 1) * G^[28] b := by
    calc ∑ k ∈ Finset.range (d + 1), auxDef_2935 G g k ≤ ∑ _k ∈ Finset.range (d + 1), G^[28] b :=
          Finset.sum_le_sum fun k hk => aux_le_lem_9420 hG (by omega)
            (by have := Finset.mem_range.1 hk; omega)
      _ = (d + 1) * G^[28] b := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have aux_sym_1538 : d + 1 ≤ G^[2] b := aux_le_lem_9459 hG (up (show d ≤ G^[0] b by simp [b]) (by norm_num))
    (aux_le_lem_5717 hG b (by norm_num))
  have hs := aux_le_lem_5201 hG (up aux_sym_1538 (by norm_num)) (le_refl (G^[28] b))
  have hg0 : g ≤ G^[0] b := by simp [b]
  have hgg : g * g ≤ G^[1] b := aux_le_lem_5201 hG hg0 hg0
  have h_step_34275 : g * g * g ≤ G^[2] b := aux_le_lem_5201 hG hgg (up hg0 (by norm_num))
  have h4 : 4 ≤ G^[1] b := aux_le_lem_5717 hG b le_rfl
  have h_step_17156 : 4 * 4 ≤ G^[2] b := aux_le_lem_5201 hG h4 h4
  have h2 : 2 ≤ G^[1] b := aux_le_lem_5717 hG b (by norm_num)
  have h2n : 2 * aux_decl_521 g ≤ G^[4] b := by
    have h_step_28381 := aux_le_lem_5201 hG h_step_17156 h_step_34275
    have := aux_le_lem_5201 hG (up h2 (by norm_num)) h_step_28381
    calc 2 * aux_decl_521 g = 2 * (12 * (g * g * g)) := by simp only [aux_decl_521]; ring
      _ ≤ 2 * (4 * 4 * (g * g * g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
      _ ≤ _ := this
  have aux_sym_8200 := aux_le_lem_5201 hG (hsum.trans hs) (up h2n (by norm_num))
  exact up aux_sym_8200 (by norm_num)

end AuxNs2101

theorem aux_lem_4154 : AuxNs2101 := by
  intro hV hM hF G G' hGG' hW hSub hL hK hB F _ _ K _ _ hKc hg2
  obtain ⟨hG, hG'⟩ := hGG'
  obtain ⟨G₀, t, y, hm, aux_sym_8921, aux_sym_2099⟩ := AuxNs5774.poly_le_of_number_field_lem_2 hM hKc rfl hg2
  set n := aux_decl_521 (aux_sym_2928 F K) with hn
  set aux_sym_5701 := ∑ k ∈ Finset.range (finrank ℚ F + 1), AuxNs2101.auxDef_2935 G (aux_sym_2928 F K) k
      with h_step_14542
  have h_step_27226 : ((fun O : aux_decl_252 F K => aux_sym_42 O t) '' Set.univ).encard ≤ aux_sym_5701 :=
    AuxNs2101.aux_le_lem_3999 _ fun S _ hS =>
      AuxNs2101.finset_sum_le_of_number_field_lem_3 hG hF hW hSub hL hK hB hg2 _ G₀ t y rfl hKc rfl hm aux_sym_8921
          aux_sym_2099 S hS
  have hfin : ((fun O : aux_decl_252 F K => aux_sym_42 O t) '' Set.univ).Finite := Set.finite_of_encard_le_coe
      h_step_27226
  have hpos : 0 < finrank F⟮t⟯ K := by
    rw [← hm.natDegree_eq]
    exact hm.natDegree_pos
  have hfd : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have h_step_23817 : ∀ c : F, {O : aux_decl_252 F K | aux_sym_42 O t = c}.encard ≤ ((2 * n : ℕ) : ℕ∞) := by
    intro c
    refine ((hV F K).2 t hm.transcendental hfd c).trans ?_
    have : finrank F⟮t⟯ K ≤ n := by
      rw [← hm.natDegree_eq]
      exact aux_sym_8921.1
    exact_mod_cast (by omega : 2 * finrank F⟮t⟯ K ≤ 2 * n)
  have hcover : (Set.univ : Set (aux_decl_252 F K)) ⊆ ⋃ c ∈ hfin.toFinset, {O | aux_sym_42 O t = c} := by
    intro O _
    exact Set.mem_biUnion (hfin.mem_toFinset.2 ⟨O, trivial, rfl⟩) rfl
  have h_step_40890 : (aux_decl_252 F K).encard ≤ ((aux_sym_5701 * (2 * n) : ℕ) : ℕ∞) := by
    have e1 : (aux_decl_252 F K).encard = (Set.univ : Set (aux_decl_252 F K)).encard := by
      rw [Set.encard_univ]
      rfl
    rw [e1]
    refine (Set.encard_le_encard hcover).trans ((AuxNs5774.i_union_le_lem _ _).trans ?_)
    refine (Finset.sum_le_sum fun c _ => h_step_23817 c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (hfin.toFinset.card : ℕ∞) ≤ aux_sym_5701 := by
      rw [← Set.Finite.encard_eq_coe_toFinset_card]
      exact h_step_27226
    push_cast
    gcongr
  refine h_step_40890.trans ?_
  exact_mod_cast (AuxNs2101.aux_le_lem_8173 hG (aux_sym_2928 F K) (finrank ℚ F)).trans (hG' _)

end AuxNs3019.AuxNs6255
