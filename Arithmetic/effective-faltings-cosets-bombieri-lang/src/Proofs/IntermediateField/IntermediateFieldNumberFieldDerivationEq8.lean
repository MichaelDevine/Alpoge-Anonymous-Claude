module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_4157 NumberField Height MvPolynomial Module
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F]

private theorem aux_sym_6400 (z : AuxStruct13 K F) {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  unfold AuxStruct13.val; simp [h]

private theorem aux_sym_290 (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem _)]; exact map_zero z.φ

private theorem aux_lem_319 (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem _)]; exact map_one z.φ

private theorem aux_lem_253 (z : AuxStruct13 K F) {x : K} (hx : x ≠ 0) (h : x ∈ z.A) (h' : x⁻¹ ∈ z.A) :
    z.val x ≠ 0 := by
  have key : z.φ ⟨x, h⟩ * z.φ ⟨x⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hx)
  rw [aux_sym_6400 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

section Bounds
variable {G G' : ℕ → ℕ}

private theorem aux_le_lem_9836 (hG : aux_sym_8606 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem aux_sym_5016 (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  nlinarith [aux_le_lem_9836 hG b]

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (aux_sym_5016 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem aux_le_lem_6721 (hL : Lift G G') {k b b' : ℕ} (hk : k ≤ 99) (hb : b ≤ b') :
    G^[k] b ≤ G' b' :=
  (aux_le_lem_5421 hL.1 hk hb).trans (hL.2 b')

private theorem aux_le_lem_5683 (hG : aux_sym_8606 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ 6 * x ≤ G^[i + 1] b := by
  have h := aux_le_lem_9836 hG (G^[i] b)
  have hxy := Nat.mul_le_mul hx hy
  rw [Function.iterate_succ_apply']
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end Bounds

section AuxNs6858

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, he⟩

private theorem aux_lem_20031 {g g' : ℕ} {X : AuxStruct16} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : AuxNs302 g X y c w) :
    AuxNs302 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => aux_sym_10705 h (hS.size.1 j),
    fun l => aux_sym_10705 h (hS.size.2.1 l), fun i => aux_sym_10705 h (hS.size.2.2 i)⟩

private theorem of_finset_lem_12 {g : ℕ} {τ K : Type} [Field K] {y : τ → K} {S S' : Finset K}
    (h : AuxNs1384 g y S) (hS : S' ⊆ S) : AuxNs1384 g y S' :=
  ⟨(Finset.card_le_card hS).trans h.1, fun x hx => h.2 x (hS hx)⟩

private abbrev auxDef_4941 (X : AuxStruct16) {τ : Type} [Fintype τ] (y : τ → X.K)
    (h : AlgebraicIndependent ℚ y) : AuxNs1828 where
  K := X.K
  τ := τ
  y := y
  indep := h

end AuxNs6858

private theorem aux_ne_zero_lem_170 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] {d : ι → Derivation ℚ K K} {u : ι → K} (h : aux_sym_7846 d u ≠ 0) (i : ι) :
    u i ≠ 0 := by
  intro hi
  apply h
  unfold aux_sym_7846
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private theorem aux_lem_22205 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ}
    {t : σ → F} (h : e ≤ e') (hr : mvpolyDef_257 e r t) : mvpolyDef_257 e' r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := hr
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem log_le_lem_509 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht; positivity

private abbrev ringHomDef_176 (X : AuxStruct16) {K₀ B : Type} [Field K₀] (ι : K₀ →+* X.K) {n : ℕ}
    (u : B → Fin n → K₀) : Type :=
  {p : B × (Fin X.s → Fin n) // aux_sym_7846 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}

section Arithmetic

private theorem aux_le_lem_4576 {Λ J K t s n g : ℝ} (h_step_51039 : Λ ≤ J) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hn : n ≤ g)
    (aux_sym_5952 : 0 ≤ J) (ht : t ≤ K * (1 + s)) (hs : Λ * s ≤ n * J) : Λ * t ≤ K * (1 + g) * J := by
  have h1 := mul_le_mul_of_nonneg_left ht hΛ
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add h_step_51039 (hs.trans (mul_le_mul_of_nonneg_right hn aux_sym_5952))) hK
  linarith

private theorem aux_le_lem_9965 {Λ J N K s m : ℝ} (h_step_51039 : Λ ≤ J) (hN : 0 ≤ N) (h_step_24797 : 0 ≤ K * J)
    (hm : m ≤ N) (hs : Λ * s ≤ m * (K * J)) : Λ * (N + s) ≤ (N + N * K) * J := by
  have h1 := mul_le_mul_of_nonneg_right hm h_step_24797
  have h2 := mul_le_mul_of_nonneg_right h_step_51039 hN
  linarith

private theorem aux_le_lem_1440 {Λ J M A k : ℝ} (hΛ : 0 < Λ) (hk : 0 ≤ k) (aux_sym_5952 : 0 ≤ J)
    (hM : k * M ≤ Λ) (hA : Λ * A ≤ M * J) : k * A ≤ J := by
  refine le_of_mul_le_mul_left ?_ hΛ
  have h1 := mul_le_mul_of_nonneg_left hA hk
  have h2 := mul_le_mul_of_nonneg_right hM aux_sym_5952
  linarith

private theorem aux_le_lem_6991 {d J k S S' A : ℝ} (hd : 0 < d) (hk : 0 < k) (h : d * J ≤ k * S)
    (h' : S ≤ S' + d * A) (hA : 2 * k * A ≤ J) : 1 / (2 * k) * d * J ≤ S' := by
  rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left h' hk.le
  have h2 := mul_le_mul_of_nonneg_left hA hd.le
  linarith

private theorem aux_le_lem_5074 {t K s₁ s₂ a b g J : ℝ} (hK : 0 ≤ K) (aux_sym_5952 : 1 ≤ J)
    (ht : t ≤ K * (1 + (s₁ + s₂))) (h₁ : s₁ ≤ a * J) (h₂ : s₂ ≤ b * J) (hab : a + b ≤ g) :
    t ≤ K * (g + 1) * J := by
  have h3 := mul_le_mul_of_nonneg_right hab (by linarith : (0 : ℝ) ≤ J)
  have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 + (s₁ + s₂) ≤ (g + 1) * J) hK
  linarith

end Arithmetic

private theorem number_field_finrank_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (gate : numberFieldFinrankFinsetDef_12 G) (g : ℕ) (X : AuxStruct16)
    {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K)
    (hS : AuxNs302 g X y c w) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g)
    (hξ : ∀ β i, aux_sym_9536 g y (ξ β i)) (hj : ∀ β, aux_sym_7846 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, AuxNs1384 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : AuxStruct13 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
          G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
          (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b, δ * finrank ℚ F * J ≤
            aux_sym_5267 (fun β => z.val (aux_sym_7846 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          mvpolyDef_257 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ aux_sym_5952 _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (aux_sym_7846 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [aux_sym_7846, Matrix.det_isEmpty, aux_lem_319]
    rw [h1] at hle
    have h0 : aux_sym_5267 (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by
      simp [aux_sym_5267]
    have aux_sym_6035 : 0 < δ := by
      by_contra h; push Not at h; nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have aux_sym_4939 : (1 : ℝ) ≤ G g₂ := by exact_mod_cast (by nlinarith [aux_le_lem_9836 hG g₂] : 1 ≤ G g₂)
    have hJ1 : 1 ≤ J := by nlinarith [log_le_lem_509 F]
    rw [h0] at hle
    exact absurd hle (not_le.mpr (by positivity))
  · exact gate g X τ γ ι y c w hS hs B ξ hB hξ hj

theorem aux_lem_23589 : auxDef_8337 := by
  intro compare G G' hL aux_sym_8186 aux_sym_1762 contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n aux_sym_1508
    T₀ hT B _ u hnB hu h_step_4656
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have hg0 : g ≤ G g := aux_sym_5016 hG g
  obtain ⟨ψ, Sc, h_step_43183, h_step_51517, h_step_36228, h_step_48464, hcon⟩ :=
    contraction g X τ γ μ y c w hS K₀ hfg ι n aux_sym_1508 T₀ hT B u hnB hu h_step_4656
  have h_step_28705 : card (ringHomDef_176 X ι u) ≤ G g := by
    calc card (ringHomDef_176 X ι u) ≤ card (B × (Fin X.s → Fin n)) := Fintype.card_subtype_le _
      _ = card B * n ^ X.s := by simp [Fintype.card_prod]
      _ ≤ (g + 2) * (g + 2) ^ (g + 1) :=
          Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (g + 2) ^ (g + 2) := by ring
      _ ≤ G g := hG.2 g
  obtain ⟨h_step_45752, h_step_25881, hgate⟩ := number_field_finrank_lem hG gate (G g) X y c w (aux_lem_20031 hg0 hS) (ringHomDef_176 X ι u)
    (fun β => ι ∘ u β.1.1 ∘ β.1.2) h_step_28705 (fun β i => aux_sym_10705 hg0 (hu _ _)) fun β => β.2
  obtain ⟨h_step_34873, h_step_26972, hR1⟩ := aux_sym_1762 (auxDef_4941 X y hS.indep) (G g) γ c Sc
    ⟨show card τ ≤ _ by omega, by omega, fun j => aux_sym_10705 hg0 (hS.size.1 j)⟩
    (of_finset_lem_12 h_step_51517 h_step_48464) fun f hf => by have h := h_step_36228 f hf; rw [hS.base] at h; exact h
  have hgg : g ≤ G (G g) := hg0.trans (aux_sym_5016 hG _)
  obtain ⟨h_step_32043, h_step_17139, h_step_2433⟩ := aux_sym_1762 (auxDef_4941 X y hS.indep) (G (G g)) (γ ⊕ μ) (Sum.elim c w) h_step_45752
    ⟨show card τ ≤ _ by omega, by simp only [Fintype.card_sum]; omega,
      fun l => aux_sym_10705 hgg (l.rec (hS.size.1 ·) (hS.size.2.1 ·))⟩
    h_step_25881 fun f _ => by
      have h : f ∈ (⊤ : IntermediateField ℚ X.K) := IntermediateField.mem_top
      rw [← hS.top] at h; exact h
  obtain ⟨U, h_step_4437, h_step_7917, hU, hUcard⟩ : ∃ U : Finset X.K, (∀ a i, ι (u a i) ∈ U) ∧
      (∀ a, ι (aux_sym_7846 aux_sym_1508 (u a)) ∈ U) ∧ (∀ x ∈ U, x ≠ 0 ∧ aux_sym_9536 g y x) ∧
      U.card ≤ g * g + g := by
    refine ⟨Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
      Finset.univ.image (fun a => ι (aux_sym_7846 aux_sym_1508 (u a))), fun a i => Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), fun a => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a)), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨q, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨(map_ne_zero ι).mpr (aux_ne_zero_lem_170 (h_step_4656 q.1).1 q.2), hu q.1 q.2⟩
      · exact ⟨(map_ne_zero ι).mpr (h_step_4656 a).1, (h_step_4656 a).2⟩
    · calc _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (B × Fin n)).card + (Finset.univ : Finset B).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = card B * n + card B := by simp
        _ ≤ g * g + g := by gcongr <;> omega
  have hi : ∀ i, 1 ≤ i → G g ≤ G^[i] g := fun i h1 =>
    aux_le_lem_5421 (i := 1) hG h1 le_rfl
  have aux_sym_8488 : G g ≤ G (G g) := hi 2 (by norm_num)
  have aux_sym_5669 : G g ≤ G (G (G g)) := hi 3 (by norm_num)
  have aux_sym_4710 : G (G g) ≤ G (G (G g)) := aux_le_lem_5421 (i := 2) (j := 3) hG (by norm_num) le_rfl
  have h_step_48429 : g * g + g ≤ G (G (G g)) := le_trans (by nlinarith [aux_le_lem_9836 hG g]) aux_sym_5669
  have hg1 : 2 * (g + 1) ≤ G g := by nlinarith [aux_le_lem_9836 hG g]
  refine ⟨h_step_43183 ∪ h_step_45752 ∪ h_step_34873 ∪ h_step_32043 ∪ U ∪ U.image (·⁻¹), ⟨?_, ?_⟩, ?_⟩
  · calc _ ≤ h_step_43183.card + h_step_45752.card + h_step_34873.card + h_step_32043.card + U.card + (U.image (·⁻¹)).card := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          exact Finset.card_union_le _ _
      _ ≤ 6 * G (G (G g)) := by
          have := Finset.card_image_le (s := U) (f := (·⁻¹))
          have := h_step_51517.1
          have := h_step_25881.1
          have := h_step_26972.1
          have := h_step_17139.1
          omega
      _ ≤ G^[4] g := (aux_le_lem_5683 (i := 3) hG le_rfl le_rfl).2.2
      _ ≤ G' g := aux_le_lem_6721 hL (by norm_num) le_rfl
  · intro x hx
    obtain hx | hx | hx | hx | hx | hx :
        x ∈ h_step_43183 ∨ x ∈ h_step_45752 ∨ x ∈ h_step_34873 ∨ x ∈ h_step_32043 ∨ x ∈ U ∨ x ∈ U.image (·⁻¹) := by
      simpa only [Finset.mem_union, or_assoc] using hx
    · exact aux_sym_10705 (aux_le_lem_6721 (k := 1) hL (by norm_num) le_rfl) (h_step_51517.2 x hx)
    · exact aux_sym_10705 (aux_le_lem_6721 (k := 2) hL (by norm_num) le_rfl) (h_step_25881.2 x hx)
    · exact aux_sym_10705 (aux_le_lem_6721 (k := 2) hL (by norm_num) le_rfl) (h_step_26972.2 x hx)
    · exact aux_sym_10705 (aux_le_lem_6721 (k := 3) hL (by norm_num) le_rfl) (h_step_17139.2 x hx)
    · exact aux_sym_10705 (aux_le_lem_6721 (k := 0) hL (by norm_num) le_rfl) (hU x hx).2
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      exact aux_sym_10705 (aux_le_lem_6721 (k := 1) hL (by norm_num) le_rfl)
        (aux_sym_8186.1 (auxDef_4941 X y hS.indep) g x' x' (hU x' hx').2 (hU x' hx').2).2.2.2.1
  intro F _ _ g' r hg' hr z J h𝒢 hdisc h_step_15598 h_step_54908 a b hab
  have aux_sym_1439 : ∀ f ∈ h_step_43183, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ hf
  have h_step_52450 : ∀ f ∈ h_step_45752, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_right _ hf
  have aux_sym_10234 : ∀ f ∈ h_step_34873, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have hz2 : ∀ f ∈ h_step_32043, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have h_step_25586 : ∀ x ∈ U, z.val x ≠ 0 := fun x hx => aux_lem_253 z (hU x hx).1
    (h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    (h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (G' g' : ℝ) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hdisc h_step_15598
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_step_25591 : (1 : ℝ) ≤ Λ := by
    rw [← hΛ]
    exact_mod_cast le_trans (by nlinarith [aux_le_lem_9836 hG g'] : 1 ≤ G g')
      (aux_le_lem_6721 (k := 1) hL (by norm_num) le_rfl)
  have h_step_51039 : Λ ≤ J := by
    have := mul_le_mul_of_nonneg_left (by linarith [log_le_lem_509 F] :
      (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|) (by linarith : (0 : ℝ) ≤ Λ)
    linarith
  have hJ1 : 1 ≤ J := h_step_25591.trans h_step_51039
  have h_step_3350 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    le_trans (le_mul_of_one_le_left (aux_sym_6339 _) h_step_25591) (h_step_15598 j)
  obtain ⟨hψ, h_step_30065⟩ := hcon F z aux_sym_1439
  obtain ⟨a', b', hab'⟩ := compare F B (ringHomDef_176 X ι u) (Fin n) (Fin X.s) Sc
    (fun β => z.val (ι (aux_sym_7846 aux_sym_1508 (u β)))) (fun β i => z.val (ι (u β i)))
    (fun β => z.val (aux_sym_7846 X.D (ι ∘ u β.1.1 ∘ β.1.2))) (fun β i => z.val ((ι ∘ u β.1.1 ∘ β.1.2) i))
    (fun k => z.val k) (z.val ψ) (G g) hψ (fun β => h_step_25586 _ (h_step_7917 β)) (fun β i => h_step_25586 _ (h_step_4437 β i))
    (fun v m hm hk β => by
      obtain ⟨e, aux_sym_8036, h1, h2⟩ := h_step_30065 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => aux_sym_8036 ((congrArg z.val h0).trans (aux_sym_290 z))⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  have hγ : (card γ : ℝ) ≤ g := by exact_mod_cast (by omega : card γ ≤ g)
  have aux_sym_9897 : Λ * ∑ j, ht (z.val (c j)) ≤ card γ * J := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_step_15598 j
      _ = card γ * J := by simp
  have hSc : Λ * ∑ k : Sc, ht (z.val k) ≤ Sc.card * (G (G g) * (1 + g) * J) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _k : Sc, (G (G g) * (1 + g) * J : ℝ) := Finset.sum_le_sum fun k _ =>
          aux_le_lem_4576 h_step_51039 (by linarith) (Nat.cast_nonneg _) hγ (by linarith)
            (hR1 F z aux_sym_10234 k k.2) aux_sym_9897
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hA := aux_le_lem_9965 h_step_51039 (Nat.cast_nonneg (G g))
    (mul_nonneg (by positivity) (by linarith)) (by exact_mod_cast (of_finset_lem_12 h_step_51517 h_step_48464).1) hSc
  have hN1 : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G' g' := by
    have aux_sym_1323 : G (G g) * (1 + g) ≤ G^[3] g :=
      (aux_le_lem_5683 (i := 2) hG le_rfl ((by omega : 1 + g ≤ G g).trans aux_sym_8488)).2.1
    have aux_sym_1492 : G g * (G (G g) * (1 + g)) ≤ G^[4] g :=
      (aux_le_lem_5683 (i := 3) hG (hi 3 (by norm_num)) aux_sym_1323).2.1
    have aux_sym_4257 : G g + G g * (G (G g) * (1 + g)) ≤ G^[5] g :=
      (aux_le_lem_5683 (i := 4) hG (hi 4 (by norm_num)) aux_sym_1492).1
    have aux_sym_9620 : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G^[6] g :=
      (aux_le_lem_5683 (i := 5) hG (hg1.trans (hi 5 (by norm_num))) aux_sym_4257).2.1
    exact aux_sym_9620.trans (aux_le_lem_6721 hL (by norm_num) (by omega))
  have h_step_3412 : 2 * ((g : ℝ) + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ Λ := by
    rw [← hΛ]; exact_mod_cast hN1
  have hA2 := aux_le_lem_1440 (by linarith) (by positivity) (by linarith) h_step_3412 hA
  have h_step_37040 := aux_le_lem_6991 hd (by positivity) hab hab' hA2
  have hC : ∀ f ∈ h_step_45752, ht (z.val f) ≤ ((G (G (G g)) * (g + 1) : ℕ) : ℝ) * J := by
    intro f hf
    have h1 := h_step_2433 F z hz2 f hf
    rw [Fintype.sum_sum_type] at h1
    have h2 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
      calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_step_3350 j
        _ = card γ * J := by simp
    have h3 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
      calc _ ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => h_step_54908 l
        _ = card μ * J := by simp
    have h_step_28165 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact aux_le_lem_5074 (Nat.cast_nonneg _) hJ1 h1 h2 h3 h_step_28165
  have aux_sym_4271 : G (G^[4] g + g') ≤ G' g' := by
    have h5 : G^[4] g + g' ≤ G^[5] g' := (aux_le_lem_5683 (i := 4) hG
      (aux_le_lem_5421 hG le_rfl (by omega))
      (aux_le_lem_5421 (i := 0) hG (by norm_num) le_rfl)).1
    calc G (G^[4] g + g') ≤ G (G^[5] g') := hG.1 h5
      _ = G^[6] g' := (Function.iterate_succ_apply' G 5 g').symm
      _ ≤ G' g' := aux_le_lem_6721 hL (by norm_num) le_rfl
  have h_step_49237 : (G (G^[4] g + g') : ℝ) ≤ Λ := by rw [← hΛ]; exact_mod_cast aux_sym_4271
  have hr0 : 0 ≤ r := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') h.le]
  have hδ1 : (1 : ℝ) ≤ (G^[4] g : ℕ) * (1 / (2 * (g + 1 : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hg1.trans (hi 4 (by norm_num))
  have aux_sym_9197 : ((G (G (G g)) * (g + 1) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) := by
    have h : G (G (G g)) * (g + 1) ≤ G^[4] g := (aux_le_lem_5683 (i := 3) hG le_rfl
      ((by omega : g + 1 ≤ G g).trans (hi 3 (by norm_num)))).2.1
    exact_mod_cast h
  have hr1 : (1 : ℝ) ≤ ((G^[4] g + g' : ℕ) : ℝ) * r := by
    rw [Nat.cast_add, add_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (G^[4] g) : (0 : ℝ) ≤ _) hr0]
  have h_step_23512 : (G (G^[4] g + g') : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J :=
    (mul_le_mul_of_nonneg_right h_step_49237 (by linarith [log_le_lem_509 F])).trans hdisc
  have hc1 : ∀ j, (G (G^[4] g + g') : ℝ) * ht (z.val (c j)) ≤ J := fun j =>
    (mul_le_mul_of_nonneg_right h_step_49237 (aux_sym_6339 _)).trans (h_step_15598 j)
  have hd' : G^[4] g + finrank ℚ F ≤ G^[4] g + g' := by omega
  have hrel := hgate (G^[4] g) (1 / (2 * (g + 1 : ℝ))) ((G (G (G g)) * (g + 1) : ℕ) : ℝ)
    (hi 4 (by norm_num)) hδ1 aux_sym_9197 F (G^[4] g + g') r hd' hr1 z J h_step_52450 h_step_23512 hc1 hC
    a' b' h_step_37040
  rw [← Function.iterate_succ_apply' G 4 g] at hrel
  exact aux_lem_22205 (aux_le_lem_6721 hL (by norm_num) le_rfl) hrel

end aux_sym_5167.V.aux_sym_7037.Field
