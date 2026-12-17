module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_4157 NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private lemma aux_le_lem_2123 (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  calc b + 2 = (b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma aux_le_lem_7746 (hG : aux_sym_8606 G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := aux_le_lem_2123 hG (G^[i] b)
  omega

private lemma aux_sym_3857 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  ((hG.1.iterate i) hb).trans (monotone_nat_of_le_succ (fun k => aux_le_lem_7746 hG k b') hij)

private lemma aux_le_lem_8065 (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have aux_sym_5406 : x ^ y ≤ G m := calc
    x ^ y ≤ (m + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  have hsq : (m + 2) * (m + 2) ≤ G m := calc
    (m + 2) * (m + 2) = (m + 2) ^ 2 := (sq _).symm
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  exact ⟨by nlinarith, (Nat.mul_le_mul hx hy).trans (by nlinarith), aux_sym_5406, hG.1 hx⟩

private lemma aux_lem_32471 (hG : aux_sym_8606 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (aux_sym_3857 hG hij le_rfl)

end Bounds

section AuxNs6858

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := h
  exact ⟨H, h0, aux_sym_6714 hb hg, hH⟩

private lemma aux_lem_8730 {τ K : Type} [Field K] {y : τ → K} {S : Finset K} {g g' : ℕ} (h : AuxNs1384 g y S) (hg : g ≤ g') :
    AuxNs1384 g' y S :=
  ⟨h.1.trans hg, fun x hx => aux_sym_10705 (h.2 x hx) hg⟩

private lemma of_finset_lem_12 {τ K : Type} [Field K] {y : τ → K} {S T : Finset K} {g : ℕ} (h : AuxNs1384 g y S) (hT : T ⊆ S) :
    AuxNs1384 g y T :=
  ⟨(Finset.card_le_card hT).trans h.1, fun x hx => h.2 x (hT hx)⟩

private lemma of_finset_lem_119 {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {S T : Finset K} {g g' : ℕ}
    (hS : AuxNs1384 g y S) (hT : AuxNs1384 g' y T) : AuxNs1384 (g + g') y (S ∪ T) := by
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hS.1 hT.1), fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with h | h
  exacts [aux_sym_10705 (hS.2 x h) (Nat.le_add_right _ _), aux_sym_10705 (hT.2 x h) (Nat.le_add_left _ _)]

private lemma aux_lem_20031 {g g' : ℕ} {X : AuxStruct16} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : AuxNs302 g X y c w) (hg : g ≤ g') : AuxNs302 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => aux_sym_10705 (h.size.1 j) hg,
    fun l => aux_sym_10705 (h.size.2.1 l) hg, fun i => aux_sym_10705 (h.size.2.2 i) hg⟩

private lemma aux_lem_22205 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : mvpolyDef_257 e r t) (he : e ≤ e') : mvpolyDef_257 e' r t := by
  obtain ⟨H, h0, hd, hc, hH⟩ := h
  exact ⟨H, h0, hd.trans he, hc, hH⟩

end AuxNs6858

section Values
variable {K F : Type} [Field K] [Field F]

private lemma aux_sym_6400 (z : AuxStruct13 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold AuxStruct13.val; simp [h]

private lemma aux_sym_290 (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem _)]; exact map_zero z.φ

private lemma aux_lem_319 (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem _)]; exact map_one z.φ

private lemma aux_lem_253 (z : AuxStruct13 K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [aux_sym_6400 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma ne_zero_of_derivation_lem_18 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {v : ι → K} (h : aux_sym_7846 d v ≠ 0) (i : ι) : v i ≠ 0 := by
  intro hi
  apply h
  unfold aux_sym_7846
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private lemma aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma log_le_lem_509 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private lemma number_field_finrank_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (gate : numberFieldFinrankFinsetDef_12 G) {g : ℕ} {X : AuxStruct16} {τ γ μ : Type}
    [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K} {c : γ → X.K} {w : μ → X.K} (hS : AuxNs302 g X y c w)
    (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g) (hξ : ∀ β i, aux_sym_9536 g y (ξ β i))
    (aux_sym_8036 : ∀ β, aux_sym_7846 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, AuxNs1384 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : AuxStruct13 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ aux_sym_5267 (fun β => z.val (aux_sym_7846 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          mvpolyDef_257 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ aux_sym_5952 _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (aux_sym_7846 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [aux_sym_7846, Matrix.det_isEmpty, aux_lem_319]
    have h0 : aux_sym_5267 (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by simp [aux_sym_5267]
    rw [h1, h0] at hle
    have hg₁ : (0 : ℝ) ≤ g₁ := Nat.cast_nonneg _
    have aux_sym_6035 : 0 < δ := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hg₁ (not_lt.1 h)
      linarith
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have aux_sym_7803 : (2 : ℝ) ≤ G g₂ := by exact_mod_cast (by omega : 2 ≤ g₂ + 2).trans (aux_le_lem_2123 hG g₂)
    have h_step_35628 : 0 < J := lt_of_lt_of_le (mul_pos (by linarith) (by linarith [log_le_lem_509 F])) aux_sym_5952
    have := mul_pos (mul_pos aux_sym_6035 hd) h_step_35628
    linarith
  · exact gate g X τ γ μ y c w hS hs B ξ hB hξ aux_sym_8036

private lemma aux_lem_11 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) :
    (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) ≤ G^[6] g ∧
    G g + G (G g) + G (g + g * (g + 1) ^ g) + G (G (g + g * (g + 1) ^ g)) + (2 * (g * g + g) + G g) ≤ G^[8] g ∧
    g + g * (g + 1) ^ g + 2 * (g + 1) + G (G (g + g * (g + 1) ^ g)) * (g + 1) ≤ G^[8] g := by
  have aux_sym_7933 : ∀ k, g ≤ G^[k] g := fun k => aux_lem_32471 hG (i := 0) (le_refl g) (Nat.zero_le k)
  have l1 : g + 1 ≤ G^[1] g := by have := aux_le_lem_2123 hG g; exact (by omega : g + 1 ≤ g + 2).trans this
  have aux_sym_6553 : ∀ k, 1 ≤ k → G g ≤ G^[k] g := fun k hk => aux_lem_32471 hG (i := 1) (le_refl (G g)) hk
  have aux_sym_1247 : G (G g) ≤ G^[2] g := le_rfl
  have aux_sym_2187 : g + g * (g + 1) ^ g ≤ G^[4] g :=
    (aux_le_lem_8065 hG (aux_sym_7933 3) (aux_le_lem_8065 hG (aux_sym_7933 2) (aux_le_lem_8065 hG l1 (aux_sym_7933 1)).2.2.1).2.1).1
  have aux_sym_3490 : G (G (g + g * (g + 1) ^ g)) ≤ G^[6] g := (aux_le_lem_8065 hG (aux_le_lem_8065 hG aux_sym_2187 aux_sym_2187).2.2.2 (aux_le_lem_8065 hG aux_sym_2187 aux_sym_2187).2.2.2).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · have a2 := (aux_le_lem_8065 hG (aux_le_lem_8065 hG (aux_sym_6553 2 (by omega)) aux_sym_1247).2.1 (aux_lem_32471 hG l1 (by omega : 1 ≤ 3))).2.1
    have a3 := (aux_le_lem_8065 hG (aux_sym_6553 4 (by omega)) a2).1
    have aux_sym_6438 := (aux_le_lem_8065 hG (aux_lem_32471 hG l1 (by omega : 1 ≤ 4)) (aux_lem_32471 hG l1 (by omega : 1 ≤ 4))).1
    have aux_sym_6135 := (aux_le_lem_8065 hG a3 aux_sym_6438).2.1
    convert aux_sym_6135 using 2; ring
  · have a1 := (aux_le_lem_8065 hG (aux_sym_6553 2 (by omega)) aux_sym_1247).1
    have a3 := (aux_le_lem_8065 hG (aux_lem_32471 hG a1 (by omega : 3 ≤ 5)) (aux_le_lem_8065 hG aux_sym_2187 aux_sym_2187).2.2.2).1
    have aux_sym_6438 := (aux_le_lem_8065 hG a3 aux_sym_3490).1
    have aux_sym_6691 := (aux_le_lem_8065 hG (aux_le_lem_8065 hG (aux_sym_7933 1) (aux_sym_7933 1)).2.1 (aux_sym_7933 2)).1
    have aux_sym_9087 := (aux_le_lem_8065 hG (aux_le_lem_8065 hG aux_sym_6691 aux_sym_6691).1 (aux_sym_6553 4 (by omega))).1
    have c1 := (aux_le_lem_8065 hG aux_sym_6438 (aux_lem_32471 hG aux_sym_9087 (by omega : 5 ≤ 7))).1
    convert c1 using 2; ring
  · have a2 := (aux_le_lem_8065 hG (aux_lem_32471 hG aux_sym_2187 (by omega : 4 ≤ 6)) (aux_lem_32471 hG (aux_le_lem_8065 hG l1 l1).1 (by omega : 2 ≤ 6))).1
    have a3 := (aux_le_lem_8065 hG aux_sym_3490 (aux_lem_32471 hG l1 (by omega : 1 ≤ 6))).2.1
    have aux_sym_6438 := (aux_le_lem_8065 hG a2 a3).1
    convert aux_sym_6438 using 2; ring

theorem aux_lem_23589 : auxDef_8337 := by
  intro compare G G' hL h_step_4500 aux_sym_1762 contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n aux_sym_1508 T₀ hT B _ u
    hnB hu hj
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have h_step_47354 : g + 2 ≤ G^[1] g := aux_le_lem_2123 hG g
  let E : AuxNs1828 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  obtain ⟨ψ, S, h_step_43183, hFc, h_step_8165, h_step_32760, hcon⟩ := contraction g X τ γ μ y c w hS K₀ hfg ι n aux_sym_1508 T₀ hT B u hnB hu hj
  have h_step_49295 : AuxNs1384 (G g) y S := of_finset_lem_12 hFc h_step_32760
  obtain ⟨h_step_34873, aux_sym_2568, hR1⟩ := aux_sym_1762 E (G g) γ c S
    ⟨by change card τ ≤ G^[1] g; omega, by change card γ ≤ G^[1] g; omega,
      fun j => aux_sym_10705 (hS.size.1 j) (by change g ≤ G^[1] g; omega)⟩ h_step_49295
    (fun f hf => hS.base ▸ h_step_8165 f hf)
  let B' := {p : B × (Fin X.s → Fin n) // aux_sym_7846 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}
  let ξ : B' → Fin X.s → X.K := fun p => ι ∘ u p.1.1 ∘ p.1.2
  have h_step_21305 := aux_lem_11 hG g
  set aux_sym_6713 := g + g * (g + 1) ^ g
  have h_step_56101 : g ≤ aux_sym_6713 := Nat.le_add_right _ _
  have hB' : card B' ≤ aux_sym_6713 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : n ^ X.s ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : card B ≤ g := by omega
    calc card B * n ^ X.s ≤ g * (g + 1) ^ g := Nat.mul_le_mul h2 h1
      _ ≤ aux_sym_6713 := Nat.le_add_left _ _
  obtain ⟨h_step_45752, hFg, hgate⟩ := number_field_finrank_lem hG gate (aux_lem_20031 hS h_step_56101) B' ξ hB'
    (fun β i => aux_sym_10705 (hu _ _) h_step_56101) (fun β => β.2)
  have h_step_31593 : aux_sym_6713 ≤ G aux_sym_6713 := by have := aux_le_lem_2123 hG aux_sym_6713; omega
  obtain ⟨h_step_32043, aux_sym_4641, h_step_2433⟩ := aux_sym_1762 E (G aux_sym_6713) (γ ⊕ μ) (Sum.elim c w) h_step_45752
    ⟨by change card τ ≤ G aux_sym_6713; omega, by rw [Fintype.card_sum]; omega, fun l => by
      rcases l with j | l
      exacts [aux_sym_10705 (hS.size.1 j) (by omega), aux_sym_10705 (hS.size.2.1 l) (by omega)]⟩ hFg
    (fun f _ => by rw [hS.top]; exact IntermediateField.mem_top)
  let V : Finset X.K := Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
    Finset.univ.image (fun a => ι (aux_sym_7846 aux_sym_1508 (u a)))
  have h_step_22935 : ∀ a i, ι (u a i) ∈ V := fun a i => Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun q : B × Fin n => ι (u q.1 q.2)) (Finset.mem_univ (a, i)))
  have h_step_1482 : ∀ a, ι (aux_sym_7846 aux_sym_1508 (u a)) ∈ V := fun a => Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun a => ι (aux_sym_7846 aux_sym_1508 (u a))) (Finset.mem_univ a))
  have aux_sym_9141 : ∀ x ∈ V, aux_sym_9536 g y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
    exacts [hu q.1 q.2, (hj q).2]
  have hVc : V.card ≤ g * g + g := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_image_le).trans ?_)
      ((Finset.card_image_le).trans ?_))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Finset.card_univ]; omega
  have h_step_54226 : AuxNs1384 (2 * (g * g + g) + G g) y (V ∪ V.image (·⁻¹)) := by
    refine ⟨(Finset.card_union_le _ _).trans (by have := Finset.card_image_le (s := V) (f := (·⁻¹)); omega),
      fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with h | h
    · exact aux_sym_10705 (aux_sym_9141 x h) (by omega)
    · obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.1 h
      exact aux_sym_10705 (h_step_4500.1 E g x x (aux_sym_9141 x hxV) (aux_sym_9141 x hxV)).2.2.2.1 (by omega)
  set g₁ := aux_sym_6713 + 2 * (g + 1) + G (G aux_sym_6713) * (g + 1)
  have h_step_34634 : G g + G (G g) + G aux_sym_6713 + G (G aux_sym_6713) + (2 * (g * g + g) + G g) ≤ G' g :=
    h_step_21305.2.1.trans ((aux_sym_3857 hG (by omega : 8 ≤ 99) le_rfl).trans (hL.2 g))
  have aux_sym_10256 : g₁ ≤ G^[8] g := h_step_21305.2.2
  have hG₁ : G g₁ ≤ G' g :=
    ((aux_le_lem_8065 hG aux_sym_10256 aux_sym_10256).2.2.2).trans ((aux_sym_3857 hG (by omega : 9 ≤ 99) le_rfl).trans (hL.2 g))
  refine ⟨h_step_43183 ∪ h_step_34873 ∪ h_step_45752 ∪ h_step_32043 ∪ (V ∪ V.image (·⁻¹)),
    aux_lem_8730 (of_finset_lem_119 (of_finset_lem_119 (of_finset_lem_119 (of_finset_lem_119 hFc aux_sym_2568) hFg) aux_sym_4641) h_step_54226) h_step_34634, ?_⟩
  intro F _ _ g' r hg' hr z J hz aux_sym_5952 h_step_15598 h_step_54908 a b hab
  have aux_sym_1439 : ∀ f ∈ h_step_43183, f ∈ z.A := fun f h => hz f (by simp [h])
  have aux_sym_10234 : ∀ f ∈ h_step_34873, f ∈ z.A := fun f h => hz f (by simp [h])
  have h_step_52450 : ∀ f ∈ h_step_45752, f ∈ z.A := fun f h => hz f (by simp [h])
  have hz2 : ∀ f ∈ h_step_32043, f ∈ z.A := fun f h => hz f (by simp [h])
  have hzV : ∀ x ∈ V, x ∈ z.A ∧ x⁻¹ ∈ z.A := fun x hx =>
    ⟨hz x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)),
      hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))⟩
  have hgg' : g ≤ g' := by omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_5417 := log_le_lem_509 F
  have hM2 : 2 ≤ G' g' := by
    have := aux_le_lem_2123 hG g'
    exact (by omega : 2 ≤ g' + 2).trans (this.trans ((aux_sym_3857 hG (by omega : 1 ≤ 99) le_rfl).trans (hL.2 g')))
  set M : ℝ := (G' g' : ℝ) with hM
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast (by omega : 1 ≤ G' g')
  have h_step_19980 : M ≤ J := calc
    M = M * 1 := (mul_one M).symm
    _ ≤ M * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ J := aux_sym_5952
  have hJ1 : 1 ≤ J := hM1.trans h_step_19980
  have h_step_3350 : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    (le_mul_of_one_le_left (aux_sym_6339 _) hM1).trans (h_step_15598 j)
  have h_step_38792 : M * ∑ j, ht (z.val (c j)) ≤ g * J := by
    rw [Finset.mul_sum]
    calc ∑ j, M * ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_step_15598 j
      _ = card γ * J := by simp
      _ ≤ g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : card γ ≤ g)) (by linarith)
  have h_step_6656 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hRS : ∀ f ∈ S, M * ht (z.val f) ≤ G (G g) * (g + 1) * J := fun f hf => by
    have h := hR1 F z aux_sym_10234 f hf
    calc M * ht (z.val f) ≤ M * (G (G g) * (1 + ∑ j, ht (z.val (c j)))) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = G (G g) * (M + M * ∑ j, ht (z.val (c j))) := by ring
      _ ≤ G (G g) * (J + g * J) := mul_le_mul_of_nonneg_left (by linarith) h_step_6656
      _ = G (G g) * (g + 1) * J := by ring
  have h_step_11705 : M * ∑ k : S, ht (z.val k) ≤ G g * (G (G g) * (g + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ k : S, M * ht (z.val k) ≤ ∑ _k : S, G (G g) * (g + 1) * J :=
          Finset.sum_le_sum fun k _ => hRS k k.2
      _ = S.card * (G (G g) * (g + 1) * J) := by simp
      _ ≤ G g * (G (G g) * (g + 1) * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_49295.1) (by positivity)
  have h_step_10336 : ((G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast h_step_21305.1.trans ((aux_sym_3857 hG (by omega : 6 ≤ 99) hgg').trans (hL.2 g'))
  have h_step_41736 : (G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)) ≤ J := by
    have hN : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    have h1 : M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1))) ≤ M * J := by
      calc M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)))
          = (M * G g + M * ∑ k : S, ht (z.val k)) * (2 * (g + 1)) := by ring
        _ ≤ (G g * J + G g * (G (G g) * (g + 1) * J)) * (2 * (g + 1)) := by
          have e1 : M * G g ≤ G g * J := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_step_19980 hN
          exact mul_le_mul_of_nonneg_right (add_le_add e1 h_step_11705) (by positivity)
        _ = (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) * J := by ring
        _ ≤ M * J := mul_le_mul_of_nonneg_right h_step_10336 (by linarith)
    exact le_of_mul_le_mul_left h1 (by linarith)
  obtain ⟨a', b', hab'⟩ := compare F B B' (Fin n) (Fin X.s) S (fun β => z.val (ι (aux_sym_7846 aux_sym_1508 (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (aux_sym_7846 X.D (ξ β))) (fun β i => z.val (ξ β i))
    (fun k => z.val k) (z.val ψ) (G g) (hcon F z aux_sym_1439).1
    (fun β => aux_lem_253 z ((map_ne_zero ι).mpr (hj β).1) (hzV _ (h_step_1482 β)).1 (hzV _ (h_step_1482 β)).2)
    (fun β i => aux_lem_253 z ((map_ne_zero ι).mpr (ne_zero_of_derivation_lem_18 (hj β).1 i)) (hzV _ (h_step_22935 β i)).1
      (hzV _ (h_step_22935 β i)).2)
    (fun v m hm hk β => by
      obtain ⟨e, aux_sym_8036, h1, h2⟩ := (hcon F z aux_sym_1439).2 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => aux_sym_8036 (by rw [show aux_sym_7846 X.D (ι ∘ u β ∘ e) = 0 from h0, aux_sym_290])⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  set aux_sym_10636 := aux_sym_5267 (fun β => z.val (aux_sym_7846 X.D (ξ β))) (fun β i => z.val (ξ β i)) a' b'
  have aux_sym_6822 : 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J ≤ aux_sym_10636 := by
    have hg1 : (0 : ℝ) ≤ g + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hab' hg1
    have h2 := mul_le_mul_of_nonneg_left h_step_41736 hd.le
    have h3 : (finrank ℚ F : ℝ) * J ≤ 2 * (g + 1) * aux_sym_10636 := by linear_combination 2 * hab + 2 * h1 + h2
    rw [show 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J = finrank ℚ F * J / (2 * (g + 1)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hG₂ : G (g₁ + g') ≤ G' g' := by
    have a1 := (aux_le_lem_8065 hG (aux_sym_10256.trans (aux_sym_3857 hG le_rfl hgg')) (aux_lem_32471 hG (le_refl g') (by omega : 0 ≤ 8))).1
    exact (aux_le_lem_8065 hG a1 a1).2.2.2.trans ((aux_sym_3857 hG (by omega : 10 ≤ 99) le_rfl).trans (hL.2 g'))
  have h_step_45115 : (G (g₁ + g') : ℝ) ≤ M := by rw [hM]; exact_mod_cast hG₂
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have hrel := hgate g₁ (1 / (2 * ((g : ℝ) + 1))) ((G (G aux_sym_6713) * (g + 1) : ℕ) : ℝ) (by omega)
    (by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : 2 * (g + 1) ≤ g₁))
    (by exact_mod_cast (by omega : G (G aux_sym_6713) * (g + 1) ≤ g₁))
    F (g₁ + g') r (by omega)
    (by push_cast; rw [add_mul]; linarith [mul_nonneg (Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁) hr0.le])
    z J h_step_52450
    (le_trans (mul_le_mul_of_nonneg_right h_step_45115 (by linarith)) aux_sym_5952)
    (fun j => le_trans (mul_le_mul_of_nonneg_right h_step_45115 (aux_sym_6339 _)) (h_step_15598 j))
    (fun f hf => by
      have h := h_step_2433 F z hz2 f hf
      rw [Fintype.sum_sum_type] at h
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have aux_sym_9897 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
        calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_step_3350 j
          _ = card γ * J := by simp
      have h_step_12413 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
        calc ∑ l, ht (z.val (w l)) ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => h_step_54908 l
          _ = card μ * J := by simp
      have h_step_28165 : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
      have hH : (0 : ℝ) ≤ G (G aux_sym_6713) := Nat.cast_nonneg _
      push_cast
      calc ht (z.val f) ≤ G (G aux_sym_6713) * (1 + (∑ j, ht (z.val (c j)) + ∑ l, ht (z.val (w l)))) := h
        _ ≤ G (G aux_sym_6713) * ((g + 1) * J) := by
          have h4 : ((card γ : ℝ) + card μ) * J ≤ g * J := mul_le_mul_of_nonneg_right h_step_28165 (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) hH
        _ = G (G aux_sym_6713) * (g + 1) * J := by ring)
    a' b' aux_sym_6822
  exact aux_lem_22205 hrel hG₁

end aux_sym_5167.V.aux_sym_7037.Field
