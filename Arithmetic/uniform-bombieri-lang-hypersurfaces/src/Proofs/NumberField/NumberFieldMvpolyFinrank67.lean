module

public import Proofs.NumberField.NumberFieldMod17

public section

namespace aux_sym_5167.V.aux_sym_388.AuxNs3439

open aux_sym_4157 NumberField Height Module aux_sym_5167.V.aux_sym_7037 MvPolynomial

private theorem aux_sym_6714 {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_7501 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, aux_sym_6714 h hb, hz⟩

private theorem aux_sym_3880 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_8036, heq⟩ := hx
  exact ⟨a, b, aux_sym_6714 h ha, aux_sym_6714 h hb, aux_sym_8036, heq⟩

private theorem aux_sym_9639 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : auxDef_4018 g P T) : auxDef_4018 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => aux_lem_7501 h (hP.2.2.1 b), fun j => aux_sym_6714 h (hP.2.2.2 j)⟩

private theorem aux_lem_4734 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : AuxNs6103.aux_sym_280 P m k f} (h𝒞 : auxDef_12278 g 𝒞) : auxDef_12278 g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨aux_sym_6714 h (h𝒞.2.1 t).1, aux_sym_6714 h (h𝒞.2.1 t).2⟩,
    fun t i a => aux_sym_6714 h (h𝒞.2.2.1 t i a), fun t a l i => aux_sym_3880 h (h𝒞.2.2.2 t a l i)⟩

private theorem aux_le_lem_8341 (x : ℕ) : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  rw [h2]
  nlinarith

private theorem aux_sym_10095 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x :=
  (aux_le_lem_8341 x).trans (hG.2 x)

private theorem aux_le_lem_5468 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 3 * x ≤ G x := by
  have := aux_sym_10095 hG x
  nlinarith

private theorem aux_lem_192 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb : ∀ k, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((aux_le_lem_5468 hG _).trans' (by omega))
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb k)

private theorem aux_le_lem_6721 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (aux_lem_192 hL.1 hk b).trans (hL.2 b)

private theorem aux_le_lem_4151 {X Y A t B L m E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + 1 / (2 * A) * X + B * (1 + L)) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C * (1 + L) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * B * (1 + L) := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + B * (1 + L)) = A * (m * t) + X / 2 + A * B * (1 + L) := by
      field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  have h5 : 2 * A * (1 + B) * (1 + L) ≤ C * (1 + L) := mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

private theorem le_of_number_field_lem_43 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.logSumDef_13 y := by
  unfold Pair.logSumDef_13
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem log_le_lem_509 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem aux_lem_26183 : auxDef_11258 := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  obtain ⟨g', hg'⟩ : ∃ g', g' + 1 = 2 * G g := ⟨2 * G g - 1, by have := aux_sym_10095 hG g; omega⟩
  have h_step_47354 : g ≤ G g := (aux_le_lem_5468 hG g).trans' (by omega)
  have h_step_50999 : G g ≤ g' := by have := aux_sym_10095 hG g; omega
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (aux_lem_7501 (aux_le_lem_6721 hL (k := 1) (by norm_num) g) hE)
  rcases hV g' P T m 0 (P.n + 1) f 𝒞 p q (aux_sym_9639 (h_step_47354.trans h_step_50999) hP)
      (aux_lem_4734 (h_step_47354.trans h_step_50999) h𝒞) (fun i => aux_sym_6714 h_step_50999 (hpq i).1) (fun i => (hpq i).2)
      F y hy with hE | hV1
  · refine Or.inl (aux_lem_7501 ?_ hE)
    have h1 : g' ≤ G (G g) := by have := aux_le_lem_5468 hG (G g); omega
    exact (hG.1 h1).trans (aux_le_lem_6721 hL (k := 3) (by norm_num) g)
  right
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := aux_sym_10095 hG g; exact_mod_cast (show 0 < G g by omega)
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G g : ℝ) := by exact_mod_cast hg'
  simp only [auxDef_4561, Nat.cast_zero, zero_add, hc] at hV1 ⊢
  refine aux_le_lem_4151 hA (le_of_number_field_lem_43 P y) (log_le_lem_509 F) ?_ hV1 ?_ ?_
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h1 : 2 * G g * m ≤ G (G g) := by have := aux_sym_10095 hG (G g); nlinarith
    have h2 := aux_le_lem_6721     hL (k := 2) (by norm_num) g
    exact_mod_cast (show 2 * G g * m ≤ G' g from h1.trans h2)
  · set c := g + finrank ℚ F
    set x := G^[3] c
    have hx3 : x = G (G (G c)) := rfl
    have aux_sym_8786 : G g ≤ G c := hG.1 (by omega)
    have hcx : c ≤ G c := (aux_le_lem_5468 hG c).trans' (by omega)
    have hB : G (g' + finrank ℚ F) ≤ x := by
      have : g' + finrank ℚ F ≤ G (G c) := by have := aux_le_lem_5468 hG (G c); omega
      exact hx3 ▸ hG.1 this
    have hx : 2 * G g * (1 + G (g' + finrank ℚ F)) ≤ G x := by
      have := aux_sym_10095 hG x
      have : G g ≤ x := by
        have := aux_le_lem_5468 hG (G c)
        have := aux_le_lem_5468 hG (G (G c))
        omega
      nlinarith
    have h5 : G x ≤ G' c := aux_le_lem_6721 hL (k := 4) (by norm_num) c
    exact_mod_cast hx.trans h5

end aux_sym_5167.V.aux_sym_388.AuxNs3439
