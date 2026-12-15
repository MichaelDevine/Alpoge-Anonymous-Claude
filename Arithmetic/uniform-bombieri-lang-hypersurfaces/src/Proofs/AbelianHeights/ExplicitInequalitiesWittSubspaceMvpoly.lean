module

public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLe

public section

namespace Arithmetic2.V.Bounded2.ExplicitInequalities

open AbcStatement NumberField Height Module Arithmetic2.V.EffectiveForm MvPolynomial

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem artin_galois_prop_lem_1126 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, coeff_ne_zero_of_val_lem, heq⟩ := hx
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, coeff_ne_zero_of_val_lem, heq⟩

private theorem abelian_heights_prop_lem_648 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : IsWittSubspaceLePred70 g P T) : IsWittSubspaceLePred70 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => abelian_heights_prop_lem_178 h (hP.2.2.1 b), fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hP.2.2.2 j)⟩

private theorem abelian_heights_prop_lem_116 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f} (h𝒞 : IsWittSubspaceLePred178 g 𝒞) : IsWittSubspaceLePred178 g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h (h𝒞.2.1 t).1, witt_subspace_prop_of_mvpoly_poly_lem_190 h (h𝒞.2.1 t).2⟩,
    fun t i a => witt_subspace_prop_of_mvpoly_poly_lem_190 h (h𝒞.2.2.1 t i a), fun t a l i => artin_galois_prop_lem_1126 h (h𝒞.2.2.2 t a l i)⟩

private theorem abelian_heights_le_lem_922 (x : ℕ) : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  rw [h2]
  nlinarith

private theorem abelian_heights_le_lem_1082 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x :=
  (abelian_heights_le_lem_922 x).trans (hG.2 x)

private theorem abelian_heights_le_lem_596 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 3 * x ≤ G x := by
  have := abelian_heights_le_lem_1082 hG x
  nlinarith

private theorem mono_eq_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb : ∀ k, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((abelian_heights_le_lem_596 hG _).trans' (by omega))
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb k)

private theorem abelian_heights_le_lem_742 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (mono_eq_lem hL.1 hk b).trans (hL.2 b)

private theorem abelian_heights_le_lem_486 {X Y A t B L m E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hL : 0 ≤ L)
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

private theorem abelian_heights_le_lem_446 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.IsPrimeSpectrumIdealNormIdealLtPred4 y := by
  unfold Pair.IsPrimeSpectrumIdealNormIdealLtPred4
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem abelian_heights_eq_lem_2516 : IsCoreArithmeticEqPred2392 := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  obtain ⟨g', hg'⟩ : ∃ g', g' + 1 = 2 * G g := ⟨2 * G g - 1, by have := abelian_heights_le_lem_1082 hG g; omega⟩
  have h_le_hyp_13138 : g ≤ G g := (abelian_heights_le_lem_596 hG g).trans' (by omega)
  have h_le_hyp_14108 : G g ≤ g' := by have := abelian_heights_le_lem_1082 hG g; omega
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (abelian_heights_prop_lem_178 (abelian_heights_le_lem_742 hL (k := 1) (by norm_num) g) hE)
  rcases hV g' P T m 0 (P.n + 1) f 𝒞 p q (abelian_heights_prop_lem_648 (h_le_hyp_13138.trans h_le_hyp_14108) hP)
      (abelian_heights_prop_lem_116 (h_le_hyp_13138.trans h_le_hyp_14108) h𝒞) (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_14108 (hpq i).1) (fun i => (hpq i).2)
      F y hy with hE | hV1
  · refine Or.inl (abelian_heights_prop_lem_178 ?_ hE)
    have h1 : g' ≤ G (G g) := by have := abelian_heights_le_lem_596 hG (G g); omega
    exact (hG.1 h1).trans (abelian_heights_le_lem_742 hL (k := 3) (by norm_num) g)
  right
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := abelian_heights_le_lem_1082 hG g; exact_mod_cast (show 0 < G g by omega)
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G g : ℝ) := by exact_mod_cast hg'
  simp only [wittSubspaceDef_390, Nat.cast_zero, zero_add, hc] at hV1 ⊢
  refine abelian_heights_le_lem_486 hA (abelian_heights_le_lem_446 P y) (discr_log_abs_le_lem_36 F) ?_ hV1 ?_ ?_
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h1 : 2 * G g * m ≤ G (G g) := by have := abelian_heights_le_lem_1082 hG (G g); nlinarith
    have h2 := abelian_heights_le_lem_742     hL (k := 2) (by norm_num) g
    exact_mod_cast (show 2 * G g * m ≤ G' g from h1.trans h2)
  · set c := g + finrank ℚ F
    set x := G^[3] c
    have hx3 : x = G (G (G c)) := rfl
    have matrix_linear_mem_lem_2216 : G g ≤ G c := hG.1 (by omega)
    have hcx : c ≤ G c := (abelian_heights_le_lem_596 hG c).trans' (by omega)
    have hB : G (g' + finrank ℚ F) ≤ x := by
      have : g' + finrank ℚ F ≤ G (G c) := by have := abelian_heights_le_lem_596 hG (G c); omega
      exact hx3 ▸ hG.1 this
    have hx : 2 * G g * (1 + G (g' + finrank ℚ F)) ≤ G x := by
      have := abelian_heights_le_lem_1082 hG x
      have : G g ≤ x := by
        have := abelian_heights_le_lem_596 hG (G c)
        have := abelian_heights_le_lem_596 hG (G (G c))
        omega
      nlinarith
    have h5 : G x ≤ G' c := abelian_heights_le_lem_742 hL (k := 4) (by norm_num) c
    exact_mod_cast hx.trans h5

end Arithmetic2.V.Bounded2.ExplicitInequalities
