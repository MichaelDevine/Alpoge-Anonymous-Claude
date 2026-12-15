module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs32
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518

theorem abelian_heights_prop_lem_178 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem artin_galois_prop_lem_1126 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, coeff_ne_zero_of_val_lem, heq⟩ := hx
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, coeff_ne_zero_of_val_lem, heq⟩

theorem abelian_heights_prop_lem_648 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : IsWittSubspaceLePred70 g P T) : IsWittSubspaceLePred70 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => abelian_heights_prop_lem_178 h (hP.2.2.1 b),
    fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hP.2.2.2 j)⟩

theorem polynomial_rings_prop_lem_1628 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : IsWittSubspaceLePred192 g P T m k f) : IsWittSubspaceLePred192 g' P T m k f :=
  ⟨abelian_heights_prop_lem_648 h hf.1, hf.2.1.trans h, fun i => artin_galois_prop_lem_1126 h (hf.2.2 i)⟩

theorem polynomial_rings_prop_lem_1060 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : CoreArithmeticNs2054 g P m k f) : CoreArithmeticNs2054 g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => artin_galois_prop_lem_1126 h (hu l), hfr⟩

theorem polynomial_rings_prop_lem_1580 {g : ℕ} {τ K : Type} [Field K] {w : τ → K} {J : K} (matrix_eq_zero_lem_168 : J ≠ 0) {m N : ℕ}
    {f : Fin N → K} (hf : ∀ i, QuotOfSize g w (f i / J ^ m)) (i j : Fin N) :
    QuotOfSize (2 * g) w (f i / f j) := by
  by_cases h0 : f j = 0
  · refine ⟨0, 1, mvpoly_poly_le_lem_90 _, ?_, by simp, by simp [h0]⟩
    have h1 : (1 : ℤ).natAbs ≤ 2 ^ (2 * g) := by simpa using Nat.one_le_two_pow
    simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := τ) h1
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hf i
  obtain ⟨a', b', ha', hb', h_ne_zero_hyp_44, hab'⟩ := hf j
  have h_step_hyp_51740 : J ^ m ≠ 0 := pow_ne_zero _ matrix_eq_zero_lem_168
  have h_ne_zero_hyp_982 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero h_ne_zero_hyp_44 (div_ne_zero h0 h_step_hyp_51740)
  refine ⟨a * b', b * a', ?_, ?_, by simp [polynomial_rings_eq_lem_496, h_ne_zero_hyp_982], ?_⟩
  · rw [two_mul]; exact polynomial_rings_prop_of_mvpoly_poly_lem_300 ha hb'
  · rw [two_mul]; exact polynomial_rings_prop_of_mvpoly_poly_lem_300 hb ha'
  simp only [map_mul, ← hab, ← hab']
  field_simp

theorem abelian_heights_le_lem_1082 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  have h3 : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by rw [h2]; nlinarith
  exact h3.trans (hG.2 x)

theorem abelian_heights_le_lem_596 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (x : ℕ) : 3 * x ≤ G x := by
  have := abelian_heights_le_lem_1082 hG x
  nlinarith

theorem core_arithmetic_le_lem_104 {G G' : ℕ → ℕ} (hL : Lift G G') {g d m g' : ℕ} (hm : m ≤ g)
    (hg' : g' + 1 = 2 * G (2 * g)) :
    G (2 * g) ≤ G' g ∧ G g' ≤ G' g ∧ G (2 * g) ≤ G' (g + d) ∧ G (g' + d) ≤ G' (g + d) ∧
      2 * G (2 * g) * m ≤ G' g ∧ 2 * G (2 * g) * (1 + G (g' + d)) ≤ G' (g + d) := by
  have hG := hL.1
  have mono := hG.1
  have matrix_linear_le_lem_2088 := abelian_heights_le_lem_596 hG
  have up : ∀ k j b, G^[k] b ≤ G^[k + j] b := fun k j b => by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact ih.trans ((matrix_linear_le_lem_2088 _).trans' (by omega))
  have lift : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    ((up k (99 - k) b).trans_eq (by rw [Nat.add_sub_cancel' hk])).trans (hL.2 b)
  set c := g + d
  set A := G (2 * g)
  have hA2 : 2 * g ≤ A := (matrix_linear_le_lem_2088 _).trans' (by omega)
  have hgA : 2 * g ≤ G g := (matrix_linear_le_lem_2088 g).trans' (by omega)
  have polyCoeffSumDef_2 : 2 * c ≤ G c := (matrix_linear_le_lem_2088 c).trans' (by omega)
  have h_le_hyp_13616 : A ≤ G (G g) := mono hgA
  have h_le_hyp_9474 : A ≤ G (G c) := mono (by omega)
  have h_mem_hyp_3992 : g' ≤ 2 * A := by omega
  have e1 : A ≤ G' g := h_le_hyp_13616.trans (lift 2 (by norm_num) g)
  have e2 : G g' ≤ G' g := by
    have : g' ≤ G (G (G g)) := by have := matrix_linear_le_lem_2088 A; have := mono h_le_hyp_13616; omega
    exact (mono this).trans (lift 4 (by norm_num) g)
  have matrix_linear_eq_lem_9940 : A ≤ G' c := h_le_hyp_9474.trans (lift 2 (by norm_num) c)
  have h_le_hyp_8174 : c ≤ G (G c) := by have := matrix_linear_le_lem_2088 (G c); omega
  have hB : g' + d ≤ G (G (G c)) := by have := matrix_linear_le_lem_2088 (G (G c)); omega
  have matrix_linear_eq_lem_662 : G (g' + d) ≤ G' c := (mono hB).trans (lift 4 (by norm_num) c)
  have matrix_linear_eq_lem_8308 : 2 * A * m ≤ G' g := by
    have h_le_hyp_14552 : m ≤ A := by omega
    have h1 : 2 * A * m ≤ G A := by have := abelian_heights_le_lem_1082 hG A; nlinarith
    have h2 : G A ≤ G (G (G g)) := mono h_le_hyp_13616
    exact h1.trans (h2.trans (lift 3 (by norm_num) g))
  have core_arithmetic_eq_lem_18972 : 2 * A * (1 + G (g' + d)) ≤ G' c := by
    set x := G (G (G (G c)))
    have h_ne_zero_hyp_872 : G (g' + d) ≤ x := mono hB
    have hAx : A ≤ x := by have := matrix_linear_le_lem_2088 (G (G (G c))); have := matrix_linear_le_lem_2088 (G (G c)); omega
    have h1 : 2 * A * (1 + G (g' + d)) ≤ G x := by have := abelian_heights_le_lem_1082 hG x; nlinarith
    exact h1.trans (lift 5 (by norm_num) c)
  exact ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩

end Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs32
