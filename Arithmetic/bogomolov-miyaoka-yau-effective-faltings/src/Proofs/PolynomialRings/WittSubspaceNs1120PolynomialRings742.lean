import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

open NumberField Module Arithmetic2.V.EffectiveForm

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Cone Genus

private theorem polynomial_rings_prop_lem_742 (sums : MatrixLinearNs110.FinPlaceInjStruct4) {g n r r' : ℕ} {ε ε' B B' : ℝ}
    (h : MarkedHeightAt g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : MarkedHeightAt g n r' ε' B' := by
  intro F _ _ hF A χ S hA hχ hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (sums.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

private theorem polynomial_rings_le_lem_1326 {Q : System} {s s' : ℕ} (h : Q.PolynomialRingsNs10 s) (hs : s ≤ s') : Q.PolynomialRingsNs10 s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded2 s P → Bounded2 s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

private theorem artin_galois_le_lem_1256 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem polynomial_rings_le_lem_1486 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b k : ℕ} (hk : k ≤ b + 2) : (b + 2) ^ k ≤ G b :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 b)

private theorem artin_galois_le_lem_3310 {f : ℕ → ℕ} (hf : ∀ b, b < f b) (b k : ℕ) : b + k ≤ f^[k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := hf (f^[k] b)
    omega

private theorem combinatorics_graph_le_lem_1586 {f : ℕ → ℕ} (hf : ∀ b, b < f b) {k k' : ℕ} (h : k ≤ k') (b : ℕ) :
    f^[k] b ≤ f^[k'] b :=
  Function.monotone_iterate_of_id_le (fun x => (hf x).le) h b

private theorem polynomial_rings_le_lem_1536 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 99 ≤ jump G b := by
  have h₁ := artin_galois_le_lem_3310 (artin_galois_le_lem_1256 hG) b (G^[99] b)
  have h₂ := artin_galois_le_lem_3310 (artin_galois_le_lem_1256 hG) b 99
  show b + 99 ≤ G^[G^[99] b] b
  omega

private theorem mono_le_lem_66 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : Monotone (jump G) := by
  intro b b' h
  show G^[G^[99] b] b ≤ G^[G^[99] b'] b'
  exact ((hG.1.iterate _) h).trans (combinatorics_graph_le_lem_1586 (artin_galois_le_lem_1256 hG) ((hG.1.iterate 99) h) b')

private theorem abelian_heights_le_lem_322 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g s : ℕ} (hg : g ≤ s) :
    G (jump G s) + jump G s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ jump (jump G) s := by
  have inc := artin_galois_le_lem_1256 hG
  have hJs := polynomial_rings_le_lem_1536 hG s
  set J := jump G s with matrix_eq_zero_lem_168
  set G₂ := G (G J) with hG₂
  have e₁ : 4 * g + 4 ≤ (J + 2) ^ 2 := by nlinarith
  have e₂ : (4 * g + 4) ^ 2 ≤ G J := (Nat.pow_le_pow_left e₁ 2).trans (by
    rw [← pow_mul]
    exact polynomial_rings_le_lem_1486 hG (by omega))
  have e₃ : (4 * g + 2) ^ 4 ≤ G J := by
    have : (4 * g + 2) ^ 4 ≤ ((J + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    refine this.trans ?_
    rw [← pow_mul]
    exact polynomial_rings_le_lem_1486 hG (by omega)
  have two : 2 ^ (4 * g + 4) ^ 2 ≤ G₂ := by
    set x := (4 * g + 4) ^ 2
    calc 2 ^ x ≤ (x + 2) ^ x := Nat.pow_le_pow_left (by omega) x
      _ ≤ G x := polynomial_rings_le_lem_1486 hG (by omega)
      _ ≤ G₂ := hG.1 e₂
  have fac : small g ≤ G₂ := by
    set y := (4 * g + 2) ^ 4
    calc small g = y.factorial := rfl
      _ ≤ y ^ y := Nat.factorial_le_pow y
      _ ≤ (y + 2) ^ y := Nat.pow_le_pow_left (by omega) y
      _ ≤ G y := polynomial_rings_le_lem_1486 hG (by omega)
      _ ≤ G₂ := hG.1 e₃
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 3 * J + 1 ≤ G₂ := by
    have : (J + 2) ^ 2 ≤ G J := polynomial_rings_le_lem_1486 hG (by omega)
    have := inc (G J)
    nlinarith
  have one : G J ≤ G₂ := (inc _).le
  have three : G (jump G s) + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ G^[3] J := by
    have norm_eq_lem_86 : G₂ * G₂ ≤ G G₂ := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_left (by omega) 2).trans (polynomial_rings_le_lem_1486 hG (by omega))
    have : J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ J * (3 * G₂) := Nat.mul_le_mul_left _ (by omega)
    calc G J + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ (3 * J + 1) * G₂ := by nlinarith
      _ ≤ G₂ * G₂ := Nat.mul_le_mul_right _ matrix_linear_mem_of_mvpoly_poly_lem_134
      _ ≤ G G₂ := norm_eq_lem_86
      _ = G^[3] J := rfl
  have four : G^[3] J ≤ jump G J := by
    show G^[3] J ≤ G^[G^[99] J] J
    have := artin_galois_le_lem_3310 inc J 99
    exact combinatorics_graph_le_lem_1586 inc (by omega) J
  have zmod_exists_lem_60 : jump G J ≤ jump (jump G) s := by
    show (jump G)^[2] s ≤ (jump G)^[(jump G)^[99] s] s
    have h_eq_hyp_534 : ∀ b, b < jump G b := fun b => by have := polynomial_rings_le_lem_1536 hG b; omega
    have := artin_galois_le_lem_3310 h_eq_hyp_534 s 99
    exact combinatorics_graph_le_lem_1586 h_eq_hyp_534 (by omega) s
  exact three.trans (four.trans zmod_exists_lem_60)

theorem polynomial_rings_le_lem_548 : IsCoreArithmeticEqPred2126 := by
  intro core_arithmetic_eq_lem_11594 mvpolyPolyDef_1390 witt_subspace_eq_of_mvpoly_poly_lem_350 forms h_step_hyp_25238 G hG height s g n pos hgn
  have hg : g ≤ s := le_of_add_le_left hgn
  have le : s ≤ jump G s := by have := polynomial_rings_le_lem_1536 hG s; omega
  have h := h_step_hyp_25238 g n (jump G s) (1 / ((jump G s : ℕ) + 1)) (G (jump G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := mvpolyPolyDef_1390 G (jump G) ⟨hG, fun _ => le_rfl⟩ g n S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (polynomial_rings_le_lem_1326 size (mono_le_lem_66 hG hgn)) (witt_subspace_eq_of_mvpoly_poly_lem_350 g n S Q co cell pos hQ)
      (forms g n S Q co cell pos hQ)⟩
  refine polynomial_rings_prop_lem_742 core_arithmetic_eq_lem_11594.sums h le (by gcongr) ?_
  exact_mod_cast abelian_heights_le_lem_322 hG hg

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
