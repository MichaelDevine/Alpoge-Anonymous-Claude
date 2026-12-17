import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq41
import Proofs.Matrix.MatrixRingHomComplexEq8
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff3

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304.AuxNs2639

variable {g N M s k : ℕ}

theorem aux_iff_lem_133 {q : ℕ} {x y : (Fin g → ℤ) × (Fin g → ℤ)} : aux_decl_141 q x y ↔ ∃ t, x = y + q • t := by
  refine ⟨fun h => ?_, ?_⟩
  · choose t ht using fun i => (h i).1
    choose u hu using fun i => (h i).2
    exact ⟨(t, u), Prod.ext (funext fun i => by simp [← ht]) (funext fun i => by simp [← hu])⟩
  · rintro ⟨t, rfl⟩ i
    simp

theorem aux_le_lem_4119 (g : ℕ) (hk : 2 ≤ k) : aux_sym_5756 g ≤ aux_sym_608 g k := by
  have h₁ : g.factorial ≤ (g + 1) ^ g :=
    (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left g.le_succ g)
  have h₂ : g + 2 ≤ 2 * 2 ^ g := by have := @Nat.lt_two_pow_self g; omega
  have h₃ : 2 ^ g * 2 ^ g ≤ ((16 * k) ^ 2) ^ g := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) g
  calc aux_sym_5756 g = 16 * (g + 1) * (g.factorial * (2 ^ g * (g + 2))) := by
        rw [aux_sym_5756, Nat.factorial_succ, Nat.factorial_succ]
        ring
    _ ≤ 16 * (g + 1) * ((g + 1) ^ g * (k * ((16 * k) ^ 2) ^ g)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁
        ((Nat.mul_le_mul_left _ h₂).trans ((mul_left_comm _ _ _).trans_le (Nat.mul_le_mul hk h₃))))
    _ = _ := by
        rw [aux_sym_608, auxDef_1742, mul_pow (g + 1)]
        ring

theorem ring_hom_complex_iff_lem [NeZero M] {ζ : aux_sym_7787} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : aux_sym_7787 →+* ℂ, e ζ = complexExpDef_7 (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (complexExpDef_7 (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [complexExpDef_7]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem eq_of_matrix_complex_lem_182 (hM : M ≠ 0) (hN : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : AuxNs628 Ω)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : auxDef_246 (Fin g) N) :
    aux_sym_296 N Ω (aux_decl_185 M l) b = aux_sym_201 (complexExpDef_7 (1 / M ^ 2)) (aux_sym_1156 M Ω) l
      ((M / N) • auxDef_12637 b) := by
  obtain ⟨j, rfl⟩ := hN
  have N₀ := left_ne_zero_of_mul hM
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  rw [eq_of_matrix_complex_lem_35 _ _ hM h, aux_eq_lem_15779 h, aux_eq_lem_14743,
    Nat.mul_div_cancel_left _ N₀.bot_lt, ← natCast_zsmul,
    aux_decl_185.eq_1 _ (_ • _), aux_eq_lem_14980, smul_smul, Nat.cast_mul, Int.cast_natCast, mul_inv,
      inv_mul_cancel_right₀ j₀]

theorem AuxNs2564.aux_sym_6334 (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) {R : Type} [CommRing R]
    [DecidableEq R]
    {φ : R →+* aux_sym_7787} (hφ : Function.Injective φ) {ζ : R} {y : auxDef_246 (Fin g) M →
      R} (h : AuxNs2564 ζ y) :
    ringHomComplexDef (N := N) (M := M) (s := s) fun l b =>
      φ (aux_sym_201 ζ y (auxDef_12637 l) ((M / N) • auxDef_12637 b)) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have := NeZero.mk hM
  obtain ⟨e, he⟩ := ring_hom_complex_iff_lem.1 ((h.aux_lem_19334 hM).map_of_injective hφ)
  obtain ⟨Ω, h_step_54887, κ, aux_sym_6518, hκ⟩ := (complex_iff_of_ring_hom_lem_4 hL h₄ (e := e.comp φ) (e.injective.comp hφ) he).1 h
  refine ⟨e, Ω, κ, h_step_54887, aux_sym_6518, fun l b => ?_⟩
  rw [eq_of_matrix_complex_lem_182 hM hN h_step_54887, hκ, aux_lem_30958, ← he]
  exact congrArg _ (aux_eq_lem_5677 _ _ (e.comp φ) ζ y).symm

theorem aux_eq_lem_1591 [DecidableEq aux_sym_7787] (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M)
    (hs : M ≤ s)
    {w : auxDef_246 (Fin g) s → auxDef_246 (Fin g) N → aux_sym_7787} (h : ringHomComplexDef (M := M) w) :
      ∃ (ζ : aux_sym_7787) (y : auxDef_246 (Fin g) M → aux_sym_7787),
      ζ ^ (2 * M ^ 2) = 1 ∧ (∀ r, ∃ l b, y r = w l b) ∧ AuxNs2564 ζ y ∧
        ∀ l b, w l b = aux_sym_201 ζ y (auxDef_12637 l) ((M / N) • auxDef_12637 b) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  obtain ⟨e, Ω, κ, h_step_54887, aux_sym_6518, h⟩ := h
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = complexExpDef_7 (1 / M ^ 2) := by
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot aux_sym_7787 (2 * M ^ 2)
    obtain ⟨e', aux_sym_7719⟩ := ring_hom_complex_iff_lem.1 hη
    obtain ⟨n, -, hn⟩ := (hη.map_of_injective e.injective).eq_pow_of_pow_eq_one
      (aux_sym_7719 ▸ (hη.map_of_injective e'.injective).pow_eq_one)
    exact ⟨η ^ n, (map_pow _ _ _).trans hn⟩
  let y (r : auxDef_246 (Fin g) M) : aux_sym_7787 :=
    w (fun i => (r.1 i).castLE hs, fun i => (r.2 i).castLE hs) 0
  have hy : aux_sym_1156 M Ω = κ • (e ∘ y) := funext fun r => by
    refine Eq.trans ?_ (h _ 0)
    rw [aux_eq_lem_15779 h_step_54887, show auxDef_9866 (0 : auxDef_246 (Fin g) N) = 0 by
      ext <;> simp [auxDef_9866], eq_of_complex_lem_1005, aux_sym_1156,
        aux_eq_lem_14743]
    rfl
  refine ⟨ζ, y, (ring_hom_complex_iff_lem.2 ⟨e, hζ⟩).pow_eq_one, fun r => ⟨_, _, rfl⟩,
    (complex_iff_of_ring_hom_lem_4 hL h₄ e.injective hζ).2 ⟨Ω, h_step_54887, κ, aux_sym_6518, hy⟩, fun l b =>
      e.injective (mul_left_cancel₀ aux_sym_6518 ?_)⟩
  rw [← h, eq_of_matrix_complex_lem_182 hM hN h_step_54887, hy, aux_lem_30958, aux_eq_lem_5677, hζ]

end AuxNs4304.AuxNs2639
