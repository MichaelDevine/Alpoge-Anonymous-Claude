import Proofs.MvPolynomial.MvpolyMatrixComplex46
import Proofs.Matrix.MatrixDetLinearMapEq14

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs3737
open AuxNs2092.K AuxNs4304 Matrix Complex MvPolynomial aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : AuxNs393 (Fin g)} {κ : ℂ}

def matrixComplexSumDef_19 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (z : Fin g → ℂ) : ℂ :=
  ∑' l, ex (2 * (aux_sym_4232 a l ⬝ᵥ z)) * term Ω a l

theorem aux_eq_lem_12368 (h : Ω.IsSymm) (c a : V (Fin g)) :
    aux_sym_79 1 c (aux_sym_4578 Ω) a = ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a) * matrixComplexSumDef_19 Ω c (aux_sym_5201 Ω a) := by
  rw [aux_sym_79, ofReal_one, one_mul, ← aux_eq_lem_12187 h, aux_sym_2515, matrixComplexSumDef_19, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun l => by simp only [Option.elim, one_mul]; rw [aux_lem_29864 h c a l]

theorem sum_eq_of_complex_multiset_lem (s : Multiset (Fin g)) (z : Fin g → ℂ) (b : aux_sym_6119 (Fin g) M) :
    matrixComplexMultisetDef_6 s M Ω z b = complexDef_561 b * ∑' l, auxDef_3497 s (fun j => (l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M) *
      (ex (2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ z)) * term Ω (aux_sym_283 b) l) := by
  rw [matrixComplexMultisetDef_6, matrixComplexMultisetDef_5, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (((l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = aux_sym_4232 (aux_sym_283 b) l := by
    funext j; simp [aux_sym_4232, aux_sym_283]
  have k : 2 * (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M) =
      aux_sym_822 (aux_sym_283 b).1 ⬝ᵥ aux_sym_822 (aux_sym_283 b).2 + (fun i => 2 * (l i : ℂ) + (aux_sym_283 b).1 i) ⬝ᵥ aux_sym_822 (aux_sym_283 b).2 := by
    simp only [dotProduct, aux_sym_4232, aux_sym_822, aux_sym_283, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have k' : (aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) =
      aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ z + aux_sym_4232 (aux_sym_283 b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  simp only [aux_sym_8395]
  rw [e, complexDef_561, term, ← eq_of_complex_lem_376, mul_left_comm, ← eq_of_complex_lem_376, ex, k']
  congr 2
  linear_combination (Real.pi * I : ℂ) * k

theorem eq_of_complex_lem_863 (z : Fin g → ℂ) (b : aux_sym_6119 (Fin g) M) :
    matrixComplexMultisetDef_6 0 M Ω z b = complexDef_561 b * matrixComplexSumDef_19 Ω (aux_sym_283 b) z := by
  rw [sum_eq_of_complex_multiset_lem, matrixComplexSumDef_19]
  simp [auxDef_3497]

theorem aux_eq_lem_11626 (j : Fin g) (b : aux_sym_6119 (Fin g) M) :
    matrixComplexMultisetDef_6 {j} M Ω 0 b = complexDef_561 b * aux_sym_3864 Ω (aux_sym_283 b) (some j) := by
  rw [sum_eq_of_complex_multiset_lem, aux_sym_2515]
  congr 1
  refine tsum_congr fun l => ?_
  simp [auxDef_3497, aux_sym_4232, aux_sym_283, aux_eq_lem_5886]

theorem eq_of_option_lem_79 (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (j : Option (Fin g)) :
    aux_sym_3864 Ω (a + aux_sym_5846 l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (aux_sym_5846 l)) * aux_sym_3864 Ω a j := by
  rw [aux_sym_2515, aux_sym_2515, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (aux_sym_4232 a n) * term Ω a n),
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : aux_sym_4232 (a + aux_sym_5846 l) n = aux_sym_4232 a (n + l.1) := by
    funext i; simp [aux_sym_4232, aux_sym_5846]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + aux_sym_5846 l).1 i) ⬝ᵥ aux_sym_822 (a + aux_sym_5846 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (aux_sym_5846 l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ aux_sym_822 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, aux_sym_822, aux_sym_5846, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← eq_of_complex_lem_376, ← add_assoc, eq_of_complex_lem_376 _ (2 * _),
    aux_eq_lem_6007, mul_one, add_left_comm]

theorem aux_eq_lem_4780 (h : W.IsSymm) (c a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_79 1 (c + aux_sym_5846 l) (aux_sym_4578 W) a = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym c (aux_sym_5846 l)) * aux_sym_79 1 c (aux_sym_4578 W) a := by
  have e := eq_of_option_lem_80 (Ω := W) (a + c) l none
  rw [aux_eq_lem_4925 h, aux_eq_lem_4925 h] at e
  rw [aux_sym_79, aux_sym_79, ← add_assoc, e, ← mul_assoc, ← mul_assoc, ← aux_sym_6445.aux_lem_32162, ← aux_sym_6445.aux_lem_32162]
  congr 2
  rw [aux_sym_6445.aux_eq_lem_12285, aux_sym_6445.aux_eq_lem_12285, aux_sym_6445.aux_eq_lem_2536 (aux_sym_5846 l) a]
  push_cast
  ring

theorem aux_eq_lem_12293 (T : AuxNs393 (Fin g)) (hM : M ≠ 0) (h₄ : 4 ∣ M) :
    ∃ (s : AuxNs312 g M) (l : aux_sym_6119 (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)), (∀ b,
      T.map (aux_sym_283 b) + aux_decl_185 2 T.aux_sym_8482 = aux_sym_283 (s.map b) + aux_sym_5846 (l b) ∧
      s.phase b = complexDef_561 b * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map (aux_sym_283 b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (aux_sym_283 (s.map b)) (aux_sym_5846 (l b))) / complexDef_561 (s.map b)) ∧
      ∀ b, AuxNs56 (M / 2) (aux_sym_283 b) 0 → AuxNs56 (M / 2) (aux_sym_283 (s.map b)) 0 := by
  have h₂ : Even M := (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄))
  obtain ⟨γ, hγ, hφ⟩ := T.aux_eq_lem_14220
  have h₁ (b : aux_sym_6119 (Fin g) M) : ∃ (b' : aux_sym_6119 (Fin g) M) (l : _), γ.map (aux_sym_283 b) = aux_sym_283 b' + aux_sym_5846 l := by
    obtain ⟨b', l, e⟩ := (((γ.fld_2461 M _ _).2 (aux_lem_13716 hM dvd_rfl b)).trans
      (γ.map_zero.aux_lem_32055 h₂ hM)).aux_lem_27891 hM
    exact ⟨b', l, by simpa [aux_decl_185, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : AuxNs56 1 (γ.map (aux_sym_283 b)) (aux_sym_283 (σ b)) := ⟨l b, by simp [hσ, aux_decl_185]⟩
  refine ⟨⟨σ, fun b => complexDef_561 b * γ.phase (aux_sym_283 b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (aux_sym_283 (σ b)) (aux_sym_5846 (l b))) /
    complexDef_561 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, l,
      fun b => ⟨by rw [← hγ, hσ], by dsimp only; rw [hφ]⟩, fun b hb => ?_⟩
  · obtain ⟨b', e⟩ := γ.aux_exists_lem_553 hM h₂ (aux_lem_13716 hM dvd_rfl b)
    exact ⟨b', aux_eq_lem_13626 ((h₃ b').symm.trans e)⟩
  · have k (b : aux_sym_6119 (Fin g) M) : complexDef_561 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, aux_eq_lem_14490, one_pow]
    have k' : γ.phase (aux_sym_283 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, aux_sym_6445.aux_sym_10726, ← aux_decl_185, γ.aux_sym_757 M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, aux_lem_30497 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.fld_2461 4 _ _).1 (hq.trans (γ.map_zero.aux_lem_32055 (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.aux_sym_339 two_ne_zero (one_dvd 2)).trans ((γ.fld_2461 2 _ _).2 hc)⟩
  · have hM2 : M / 2 ≠ 0 := by omega
    have hE : Even (M / 2) := even_iff_two_dvd.2 (Nat.dvd_div_of_mul_dvd (by simpa using h₄))
    exact ((h₃ b).symm.aux_sym_339 hM2 (one_dvd _)).trans
      (((γ.fld_2461 (M / 2) _ _).2 hb).trans (γ.map_zero.aux_lem_32055 hE hM2))

theorem aux_iff_lem_935 (hM : 0 < M) (h₂ : 2 ∣ M) (b : aux_sym_6119 (Fin g) M) :
    (∀ j, Even (b.1 j : ℕ) ∧ Even (b.2 j : ℕ)) ↔ AuxNs56 (M / 2) (aux_sym_283 b) 0 := by
  obtain ⟨k, rfl⟩ := h₂
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show 2 * k / 2 = k by omega]
  constructor
  · intro h
    refine ⟨(fun j => ((b.1 j : ℕ) / 2 : ℕ), fun j => ((b.2 j : ℕ) / 2 : ℕ)), ?_⟩
    have e (x : ℕ) (hx : Even x) : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (((x / 2 : ℕ) : ℤ) : ℝ) := by
      have h2 : ((x / 2 : ℕ) : ℝ) * 2 = x := by exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.1 hx)
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ← h2]
      field_simp
    ext j
    · simpa [aux_sym_283, aux_decl_185, aux_sym_5846] using e _ (h j).1
    · simpa [aux_sym_283, aux_decl_185, aux_sym_5846] using e _ (h j).2
  · rintro ⟨l, hl⟩ j
    have e (x : ℕ) (m : ℤ) (hx : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (m : ℝ)) : Even x := by
      have h1 : (x : ℝ) = 2 * m := by
        push_cast at hx
        field_simp at hx
        linarith
      have h2 : (x : ℤ) = 2 * m := by exact_mod_cast h1
      exact Int.even_coe_nat x |>.1 ⟨m, by omega⟩
    exact ⟨e _ (l.1 j) (by simpa [aux_sym_283, aux_decl_185, aux_sym_5846] using congrFun (congrArg Prod.fst hl) j),
      e _ (l.2 j) (by simpa [aux_sym_283, aux_decl_185, aux_sym_5846] using congrFun (congrArg Prod.snd hl) j)⟩

def matrixComplexDef_159 (T : AuxNs393 (Fin g)) (Ω W : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : ℂ :=
  aux_sym_822 (T.map a).1 ⬝ᵥ aux_sym_5201 W (T.map a) - aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a

theorem eq_of_matrix_complex_lem_180 (h_step_54887 : Ω.IsSymm) (hW : W.IsSymm) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, aux_sym_5201 W (T.map a) = A *ᵥ aux_sym_5201 Ω a) {a a' : V (Fin g)} (ha : aux_sym_5201 Ω a' = I • aux_sym_5201 Ω a) :
    matrixComplexDef_159 T Ω W a' = -matrixComplexDef_159 T Ω W a := by
  let β : V (Fin g) → V (Fin g) → ℂ := fun x y => aux_sym_822 (T.map x).1 ⬝ᵥ aux_sym_5201 W (T.map y) - aux_sym_822 x.1 ⬝ᵥ aux_sym_5201 Ω y
  have hβ (x y : V (Fin g)) : β x y = (aux_sym_822 (T.map x).1 ᵥ* A - aux_sym_822 x.1) ⬝ᵥ aux_sym_5201 Ω y := by
    simp only [β, hA, dotProduct_mulVec, sub_dotProduct]
  have hsym (x y : V (Fin g)) : β x y = β y x := by
    simp only [β]
    rw [aux_eq_lem_1677 hW (T.map x) (T.map y), aux_eq_lem_1677 h_step_54887 x y, T.sym_map]
    ring
  calc matrixComplexDef_159 T Ω W a' = β a' a' := rfl
    _ = (aux_sym_822 (T.map a').1 ᵥ* A - aux_sym_822 a'.1) ⬝ᵥ (I • aux_sym_5201 Ω a) := by rw [hβ, ha]
    _ = I * β a' a := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = I * β a a' := by rw [hsym]
    _ = I * ((aux_sym_822 (T.map a).1 ᵥ* A - aux_sym_822 a.1) ⬝ᵥ (I • aux_sym_5201 Ω a)) := by rw [hβ, ha]
    _ = I * (I * β a a) := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = -matrixComplexDef_159 T Ω W a := by rw [← mul_assoc, I_mul_I, neg_one_mul]; rfl

section aux_sym_4778
variable {s : AuxNs312 g M} {l : aux_sym_6119 (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)}
  (hs : ∀ b, T.map (aux_sym_283 b) + aux_decl_185 2 T.aux_sym_8482 = aux_sym_283 (s.map b) + aux_sym_5846 (l b) ∧
      s.phase b = complexDef_561 b * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map (aux_sym_283 b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (aux_sym_283 (s.map b)) (aux_sym_5846 (l b))) / complexDef_561 (s.map b))
include hs

theorem aux_lem_30754 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) (a : V (Fin g)) (b : aux_sym_6119 (Fin g) M) :
    matrixComplexMultisetDef_6 0 M Ω (aux_sym_5201 Ω a) b =
      κ * s.phase b * ex (matrixComplexDef_159 T Ω W a) * matrixComplexMultisetDef_6 0 M W (aux_sym_5201 W (T.map a)) (s.map b) := by
  have e := h.aux_lem_30529 (aux_sym_283 b) a
  rw [(hs b).1, aux_eq_lem_4780 hW.1, aux_eq_lem_12368 hW.1, aux_eq_lem_12368 h_step_54887.1] at e
  have hq : ex (matrixComplexDef_159 T Ω W a) * ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a) = ex (aux_sym_822 (T.map a).1 ⬝ᵥ aux_sym_5201 W (T.map a)) := by
    rw [← eq_of_complex_lem_376, matrixComplexDef_159, sub_add_cancel]
  rw [← hq] at e
  have n0 : complexDef_561 (s.map b) ≠ 0 := aux_sym_6445.aux_ne_zero_lem_866 _
  rw [eq_of_complex_lem_863, eq_of_complex_lem_863, (hs b).2]
  apply mul_left_cancel₀ (ne_zero_of_complex_lem_37 (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a))
  field_simp
  linear_combination (complexDef_561 b) * e

theorem aux_eq_lem_13149 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) (b : aux_sym_6119 (Fin g) M) :
    matrixComplexDef_138 M Ω b = κ * s.null W b := by
  have p0 (X : Matrix (Fin g) (Fin g) ℂ) : aux_sym_5201 X (0 : V (Fin g)) = 0 := by
    funext i; simp [aux_sym_5201, aux_sym_822, mulVec, dotProduct]
  have e := aux_lem_30754 hs h h_step_54887 hW 0 b
  rw [map_zero, p0, p0, matrixComplexDef_159, map_zero, p0, p0, dotProduct_zero, sub_zero, aux_eq_lem_5886,
    mul_one] at e
  rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196, e, AuxNs312.null, matrixComplexDef_138,
    eq_of_matrix_complex_lem_196]
  ring

theorem sum_eq_of_matrix_complex_lem_7 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, aux_sym_5201 W (T.map a) = A *ᵥ aux_sym_5201 Ω a) (e : aux_sym_6119 (Fin g) M) (j : Fin g) :
    matrixComplexMultisetDef_6 {j} M Ω 0 e = κ * s.phase e * ∑ i, matrixComplexMultisetDef_6 {i} M W 0 (s.map e) * A i j := by
  have n0 : complexDef_561 (s.map e) ≠ 0 := aux_sym_6445.aux_ne_zero_lem_866 _
  rw [aux_eq_lem_11626, h.sum_lem_163 h_step_54887 hW hA, (hs e).1]
  simp only [eq_of_option_lem_79, aux_eq_lem_11626, (hs e).2, mul_assoc, ← Finset.mul_sum]
  field_simp

theorem eq_of_matrix_complex_lem_152 (h : T.AuxNs4634 Ω W κ) (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, aux_sym_5201 W (T.map a) = A *ᵥ aux_sym_5201 Ω a) (c : aux_sym_6119 (Fin g) M × aux_sym_6119 (Fin g) M) (z : Fin g → ℂ) :
    matrixComplexMultisetDef_6 0 M Ω z c.1 * matrixComplexMultisetDef_6 0 M Ω (I • z) c.2 = κ ^ 2 * s.phase c.1 * s.phase c.2 *
      (matrixComplexMultisetDef_6 0 M W (A *ᵥ z) (s.map c.1) * matrixComplexMultisetDef_6 0 M W (I • (A *ᵥ z)) (s.map c.2)) := by
  obtain ⟨P, hP⟩ := h_step_54887.aux_lem_29120
  obtain ⟨a, rfl⟩ : ∃ a, aux_sym_5201 Ω a = z := ⟨P.symm z, by rw [← hP]; exact P.apply_symm_apply z⟩
  obtain ⟨a', ha'⟩ : ∃ a', aux_sym_5201 Ω a' = I • aux_sym_5201 Ω a := ⟨P.symm _, by rw [← hP]; exact P.apply_symm_apply _⟩
  have e1 := aux_lem_30754 hs h h_step_54887 hW a c.1
  have e2 := aux_lem_30754 hs h h_step_54887 hW a' c.2
  rw [hA] at e1
  rw [hA, ha', mulVec_smul] at e2
  have k : ex (matrixComplexDef_159 T Ω W a) * ex (matrixComplexDef_159 T Ω W a') = 1 := by
    rw [eq_of_matrix_complex_lem_180 h_step_54887.1 hW.1 hA ha', ← eq_of_complex_lem_376, add_neg_cancel, aux_eq_lem_5886]
  rw [e1, e2]
  linear_combination (κ ^ 2 * s.phase c.1 * s.phase c.2 * matrixComplexMultisetDef_6 0 M W (A *ᵥ aux_sym_5201 Ω a) (s.map c.1) *
    matrixComplexMultisetDef_6 0 M W (I • (A *ᵥ aux_sym_5201 Ω a)) (s.map c.2)) * k

end aux_sym_4778

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs3737
