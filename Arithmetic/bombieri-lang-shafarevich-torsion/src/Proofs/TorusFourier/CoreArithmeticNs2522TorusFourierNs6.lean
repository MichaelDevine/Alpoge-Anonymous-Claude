import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44
import Proofs.ComplexAnalytic.KAbsNeZero

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def TorusFourierNs6 (Λ : AddSubgroup (V ν)) (b : V ν) : Prop := ∀ l ∈ Λ, ∃ n : ℤ, sym b l = n

theorem torus_fourier_exists_lem_2 {x : V ν} (h : ∀ l, ∃ n : ℤ, sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) x = n) : ∃ l, x = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [sym, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn (0, Pi.single i 1)
  · simpa [sym, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem torus_fourier_mem_lem {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = polynomial_rings_ne_zero_of_matrix_abs_lem l) {x : V ν}
    (h : ∀ b, TorusFourierNs6 Λ b → ∃ n : ℤ, sym b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ := torus_fourier_exists_lem_2 fun l => h _ fun y hy => (hΛ y hy).elim fun l' e => ⟨_, e ▸ PolynomialRingsNs1402.matrix_linear_eq_lem_4696 l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' polynomial_rings_ne_zero_of_matrix_abs_lem PolynomialRingsNs1402.matrix_linear_lt_lem_124)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) : (∃ n : ℤ, sym (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (polynomial_rings_ne_zero_of_matrix_abs_lem l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i, l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1, 0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [sym, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem torus_fourier_prop_lem_2 {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = polynomial_rings_ne_zero_of_matrix_abs_lem l) (b : MatrixLinearNs1568 ν 2) :
    TorusFourierNs6 Λ ((16 : ℝ) • IsConvexMeasureExistsPred2 b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [PolynomialRingsNs1402.witt_eq_of_prime_lem_20, smul_smul, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_4696]
  generalize (PolynomialRingsNs1402.up b).1 ⬝ᵥ l.2 - (PolynomialRingsNs1402.up b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem TorusFourierNs6.add {Λ : AddSubgroup (V ν)} {b b' : V ν} (h : TorusFourierNs6 Λ b) (h' : TorusFourierNs6 Λ b') : TorusFourierNs6 Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [PolynomialRingsNs1402.matrix_linear_eq_lem_10454, e, e', Int.cast_add]⟩

theorem torus_fourier_mem_of_matrix_lem {Ω : Matrix ν ν ℂ} (h : MatrixLinearNs1282 Ω) {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = polynomial_rings_ne_zero_of_matrix_abs_lem l)
    {a a' : V ν} {c : ℂ} (k : ∀ t, TorusFourierNs6 Λ ((16 : ℝ) • t) →
      mvpoly_poly_eq_lem_4 1 t (CoreArithmeticNs1748 Ω) ((16 : ℝ) • a) = c * mvpoly_poly_eq_lem_4 1 t (CoreArithmeticNs1748 Ω) ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : V ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.complex_analytic_exists_lem (a := (8 : ℝ) • a) (a' := (8 : ℝ) • a') (c := c)
    (funext fun b => by simpa only [CoreArithmeticNs1168.K.suppCoeffDef, e, Pi.smul_apply, smul_eq_mul] using k _ (torus_fourier_prop_lem_2 hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + polynomial_rings_ne_zero_of_matrix_abs_lem ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018]
    norm_num
  have key (t) (ht : TorusFourierNs6 Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * ex ((2 * sym t (polynomial_rings_ne_zero_of_matrix_abs_lem ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.abelian_heights_ne_zero_lem_360 even_two two_ne_zero ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + IsConvexMeasureExistsPred2 b) (smul_add (16 : ℝ) t _ ▸ ht.add (torus_fourier_prop_lem_2 hΛ b))
    have h₂ : mvpoly_poly_eq_lem_4 1 (t + IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) ((16 : ℝ) • a') ≠ 0 := mul_ne_zero (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _) fun z => hb (by
      simp [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, smul_smul, add_assoc, z])
    rw [e', complex_analytic_eq_lem_326 h, mul_left_inj' h₂] at h₁
    rw [← h₁, PolynomialRingsNs1402.matrix_linear_eq_lem_10454, PolynomialRingsNs1402.witt_eq_of_prime_lem_20, PolynomialRingsNs1402.matrix_linear_eq_lem_5380 _ _ (_⁻¹), PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, PolynomialRingsNs1402.matrix_linear_eq_lem_7888 (polynomial_rings_ne_zero_of_matrix_abs_lem _), PolynomialRingsNs1402.matrix_linear_eq_lem_4696]
    generalize (PolynomialRingsNs1402.up b).1 ⬝ᵥ l.2 - (PolynomialRingsNs1402.up b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (PolynomialRingsNs1402.complex_analytic_exists_lem_2 n ?_).symm
    push_cast
    ring
  refine torus_fourier_mem_lem hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [sym]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _))] at h₁
  obtain ⟨n, hn⟩ := complex_analytic_eq_lem_458 (h₁.trans (by simp [sym, ex]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, inv_mul_cancel_left₀ (by norm_num)]

end CoreArithmeticNs2522
