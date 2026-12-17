module
public import Proofs.Derivation.DerivationPowerSeriesCoeff2

@[expose] public section

namespace AuxNs3019

open PowerSeries

private def AuxNs823 (p : (Polynomial ℚ)⟦X⟧) (e : ℤ) : Prop :=
  ∀ m i : ℕ, (m : ℤ) + e < i → (coeff m p).coeff i = 0

private lemma AuxNs823.mono {p : (Polynomial ℚ)⟦X⟧} {e f : ℤ} (hp : AuxNs823 p e) (h : e ≤ f) :
    AuxNs823 p f :=
  fun m i hi => hp m i (by omega)

private lemma AuxNs823.add {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : AuxNs823 p e) (hq : AuxNs823 q e) :
    AuxNs823 (p + q) e := by
  intro m i hi
  rw [map_add, Polynomial.coeff_add, hp m i hi, hq m i hi, add_zero]

private lemma AuxNs823.aux_sym_60 {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : AuxNs823 p e) (hq : AuxNs823 q e) :
    AuxNs823 (p - q) e := by
  intro m i hi
  rw [map_sub, Polynomial.coeff_sub, hp m i hi, hq m i hi, sub_zero]

private lemma AuxNs823.mul {p q : (Polynomial ℚ)⟦X⟧} {e f g : ℤ} (hp : AuxNs823 p e) (hq : AuxNs823 q f)
    (h : e + f ≤ g) : AuxNs823 (p * q) g := by
  intro m i hi
  rw [coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
  by_cases h1 : (x.1 : ℤ) + e < y.1
  · rw [hp _ _ h1, zero_mul]
  · rw [hq x.2 y.2 (by omega), mul_zero]

private lemma AuxNs823.aux_sym_62 : AuxNs823 1 0 := by
  intro m i hi
  rw [coeff_one]
  split_ifs
  · exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma AuxNs823.pow {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : AuxNs823 p e) (n : ℕ) {g : ℤ}
    (h : (n : ℤ) * e ≤ g) : AuxNs823 (p ^ n) g := by
  induction n generalizing g with
  | zero => exact AuxNs823.aux_sym_62.mono (by simpa using h)
  | succ n ih =>
    rw [pow_succ]
    exact (ih le_rfl).mul hp (by push_cast at h ⊢; linarith)

private lemma AuxNs823.poly_lem_157 (q : ℚ) : AuxNs823 (C (Polynomial.C q)) 0 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_C, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma AuxNs823.poly_lem_43 : AuxNs823 (C (Polynomial.X : Polynomial ℚ)) 1 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_X, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma AuxNs823.X : AuxNs823 (X : (Polynomial ℚ)⟦X⟧) (-1) := by
  intro m i hi
  rw [coeff_X]
  split_ifs with hm
  · subst hm
    exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma AuxNs823.aux_lem_224 {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : AuxNs823 p e) :
    AuxNs823 (d⁄dX p) (e + 1) := by
  intro m i hi
  rw [coeff_derivative]
  have hc : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m : ℚ) + 1) := by simp
  rw [hc, Polynomial.coeff_mul_C, hp (m + 1) i (by push_cast; omega), zero_mul]

private lemma AuxNs823.aux_decl_223 (k : ℕ) [k.AtLeastTwo] :
    AuxNs823 (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) 0 := by
  have h : (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) = C (Polynomial.C (OfNat.ofNat k : ℚ)) := by
    rw [map_ofNat Polynomial.C k, map_ofNat C k]
  rw [h]
  exact AuxNs823.poly_lem_157 _

theorem poly_coeff_eq_zero_of_power_series_lem {s r₁ r₀ : ℚ} {ψ : (Polynomial ℚ)⟦X⟧}
    (hψ : ∀ m i, m ≤ i → (coeff m ψ).coeff i = 0) :
    ∀ m i, m ≤ i + 1 → (coeff m (powerSeriesDef_12 (Polynomial.C s) (Polynomial.C r₁)
      (Polynomial.C r₀) Polynomial.X ψ)).coeff i = 0 := by
  have h0 : AuxNs823 ψ (-1) := fun m i hi => hψ m i (by omega)
  have h1 := h0.aux_lem_224
  have h2 := h1.aux_lem_224
  have h3 := h2.aux_lem_224
  have hXs : AuxNs823 (X + C (Polynomial.C s)) 0 :=
    (AuxNs823.X.mono (by norm_num)).add (AuxNs823.poly_lem_157 s)
  have hB : AuxNs823 (X ^ 2 * (X + C (Polynomial.C s)) ^ 2) (-2) :=
    (AuxNs823.X.pow 2 le_rfl).mul (hXs.pow 2 le_rfl) (by norm_num)
  have hu : AuxNs823 (C Polynomial.X * ψ) 0 := AuxNs823.poly_lem_43.mul h0 (by norm_num)
  have hY : AuxNs823 (ψ ^ 2 * (C Polynomial.X * ψ + C (Polynomial.C s)) ^ 2) (-2) :=
    (h0.pow 2 le_rfl).mul ((hu.add (AuxNs823.poly_lem_157 s)).pow 2 le_rfl) (by norm_num)
  have hA : AuxNs823 (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) 2 :=
    ((((AuxNs823.aux_decl_223 2).mul h1 (g := 0) (by norm_num)).mul h3 (by norm_num))).aux_sym_60
      ((AuxNs823.aux_decl_223 3).mul (h2.pow 2 le_rfl) (by norm_num))
  have hR : AuxNs823 ((C Polynomial.X * ψ) ^ 2 + C (Polynomial.C r₁) * (C Polynomial.X * ψ) +
      C (Polynomial.C r₀)) 0 :=
    ((hu.pow 2 (g := 0) (by norm_num)).add
      ((AuxNs823.poly_lem_157 r₁).mul hu (g := 0) (by norm_num))).add (AuxNs823.poly_lem_157 r₀)
  have hR' : AuxNs823 (X ^ 2 + C (Polynomial.C r₁) * X + C (Polynomial.C r₀)) 0 :=
    (((AuxNs823.X.pow 2 (g := 0) (by norm_num)).add
      ((AuxNs823.poly_lem_157 r₁).mul AuxNs823.X (g := 0) (by norm_num))).add
      (AuxNs823.poly_lem_157 r₀))
  have hD : AuxNs823 (powerSeriesDef_12 (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X ψ) (-2) := by
    unfold powerSeriesDef_12
    refine ((hA.mul hB (g := 0) (by norm_num)).mul hY (g := -2) (by norm_num)).add
      (((h1.pow 4 (g := 0) (by norm_num)).mul hR (g := 0) (by norm_num)).mul hB
        (by norm_num)) |>.aux_sym_60 ?_
    exact ((h1.pow 2 (g := 0) (by norm_num)).mul hR' (g := 0) (by norm_num)).mul hY
      (by norm_num)
  intro m i hi
  exact hD m i (by omega)

end AuxNs3019
