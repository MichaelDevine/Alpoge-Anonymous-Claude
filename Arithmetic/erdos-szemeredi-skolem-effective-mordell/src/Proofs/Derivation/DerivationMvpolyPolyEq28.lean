module
public import Proofs.MvPolynomial.MvpolyPolyDet
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem aux_eq_lem_14065 {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

theorem aux_eq_lem_7156 {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := aux_eq_lem_14065 (p := p) (R := R) (n : ℤ)
  simpa using h

theorem mvpoly_eq_lem_143 {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    pderiv 0 (expand p f) = (p : MvPolynomial (Fin 2) R) * X 0 ^ (p - 1) * expand p (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
  | mul_X f n ih =>
    by_cases h : n = 0
    · subst h
      simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul] <;> ring
    · simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul, pderiv_X,
        Pi.single_apply, h] <;> ring

theorem mvpoly_eq_of_ring_hom_lem_16 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2)
    (f : MvPolynomial (Fin 2) R) : pderiv i (map φ f) = map φ (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f n ih =>
    by_cases h : n = i
    · subst h
      simp [Derivation.leibniz, ih]
    · simp [Derivation.leibniz, ih, pderiv_X, Pi.single_apply, h]

theorem mvpoly_eq_zero_lem_14 (i : Fin 2) (f : aux_sym_7579 p) : pderiv i (f ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem eq_of_mvpoly_lem_183 {S : Type*} [CommRing S] [CharP S p] (f : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom S) (expand p f) = map (Int.castRingHom S) f ^ p := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [expand_C, map_C, eq_intCast, ← C_pow, aux_eq_lem_14065]
  | add f g hf hg => simp only [map_add, hf, hg, add_pow_char]
  | mul_X f n ih => simp only [map_mul, expand_X, ih, map_pow, map_X, mul_pow]

theorem mvpoly_eq_lem_44 (Ψ : MvPolynomial (Fin 2) ℤ) :
    (p : MvPolynomial (Fin 2) ℤ) * mvpolyCoeffSumDef_31 p Ψ = expand p Ψ - Ψ ^ p := by
  set F := expand p Ψ - Ψ ^ p with hF
  have hdvd : ∀ m, (p : ℤ) ∣ F.coeff m := by
    intro m
    have h0 : map (Int.castRingHom (ZMod p)) F = 0 := by
      rw [hF, map_sub, map_pow, eq_of_mvpoly_lem_183, sub_self]
    have h1 := congrArg (fun q : MvPolynomial (Fin 2) (ZMod p) => q.coeff m) h0
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, eq_intCast] at h1
    exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mp h1
  rw [mvpolyCoeffSumDef_31, ← hF, Finset.mul_sum]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, C_mul_monomial, Int.mul_ediv_cancel' (hdvd m)]

theorem mvpoly_eq_lem_18 (Ψ : MvPolynomial (Fin 2) ℤ) :
    pderiv 0 (mvpolyDef_50 p Ψ) = X 0 ^ (p - 1) * pderiv 0 (mvpolyDef_159 p Ψ) ^ p - mvpolyDef_159 p Ψ ^ (p - 1) * pderiv 0 (mvpolyDef_159 p Ψ) := by
  have hp0 : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p]
    exact fun h => (Fact.out : p.Prime).ne_zero (by exact_mod_cast (C_eq_zero.mp h))
  have aux_sym_5944 : pderiv 0 (mvpolyCoeffSumDef_31 p Ψ) = X 0 ^ (p - 1) * expand p (pderiv 0 Ψ) - Ψ ^ (p - 1) * pderiv 0 Ψ := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (pderiv 0) (mvpoly_eq_lem_44 (p := p) Ψ)
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, pderiv_C_mul, map_natCast, map_sub,
      mvpoly_eq_lem_143, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    rw [h]
    ring
  simp only [mvpolyDef_50, mvpolyDef_159, mvpoly_eq_of_ring_hom_lem_16, aux_sym_5944, map_sub, map_mul, map_pow, map_X, eq_of_mvpoly_lem_183]

theorem mvpoly_poly_lem_62 (b : ℕ) (u v : aux_sym_7579 p) :
    mvpolyPolySumDef_10 p b (Polynomial.C u * Polynomial.X + Polynomial.C v) =
      Polynomial.C (pderiv 0 u) * Polynomial.X +
        Polynomial.C (pderiv 0 v - C (b : aux_sym_7328 p) * X 1 ^ p * X 0 ^ (p - 1) * u) := by
  have hsum : (Polynomial.C u * Polynomial.X + Polynomial.C v).sum
      (fun j q => Polynomial.monomial j (pderiv 0 q)) =
      Polynomial.C (pderiv 0 u) * Polynomial.X + Polynomial.C (pderiv 0 v) := by
    rw [Polynomial.sum_add_index _ _ (fun j q => Polynomial.monomial j (pderiv 0 q)) (fun _ => by simp)
      (fun _ _ _ => by simp [map_add]), Polynomial.C_mul_X_eq_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_C_index (by simp)]
    simp only [← Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_zero_left]
  rw [mvpolyPolySumDef_10, hsum]
  simp [Polynomial.C_sub, Polynomial.C_mul] <;> ring

theorem of_mvpoly_lem_313 {a b d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Ψ d) :
    (mvpolyDef_159 p Ψ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) d := by
  intro m hm
  rw [mvpolyDef_159, MvPolynomial.coeff_map] at hm
  apply hΨ
  intro h0
  rw [h0, map_zero] at hm
  exact hm rfl

theorem mvpoly_lem_15 {a b δ : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} (hΨ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Ψ δ) :
    (a : aux_sym_7579 p) * X 0 ^ p * pderiv 0 (mvpolyDef_159 p Ψ) ^ p + (b : aux_sym_7579 p) * X 1 ^ p * pderiv 1 (mvpolyDef_159 p Ψ) ^ p =
      (δ : aux_sym_7579 p) * mvpolyDef_159 p Ψ ^ p := by
  have h := (of_mvpoly_lem_313 (p := p) hΨ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, aux_sym_5167.AuxNs191.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, aux_eq_lem_7156] at h2
  linear_combination h2

theorem aux_lem_21546 : mvpolyPolyZmodDef_3 := by
  intro p _ a b δ Ψ
  have hc := mvpoly_eq_lem_18 (p := p) Ψ
  have aux_sym_5406 : mvpolyDef_159 p Ψ ^ p = mvpolyDef_159 p Ψ ^ (p - 1) * mvpolyDef_159 p Ψ := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hB : ∀ f : aux_sym_7579 p, pderiv 0 (C (b : aux_sym_7328 p) * X 1 ^ p * f) = C (b : aux_sym_7328 p) * X 1 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, mvpoly_eq_zero_lem_14, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  have hA : ∀ f : aux_sym_7579 p, pderiv 0 (C (a : aux_sym_7328 p) * X 0 ^ p * f) = C (a : aux_sym_7328 p) * X 0 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, mvpoly_eq_zero_lem_14, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  refine ⟨?_, fun hΨ l m => ?_⟩
  · rw [mvpolyPolyDef_21, mvpoly_poly_lem_62, mvpoly_eq_zero_lem_14, hB, hc]
    simp only [map_zero, zero_mul, zero_add]
    rw [← Polynomial.C_neg]
    congr 1
    ring
  · set l' : aux_sym_7579 p := C (algebraMap (ZMod p) (aux_sym_7328 p) l) with hl
    set m' : aux_sym_7579 p := C (algebraMap (ZMod p) (aux_sym_7328 p) m) with hm
    have hD : mvpolyPolyAlgHomDef_35 p a b l m Ψ = Polynomial.C (l' * pderiv 0 (mvpolyDef_159 p Ψ) ^ p + m' * pderiv 1 (mvpolyDef_159 p Ψ) ^ p) *
        Polynomial.X + Polynomial.C (l' * (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Ψ) -
          m' * (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Ψ)) := by
      simp only [mvpolyPolyAlgHomDef_35, mvpolyPolyDef_21, mvpolyPolyDef_38, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub]
      ring
    have hu : pderiv 0 (l' * pderiv 0 (mvpolyDef_159 p Ψ) ^ p + m' * pderiv 1 (mvpolyDef_159 p Ψ) ^ p) = 0 := by
      simp only [map_add, Derivation.leibniz, mvpoly_eq_zero_lem_14, hl, hm, pderiv_C, smul_zero, add_zero]
    have aux_sym_6589 : pderiv 0 (l' * (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Ψ) - m' * (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Ψ)) =
        l' * (C (b : aux_sym_7328 p) * X 1 ^ p * pderiv 0 (mvpolyDef_50 p Ψ)) - m' * (C (a : aux_sym_7328 p) * X 0 ^ p * pderiv 0 (mvpolyDef_50 p Ψ)) := by
      simp only [map_sub, Derivation.leibniz, hl, hm, pderiv_C, mvpoly_eq_zero_lem_14, smul_zero, add_zero, zero_add,
        smul_eq_mul]
      ring
    have hE : C (a : aux_sym_7328 p) * X 0 ^ p * pderiv 0 (mvpolyDef_159 p Ψ) ^ p + C (b : aux_sym_7328 p) * X 1 ^ p * pderiv 1 (mvpolyDef_159 p Ψ) ^ p =
        C (δ : aux_sym_7328 p) * mvpolyDef_159 p Ψ ^ p := by
      simpa only [map_natCast] using mvpoly_lem_15 (p := p) hΨ
    refine ⟨-(l' * (C (b : aux_sym_7328 p) * X 1 ^ p) * pderiv 0 (mvpolyDef_159 p Ψ)) +
      m' * (C (a : aux_sym_7328 p) * X 0 ^ p) * pderiv 0 (mvpolyDef_159 p Ψ) - m' * X 0 ^ (p - 1) * C (δ : aux_sym_7328 p) * mvpolyDef_159 p Ψ, ?_⟩
    rw [hD, mvpoly_poly_lem_62, hu, aux_sym_6589, hc]
    simp only [map_zero, zero_mul, zero_add]
    congr 1
    linear_combination (-(m' * X 0 ^ (p - 1))) * hE - m' * X 0 ^ (p - 1) * C (δ : aux_sym_7328 p) * aux_sym_5406

end

end aux_sym_5167.AuxNs191.aux_sym_9507
