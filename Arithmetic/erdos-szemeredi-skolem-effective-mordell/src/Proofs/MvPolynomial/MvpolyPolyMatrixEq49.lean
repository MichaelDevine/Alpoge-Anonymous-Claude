module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem aux_eq_lem_14065 {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

private theorem aux_eq_lem_7156 {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := aux_eq_lem_14065 (p := p) (R := R) (n : ℤ)
  simpa using h

private theorem of_mvpoly_lem_141 {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (mvpolyDef_159 p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [mvpolyDef_159, coeff_map, h0]

private theorem mvpoly_lem_146 {w : Fin 2 → ℕ} {φ : aux_sym_7579 p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem aux_lem_29457 {w : Fin 2 → ℕ} {φ : aux_sym_7579 p} {δ : ℕ} (c : aux_sym_7328 p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem exists_of_mvpoly_zmod_lem {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (AuxNs4987 p l m Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w := by
  have h0 := mvpoly_lem_146 (of_mvpoly_lem_141 (p := p) hΦ) 0
  have h1 := mvpoly_lem_146 (of_mvpoly_lem_141 (p := p) hΦ) 1
  have e0 : aux_sym_5167.AuxNs191.wt a b 0 = a := rfl
  have e1 : aux_sym_5167.AuxNs191.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (aux_lem_29457 _ h0).add (aux_lem_29457 _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : AuxNs4987 p 0 m Φ = C (algebraMap (ZMod p) (aux_sym_7328 p) m) * pderiv 1 (mvpolyDef_159 p Φ) := by simp [AuxNs4987]
      rw [this]
      exact aux_lem_29457 _ h1
    · refine ⟨δ - a, ?_⟩
      have : AuxNs4987 p l 0 Φ = C (algebraMap (ZMod p) (aux_sym_7328 p) l) * pderiv 0 (mvpolyDef_159 p Φ) := by simp [AuxNs4987]
      rw [this]
      exact aux_lem_29457 _ h0

private theorem aux_lem_33386 (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    AuxNs4987 p l m Φ ^ p = C (algebraMap (ZMod p) (aux_sym_7328 p) l) * pderiv 0 (mvpolyDef_159 p Φ) ^ p +
      C (algebraMap (ZMod p) (aux_sym_7328 p) m) * pderiv 1 (mvpolyDef_159 p Φ) ^ p := by
  haveI : CharP (aux_sym_7328 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_7328 p)).injective p
  haveI : CharP (aux_sym_7579 p) p := charP_of_injective_algebraMap (algebraMap (aux_sym_7328 p) (aux_sym_7579 p)).injective p
  rw [AuxNs4987, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (aux_sym_7328 p)),
    ← map_pow (algebraMap (ZMod p) (aux_sym_7328 p)), ZMod.pow_card, ZMod.pow_card]

private theorem mvpoly_lem_131 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Φ δ) :
    (a : aux_sym_7579 p) * X 0 ^ p * pderiv 0 (mvpolyDef_159 p Φ) ^ p + (b : aux_sym_7579 p) * X 1 ^ p * pderiv 1 (mvpolyDef_159 p Φ) ^ p =
      (δ : aux_sym_7579 p) * mvpolyDef_159 p Φ ^ p := by
  haveI : CharP (aux_sym_7328 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_7328 p)).injective p
  haveI : CharP (aux_sym_7579 p) p := charP_of_injective_algebraMap (algebraMap (aux_sym_7328 p) (aux_sym_7579 p)).injective p
  have h := (of_mvpoly_lem_141 (p := p) hΦ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, aux_sym_5167.AuxNs191.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, aux_eq_lem_7156] at h2
  linear_combination h2

private theorem poly_alg_hom_eq_of_mvpoly_lem_2 (a b : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    mvpolyPolyAlgHomDef_35 p a b l m Φ = Polynomial.C (AuxNs4987 p l m Φ ^ p) * Polynomial.X +
      Polynomial.C (C (algebraMap (ZMod p) (aux_sym_7328 p) l) * (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Φ) -
        C (algebraMap (ZMod p) (aux_sym_7328 p) m) * (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Φ)) := by
  rw [aux_lem_33386, mvpolyPolyAlgHomDef_35, mvpolyPolyDef_21, mvpolyPolyDef_38]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

private theorem poly_alg_hom_eq_of_mvpoly_lem_7 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) Φ δ) (l m l' m' : ZMod p) :
    Polynomial.C (AuxNs4987 p l m Φ ^ p) * mvpolyPolyAlgHomDef_35 p a b l' m' Φ = Polynomial.C (AuxNs4987 p l' m' Φ ^ p) * mvpolyPolyAlgHomDef_35 p a b l m Φ +
      Polynomial.C (mvpolyDef_159 p Φ ^ p * (mvpolyDef_50 p Φ * (C (algebraMap (ZMod p) (aux_sym_7328 p) l') * C (algebraMap (ZMod p) (aux_sym_7328 p) m) -
        C (algebraMap (ZMod p) (aux_sym_7328 p) l) * C (algebraMap (ZMod p) (aux_sym_7328 p) m')) * (δ : aux_sym_7579 p))) := by
  have E := mvpoly_lem_131 (p := p) hΦ
  have hR : AuxNs4987 p l m Φ ^ p * (C (algebraMap (ZMod p) (aux_sym_7328 p) l') * (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Φ) -
        C (algebraMap (ZMod p) (aux_sym_7328 p) m') * (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Φ)) =
      AuxNs4987 p l' m' Φ ^ p * (C (algebraMap (ZMod p) (aux_sym_7328 p) l) * (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Φ) -
        C (algebraMap (ZMod p) (aux_sym_7328 p) m) * (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Φ)) +
      mvpolyDef_159 p Φ ^ p * (mvpolyDef_50 p Φ * (C (algebraMap (ZMod p) (aux_sym_7328 p) l') * C (algebraMap (ZMod p) (aux_sym_7328 p) m) -
        C (algebraMap (ZMod p) (aux_sym_7328 p) l) * C (algebraMap (ZMod p) (aux_sym_7328 p) m')) * (δ : aux_sym_7579 p)) := by
    rw [aux_lem_33386, aux_lem_33386]
    simp only [map_natCast]
    linear_combination (mvpolyDef_50 p Φ * (C (algebraMap (ZMod p) (aux_sym_7328 p) l') * C (algebraMap (ZMod p) (aux_sym_7328 p) m) -
        C (algebraMap (ZMod p) (aux_sym_7328 p) l) * C (algebraMap (ZMod p) (aux_sym_7328 p) m'))) * E
  rw [poly_alg_hom_eq_of_mvpoly_lem_2 a b l m, poly_alg_hom_eq_of_mvpoly_lem_2 a b l' m']
  have hC := congrArg (Polynomial.C : aux_sym_7579 p → aux_sym_1448 p) hR
  simp only [map_mul, map_add, map_sub] at hC ⊢
  linear_combination hC

private theorem of_poly_lem_82 {a b r w' : ℕ} {h u u' t : aux_sym_7579 p} {om aux_sym_5885 Q : aux_sym_1448 p}
    (hu' : u'.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w') (hrel : IsRelPrime u' h)
    (heq : Polynomial.C u * aux_sym_5885 = Polynomial.C u' * om + Polynomial.C (h ^ p * t))
    (hQ : polyFinsetSumDef_2 p a b h om r Q) : polyFinsetSumDef_2 p a b h aux_sym_5885 r Q := by
  haveI : DecompositionMonoid (aux_sym_7579 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (aux_sym_7579 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (aux_sym_7579 p); exact inferInstance)
  obtain ⟨s, w, n, c, hs, h_step_45126, hdvd, h_step_1917⟩ := hQ
  obtain ⟨y, hy⟩ : ∃ y : aux_sym_7579 p, y = -(h ^ p * t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ → aux_sym_7579 p, ∀ j i, d j i = u ^ i * y ^ (j - i) * (j.choose i : aux_sym_7579 p) :=
    ⟨_, fun _ _ => rfl⟩
  have aux_sym_4200 : ∀ j ∈ Finset.range (n + 1), (Polynomial.C u' * om) ^ j =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * aux_sym_5885 ^ i := by
    intro j hj
    have hjn : j < n + 1 := Finset.mem_range.1 hj
    have e1 : Polynomial.C u' * om = Polynomial.C u * aux_sym_5885 + Polynomial.C y := by
      rw [heq, hy, map_neg]
      ring
    rw [e1]
    calc (Polynomial.C u * aux_sym_5885 + Polynomial.C y) ^ j
        = ∑ i ∈ Finset.range (j + 1), (Polynomial.C u * aux_sym_5885) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : aux_sym_1448 p) := add_pow _ _ _
      _ = ∑ i ∈ Finset.range (n + 1), (Polynomial.C u * aux_sym_5885) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : aux_sym_1448 p) := by
          apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
          intro i _ hi
          rw [Finset.mem_range, not_lt] at hi
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      _ = ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * aux_sym_5885 ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hd, map_mul, map_pow, map_natCast]
          ring
  refine ⟨u' ^ n * s, n • w' + w, n, fun i => ∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i,
    (hu'.pow n).mul hs, hrel.pow_left.mul_left h_step_45126, ?_, ?_⟩
  · intro i
    apply Finset.dvd_sum
    intro j _
    by_cases hij : i ≤ j
    · have hpy : y ^ (j - i) = h ^ (p * (j - i)) * (-t) ^ (j - i) := by
        rw [hy, ← mul_neg, mul_pow, pow_mul]
      have hle : r - p * i ≤ (r - p * j) + p * (j - i) := by
        have e : p * (j - i) + p * i = p * j := by rw [← mul_add, Nat.sub_add_cancel hij]
        omega
      refine (pow_dvd_pow h hle).trans ?_
      rw [pow_add]
      have e2 : c j * u' ^ (n - j) * d j i =
          c j * h ^ (p * (j - i)) * (u' ^ (n - j) * u ^ i * (-t) ^ (j - i) * (j.choose i : aux_sym_7579 p)) := by
        rw [hd, hpy]
        ring
      rw [e2]
      exact (mul_dvd_mul (hdvd j) (dvd_refl _)).mul_right _
    · have aux_sym_7858 : (j.choose i : aux_sym_7579 p) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hd, aux_sym_7858, mul_zero, mul_zero]
      exact dvd_zero _
  · calc Polynomial.C (u' ^ n * s) * Q = Polynomial.C (u' ^ n) * (Polynomial.C s * Q) := by
          rw [map_mul]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j * u' ^ (n - j)) * (Polynomial.C u' * om) ^ j := by
          rw [h_step_1917, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have aux_sym_755 : u' ^ n = u' ^ (n - j) * u' ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
          rw [aux_sym_755]
          simp only [map_mul, map_pow, mul_pow]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (c j * u' ^ (n - j) * d j i) * aux_sym_5885 ^ i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [aux_sym_4200 j hj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul Polynomial.C (c j * u' ^ (n - j)) (d j i)]
          ring
      _ = ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i) * aux_sym_5885 ^ i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]

theorem aux_lem_2126 : mvpolyZmodPrimeDef_4 := by
  intro p _ a b δ r Φ l m l' m' Q hD _ _ _ _ h_step_49645 hab' hQ
  obtain ⟨w', hw'⟩ := exists_of_mvpoly_zmod_lem (p := p) hD.iso hab'
  exact of_poly_lem_82 (hw'.pow p) h_step_49645.pow_left (poly_alg_hom_eq_of_mvpoly_lem_7 hD.iso l m l' m') hQ

end aux_sym_5167.AuxNs191.aux_sym_9507
