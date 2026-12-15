module
public import Proofs.PolynomialRings.WittSubspaceWeightsNs4MvpolyPoly104
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3
public import Proofs.WittSubspace.WittSubspaceNs38Bounded2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38.ConvexMeasureNs528
open PlacedTensorLiouville MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

section Calculus
variable {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} {q q' : Polynomial (MvPolynomial σ ℤ)}

theorem mvpoly_poly_le_lem_296 (h : Bounded2 a P) (hab : a ≤ b) : Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

theorem mvpoly_poly_le_lem_90 : Bounded2 a (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem mvpoly_poly_eq_lem_34 : Bounded2 a (1 : MvPolynomial σ ℤ) := ⟨by simp, mvpoly_poly_prod_le_lem_10.le.trans Nat.one_le_two_pow⟩

theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (mvpoly_poly_supp_eq_zero_lem_6 (Finsupp.single i 1) 1).le.trans (by norm_num)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (h : Bounded2 a P) (h' : Bounded2 b Q) : Bounded2 (a + b) (P * Q) :=
  (polynomial_rings_lt_lem_240 σ 2 a b P Q le_rfl).2.2.2.1 h h'

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 (h : Bounded2 a P) {k n : ℕ} (hk : k ≤ n) : Bounded2 (a * n) (P ^ k) := by
  refine mvpoly_poly_le_lem_296 ?_ (Nat.mul_le_mul_left a hk)
  clear hk
  induction k with
  | zero => exact pow_zero P ▸ mvpoly_poly_eq_lem_34
  | succ k ih => exact pow_succ P k ▸ polynomial_rings_prop_of_mvpoly_poly_lem_300 ih h

theorem prod_mem_of_mvpoly_poly_lem_12 {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i, Bounded2 a (f i)) {n : ℕ}
    (hn : t.card ≤ n) : Bounded2 (a * n) (∏ i ∈ t, f i) := by
  classical
  refine mvpoly_poly_le_lem_296 ?_ (Nat.mul_le_mul_left a hn)
  clear hn
  induction t using Finset.induction_on with
  | empty => exact mvpoly_poly_eq_lem_34
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add_one, add_comm]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (h i) ih

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ : Type} (e : σ → τ) (h : Bounded2 a P) : Bounded2 (2 * a) (rename e P) := by
  rw [rename_eq_aeval]
  exact mvpoly_poly_le_lem_296 ((polynomial_rings_lt_lem_240 σ 2 a 1 P P le_rfl).2.2.2.2.2 τ (X ∘ e) h fun i => mvpoly_poly_inj_le_lem_8 (e i))
    (by omega)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_250 (h : PolynomialRingsNs1488 a q) (hab : a ≤ b) : PolynomialRingsNs1488 b q :=
  ⟨h.1.trans hab, fun k => mvpoly_poly_le_lem_296 (h.2 k) hab⟩

theorem mvpoly_poly_coeff_le_lem_94 (h : Bounded2 a P) : PolynomialRingsNs1488 a (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [h, mvpoly_poly_le_lem_90]

theorem mvpoly_poly_prop_lem_186 : PolynomialRingsNs1488 1 (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [mvpoly_poly_eq_lem_34, mvpoly_poly_le_lem_90]

theorem poly_prop_of_mvpoly_lem_14 (h : Bounded2 a P) (h' : PolynomialRingsNs1488 b q) : PolynomialRingsNs1488 (a + b) (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le P q).trans (h'.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 h (h'.2 k)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_614 (h : PolynomialRingsNs1488 a q) (h' : PolynomialRingsNs1488 b q') : PolynomialRingsNs1488 (2 * (a + b)) (q * q') := by
  have deg : (q * q').natDegree ≤ a + b := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1)
  refine ⟨deg.trans (by omega), fun k => ?_⟩
  by_cases hk : a + b < k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt hk)]
    exact mvpoly_poly_le_lem_90
  have term : ∀ x : ℕ × ℕ, Bounded2 (a + b) (q.coeff x.1 * q'.coeff x.2) := fun x => polynomial_rings_prop_of_mvpoly_poly_lem_300 (h.2 _) (h'.2 _)
  rw [Polynomial.coeff_mul]
  refine ⟨totalDegree_finsetSum_le fun x _ => (term x).1.trans (by omega), (sum_le_of_mvpoly_poly_lem_54 _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 ^ (a + b)) fun x _ => (term x).2).trans ?_)⟩
  rw [Finset.Nat.card_antidiagonal, smul_eq_mul, two_mul (a + b), pow_add 2 (a + b) (a + b)]
  exact Nat.mul_le_mul_right _ ((Nat.succ_le_succ (not_lt.1 hk)).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))

theorem poly_abs_le_lem_2 (h : PolynomialRingsNs1488 a q) (l : ℕ) : PolynomialRingsNs1488 (4 ^ l * a) (q ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero q, ← Polynomial.C_1]
    exact mvpoly_poly_coeff_le_lem_94 mvpoly_poly_eq_lem_34
  | succ l ih =>
    have ha : a ≤ 4 ^ l * a := Nat.le_mul_of_pos_left a (by positivity)
    rw [pow_succ q, pow_succ' 4, mul_assoc]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_250 (polynomial_rings_prop_of_mvpoly_poly_lem_614 ih h) (by omega)

end Calculus

variable {γ Φ B : Type} [Fintype B] {s A : ℕ}

theorem polynomial_rings_prop_lem_784 (𝓜 : ArtinGaloisNs80 γ s Φ B) (l c W D₀ : ℕ) (artin_galois_mem_lem_526 : WittSubspaceNs338 B s A) :
    IsWittSubspaceEqPred1530 𝓜 l c W D₀ (polynomialRingsDef_458 𝓜 A l c W D₀ artin_galois_mem_lem_526) := by
  unfold IsWittSubspaceEqPred1530
  dsimp only
  refine ⟨fun f => by simp [polynomialRingsDef_458], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [polynomialRingsDef_458, mvpolyPolyDef_392, map_mul, map_pow, map_prod, polynomial_rings_eq_of_mvpoly_poly_lem_954, polynomial_rings_eq_lem_1072, polynomial_rings_eq_lem_1468,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (mvpolyPolyDef_454 κ x) (polynomial_rings_eq_lem_4306 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_954, polynomial_rings_eq_lem_1072, polynomial_rings_eq_lem_1468] at h
    simp only [polynomialRingsDef_458, Sum.elim_inl, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, polynomial_rings_eq_of_mvpoly_poly_lem_1334, map_mul, polynomial_rings_eq_lem_1468]
    linear_combination (x (.inr (f, true)) * zmodDef_250 κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [polynomialRingsDef_458, Sum.elim_inr, Sum.elim_inl, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, map_mul, polynomial_rings_eq_lem_1468]
  · have he := f.polynomial_rings_le_lem_582 i
    have h := congrArg (mvpolyPolyDef_454 κ x) (polynomial_rings_eq_lem_4306 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.mvpolyPolyIdealDef_196 i + f.expDef_4)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_954, polynomial_rings_eq_lem_1072, polynomial_rings_eq_lem_1468] at h
    simp only [polynomialRingsDef_458, Sum.elim_inr, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, polynomial_rings_eq_of_mvpoly_poly_lem_970, polynomial_rings_eq_of_mvpoly_poly_lem_1334, map_mul, map_pow, polynomial_rings_eq_lem_1072]
    linear_combination (x (.inr (f, false)) ^ (f.mvpolyPolyIdealDef_196 i + f.expDef_4).toNat *
      zmodDef_250 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.polynomial_rings_le_lem_788 l c W
    have h := congrArg (mvpolyPolyDef_454 κ x) (polynomial_rings_eq_lem_4306 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.sumDef_144 l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_954, polynomial_rings_eq_lem_1072, polynomial_rings_eq_lem_1468] at h
    simp only [polynomialRingsDef_458, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, polynomial_rings_eq_of_mvpoly_poly_lem_970, polynomial_rings_eq_of_mvpoly_poly_lem_1334]
    linear_combination (zmodDef_250 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.absDef_232 f.1)) ^ l) * h
  · simp only [polynomialRingsDef_458, Option.elim, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, map_mul, polynomial_rings_eq_lem_1072]
  · have he := f.polynomial_rings_le_lem_582 i
    have h := congrArg (mvpolyPolyDef_454 κ x) (polynomial_rings_eq_lem_4306 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.mvpolyPolyIdealDef_196 i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_954, polynomial_rings_eq_lem_1072, polynomial_rings_eq_lem_1468] at h
    simp only [polynomialRingsDef_458, Option.elim, polynomial_rings_eq_of_mvpoly_poly_lem_256, mvpoly_poly_eq_lem_2520, mvpoly_poly_eq_lem_2514, polynomial_rings_eq_of_mvpoly_poly_lem_970, map_mul, map_pow, polynomial_rings_eq_lem_1072]
    linear_combination (x (.inr (f, false)) ^ (-f.mvpolyPolyIdealDef_196 i).toNat * Ξ) * h

def IsCardLePred78 (b n l E : ℕ) : ℕ := 2 * b * (l + 1) + 2 * E * n + 3 * E + 4 ^ l * (2 * b) + 1

theorem polynomial_rings_prop_of_card_lem_24 {𝓜 : ArtinGaloisNs80 γ s Φ B} {b n l c W D₀ E g : ℕ} (h : PolynomialRingsNs1628 b 𝓜)
    (hn : Fintype.card (WittSubspaceNs338 B s A) ≤ n) (hE : A + W + D₀ + 1 ≤ E) (hg : IsCardLePred78 b n l E ≤ g)
    (artin_galois_mem_lem_526 : WittSubspaceNs338 B s A) : IsWittSubspaceEqPred650 g (polynomialRingsDef_458 𝓜 A l c W D₀ artin_galois_mem_lem_526) := by
  classical
  obtain ⟨hdl, hW, h_le_hyp_4608, hmp, -⟩ := h
  have core_arithmetic_eq_lem_22754 : ∀ {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, PolynomialRingsNs1488 b q →
      PolynomialRingsNs1488 (2 * b) (q.map (mvpolyPolyDef_104 γ B s A)) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hq.2 k)⟩
  have dl : Bounded2 (2 * b) (mvpolyPolyDef_104 γ B s A 𝓜.dl) := polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hdl
  have u : ∀ f : WittSubspaceNs338 B s A, Bounded2 1 (wittSubspaceDef_138 (γ := γ) f) := fun _ => mvpoly_poly_inj_le_lem_8 _
  have w : ∀ f : WittSubspaceNs338 B s A, Bounded2 1 (mvpolyPolyDef_206 (γ := γ) f) := fun _ => mvpoly_poly_inj_le_lem_8 _
  have zmodZmodDef_172 : ∀ f : WittSubspaceNs338 B s A, Bounded2 (2 * E) ((wittSubspaceDef_138 (γ := γ) f * mvpolyPolyDef_206 f) ^ (A + W + D₀ + 1)) := fun f =>
    polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (u f) (w f)) hE
  have den : Bounded2 (2 * b * (l + 1) + 2 * E * n) (mvpolyPolyDef_392 𝓜 A l (A + W + D₀ + 1)) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 dl le_rfl) (prod_mem_of_mvpoly_poly_lem_12 _ zmodZmodDef_172 hn)
  have cof : ∀ f j x y, Bounded2 (2 * b * (l + 1) + 2 * E * n + 1 * E + 1 * E)
      (mvpolyPolyDef_672 𝓜 A l (A + W + D₀ + 1) f j x y) := fun f j x y =>
    polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 dl (Nat.sub_le _ _))
      (prod_mem_of_mvpoly_poly_lem_12 _ zmodZmodDef_172 ((Finset.card_le_univ _).trans hn))) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (u f) ((Nat.sub_le _ _).trans hE)))
      (polynomial_rings_prop_of_mvpoly_poly_lem_318 (w f) ((Nat.sub_le _ _).trans hE))
  have hb : 2 * b ≤ 4 ^ l * (2 * b) := Nat.le_mul_of_pos_left _ (by positivity)
  rw [IsCardLePred78] at hg
  generalize 2 * b * (l + 1) + 2 * E * n = Z at den cof hg
  refine ⟨mvpoly_poly_le_lem_296 den (by omega), polynomial_rings_prop_of_mvpoly_poly_lem_250 (core_arithmetic_eq_lem_22754 hW) (by omega),
    fun f => polynomial_rings_prop_of_mvpoly_poly_lem_250 (poly_prop_of_mvpoly_lem_14 (cof _ _ _ _) (poly_abs_le_lem_2 (core_arithmetic_eq_lem_22754 (h_le_hyp_4608 _)) l)) (by omega),
    ?_, ?_, ?_, ?_⟩
  · rintro f (a | _ | i)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_250 (poly_prop_of_mvpoly_lem_14 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (cof _ _ _ _) (w f)) (core_arithmetic_eq_lem_22754 (h_le_hyp_4608 a))) (by omega)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_250 (mvpoly_poly_coeff_le_lem_94 (polynomial_rings_prop_of_mvpoly_poly_lem_300 den (w f))) (by omega)
    · have he := f.polynomial_rings_le_lem_582 i
      have hε : f.expDef_4 ≤ 1 := by
        unfold WittSubspaceNs338.expDef_4
        split_ifs <;> omega
      have hk : (f.mvpolyPolyIdealDef_196 i + f.expDef_4).toNat ≤ E := by omega
      exact polynomial_rings_prop_of_mvpoly_poly_lem_250 (poly_prop_of_mvpoly_lem_14 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (cof _ _ _ _) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (u f) hk)) (core_arithmetic_eq_lem_22754 (h_le_hyp_4608 _)))
        (by omega)
  · rintro f (_ | i)
    · exact ⟨Nat.zero_le _, fun _ => mvpoly_poly_le_lem_90⟩
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_250 (core_arithmetic_eq_lem_22754 (h_le_hyp_4608 _)) (by omega)
  · rintro f (_ | i)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_250 mvpoly_poly_prop_lem_186 (by omega)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_250 (core_arithmetic_eq_lem_22754 (hmp _)) (by omega)
  · rintro f (_ | i)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_250 (mvpoly_poly_coeff_le_lem_94 (polynomial_rings_prop_of_mvpoly_poly_lem_300 den (u f))) (by omega)
    · have he := f.polynomial_rings_le_lem_582 i
      have hk : (-f.mvpolyPolyIdealDef_196 i).toNat ≤ E := by omega
      exact polynomial_rings_prop_of_mvpoly_poly_lem_250 (poly_prop_of_mvpoly_lem_14 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (cof _ _ _ _) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (u f) hk)) mvpoly_poly_prop_lem_186)
        (by omega)

theorem card_le_lem_530 {b A' : ℕ} (hB : Fintype.card B ≤ b) (hs : s ≤ b) (hA : A ≤ A') :
    Fintype.card (WittSubspaceNs338 B s A) ≤ b * (3 * (2 * A' + 1) ^ b) := by
  have card : Fintype.card (Set.Icc (-(A : ℤ)) A) ≤ 2 * A' + 1 := by
    have h := Int.card_fintype_Icc_of_le (a := -(A : ℤ)) (b := A) (by omega)
    omega
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul hB (Nat.mul_le_mul_left 3
    ((Nat.pow_le_pow_left card s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)))

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38.ConvexMeasureNs528
