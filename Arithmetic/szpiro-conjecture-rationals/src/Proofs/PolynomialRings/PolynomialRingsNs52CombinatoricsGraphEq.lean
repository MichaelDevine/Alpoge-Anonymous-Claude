module
public import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3
public import Proofs.PolynomialRings.WittSubspaceNs60PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48 mvpoly_poly_le_lem_272 sum_le_of_mvpoly_poly_lem_54 mvpoly_poly_supp_eq_zero_lem_6 mvpoly_poly_supp_le_lem_46 mvpoly_poly_supp_le_lem_90)
open Fintype (card)

namespace PolynomialRingsNs2276

def combinatorics_graph_eq_of_finrank_lem (γ ι φ : Type) : γ ⊕ ι → Option γ ⊕ WittSubspaceNs64 ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

def polynomialRingsDef_1214 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => n) (fun _ => 0) v

def polynomialRingsDef_1030 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => 0) (fun _ => n) v

theorem polynomial_rings_eq_lem_6622 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) :
    polynomialRingsDef_1214 s + polynomialRingsDef_1030 s = s.sum fun _ n => n := by
  unfold polynomialRingsDef_1214 polynomialRingsDef_1030
  rw [← Finsupp.sum_add]
  congr 1
  funext v n
  cases v <;> simp

theorem inf_place_ideal_norm_eq_of_prod_lem {γ ι R : Type} [CommRing R] (u w : R) (c : γ → R) (t : ι → R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v n => Sum.elim (fun g => u * c g) (fun l => w * t l) v ^ n) =
      u ^ polynomialRingsDef_1214 s * w ^ polynomialRingsDef_1030 s * s.prod fun v n => Sum.elim c t v ^ n := by
  unfold polynomialRingsDef_1214 polynomialRingsDef_1030 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp [mul_pow]

def mvpolyPolyDef_10 {γ ι : Type} (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ :=
  ∑ s ∈ P.support, C (P.coeff s) * rename (combinatorics_graph_eq_of_finrank_lem γ ι φ) (monomial s 1) * X (.inl none) ^ (K - polynomialRingsDef_1214 s) *
    X (.inr (.inl none)) ^ (K - polynomialRingsDef_1030 s)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_416 {γ ι φ R : Type} [CommRing R] {K : ℕ} (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hK : P.totalDegree ≤ K) (c' : Option γ → R) (x : WittSubspaceNs64 ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    abelianHeightsDef_36 c' x (mvpolyPolyDef_10 φ K P) = (c' none * x (.inl none)) ^ K * abelianHeightsDef_36 c t P := by
  conv_rhs => rw [P.as_sum]
  simp only [mvpolyPolyDef_10, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := polynomial_rings_eq_lem_6622 s
  have hs' := (le_totalDegree hs).trans hK
  have h_eq_hyp_9734 : (Sum.elim c' x ∘ combinatorics_graph_eq_of_finrank_lem γ ι φ) = Sum.elim (fun g => c' none * c g) fun l => x (.inl none) * t l := by
    funext v
    cases v <;> simp [combinatorics_graph_eq_of_finrank_lem, hc, hx]
  have h1 : c' none ^ K = c' none ^ polynomialRingsDef_1214 s * c' none ^ (K - polynomialRingsDef_1214 s) := by rw [← pow_add]; congr 1; omega
  have h2 : x (.inl none) ^ K = x (.inl none) ^ polynomialRingsDef_1030 s * x (.inl none) ^ (K - polynomialRingsDef_1030 s) := by
    rw [← pow_add]; congr 1; omega
  simp only [abelianHeightsDef_36, map_mul, map_pow, coe_eval₂Hom, eval₂_C, eval₂_X, eval₂_rename, h_eq_hyp_9734, eval₂_monomial,
    inf_place_ideal_norm_eq_of_prod_lem, Sum.elim_inl, Sum.elim_inr, mul_pow, h1, h2, map_one]
  ring

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded2 a P) : Bounded2 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_212 {γ ι : Type} (φ : Type) {b K : ℕ} {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 b P)
    (hK : b ≤ K) : Bounded2 (2 * K) (mvpolyPolyDef_10 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_⟩
  · have hd := polynomial_rings_eq_lem_6622 s
    have hs' := (le_totalDegree hs).trans hP.1
    have h4 := totalDegree_mul (C (P.coeff s) * rename (combinatorics_graph_eq_of_finrank_lem γ ι φ) (monomial s 1) * X (.inl none) ^
      (K - polynomialRingsDef_1214 s)) (X (.inr (.inl none)) ^ (K - polynomialRingsDef_1030 s) : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ)
    have h3 := totalDegree_mul (C (P.coeff s) * rename (combinatorics_graph_eq_of_finrank_lem γ ι φ) (monomial s 1))
      (X (.inl none) ^ (K - polynomialRingsDef_1214 s) : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ)
    have h2 := totalDegree_mul (C (P.coeff s) : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ)
      (rename (combinatorics_graph_eq_of_finrank_lem γ ι φ) (monomial s 1))
    have hr := totalDegree_rename_le (combinatorics_graph_eq_of_finrank_lem γ ι φ) (monomial s (1 : ℤ))
    rw [totalDegree_C] at h2
    rw [totalDegree_X_pow] at h3 h4
    rw [totalDegree_monomial _ one_ne_zero] at hr
    omega
  · calc _ ≤ ∑ s ∈ P.support, (P.coeff s).natAbs := Finset.sum_le_sum fun s _ => by
          have h_step_hyp_7792 : ∀ (v : Option γ ⊕ WittSubspaceNs64 ι φ) (k : ℕ), mvpolyPolySuppDef_48 (X v ^ k : MvPolynomial _ ℤ) = 1 := by
            intro v k
            rw [X_pow_eq_monomial, mvpoly_poly_supp_eq_zero_lem_6]
            rfl
          refine (mvpoly_poly_le_lem_272 _ _).trans ?_
          rw [h_step_hyp_7792, mul_one]
          refine (mvpoly_poly_le_lem_272 _ _).trans ?_
          rw [h_step_hyp_7792, mul_one]
          refine (mvpoly_poly_le_lem_272 _ _).trans ?_
          rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6, rename_monomial, mvpoly_poly_supp_eq_zero_lem_6]
          simp
      _ ≤ 2 ^ b := hP.2
      _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, by rw [show (∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs)
    = mvpolyPolySuppDef_48 (X i : MvPolynomial σ ℤ) from rfl, X, mvpoly_poly_supp_eq_zero_lem_6]; norm_num⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (mvpoly_poly_le_lem_272 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) (k : ℕ) :
    Bounded2 (k * a) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact polynomial_rings_prop_of_mvpoly_poly_lem_300 ih hP

theorem prod_mem_of_mvpoly_poly_lem_12 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded2 k (f i)) :
    Bounded2 (s.card * k) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem card_sum_mem_of_mvpoly_poly_lem_10 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded2 k (f i)) :
    Bounded2 (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (by omega)),
    (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_⟩
  calc ∑ i ∈ s, mvpolyPolySuppDef_48 (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ s.card * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := by rw [pow_add, mul_comm]

theorem mvpoly_poly_tot_deg_eq_lem_20 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) : Bounded2 a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (mvpoly_poly_supp_le_lem_90 P).le.trans hP.2⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_916 {σ : Type} {a : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 a Q) :
    Bounded2 (a + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (by omega)) (hQ.1.trans (by omega))), ?_⟩
  rw [sub_eq_add_neg]
  refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
  rw [mvpoly_poly_supp_le_lem_90, pow_succ, mul_two]
  exact Nat.add_le_add hP.2 hQ.2

theorem polynomial_rings_prop_of_mvpoly_poly_lem_880 {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} {y : MvPolynomial σ ℤ}
    (hq : PolynomialRingsNs1488 g q) (hy : Bounded2 g y) : Bounded2 ((g + 1) ^ 2) (q.eval y) := by
  rw [Polynomial.eval_eq_sum_range]
  have h := card_sum_mem_of_mvpoly_poly_lem_10 (Finset.range (q.natDegree + 1)) (fun i => q.coeff i * y ^ i) (k := g + g * g)
    fun i hi => witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1)) _) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hq.2 i) (polynomial_rings_prop_of_mvpoly_poly_lem_318 hy i))
  rw [Finset.card_range] at h
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by nlinarith [hq.1]) h

variable {γ ι ζ φ : Type} [Fintype φ]

def mvpolyPolyMvpolyDef_378 (A K : ℕ) (contDerivSumDef : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ) (h_poly_hyp_20 h_mvpoly_poly_hyp_118 : φ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * contDerivSumDef * (∏ f, h_poly_hyp_20 f) *
      (∏ f, (X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) * X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ^ A * h_mvpoly_poly_hyp_118 f)

def mvpolyPolyMvpolyDef_394 (e K : ℕ) (contDerivSumDef ConvexMeasureNs736 : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ) (h_poly_hyp_20 : φ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * ConvexMeasureNs736 * contDerivSumDef * (∏ f, h_poly_hyp_20 f) *
    (∏ f, (X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) * X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

def mvpolyPolyMvpolyDef_330 (A K : ℕ) (contDerivSumDef : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ) (h_poly_hyp_20 h_mvpoly_poly_hyp_118 : φ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ)
    (CoreArithmeticNs2548 : φ × ζ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ) : WittSubspaceStruct6 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * contDerivSumDef * (∏ f, h_poly_hyp_20 f) *
        (∏ f, (X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) * X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ^ A * h_mvpoly_poly_hyp_118 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f false)) ^ A * h_mvpoly_poly_hyp_118 f))
    fun h_step_hyp_2048 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, h_poly_hyp_20 f) *
        (∏ f, (X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) * X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ^ A * h_mvpoly_poly_hyp_118 f) *
      (X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 h_step_hyp_2048.1 h_step_hyp_2048.2.1)) * CoreArithmeticNs2548 (h_step_hyp_2048.1, h_step_hyp_2048.2.2))

open Arithmetic2.V.WittSubspaceNs60.PolynomialRingsNs2272 Classical in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_558 (𝒜 : CombinatoricsGraphNs30 γ ι ζ φ) (A e K : ℕ) (hW : 𝒜.W.natDegree = 1)
    (contDerivSumDef ConvexMeasureNs736 : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ) (h_poly_hyp_20 h_mvpoly_poly_hyp_118 : φ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ)
    (CoreArithmeticNs2548 : φ × ζ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs64 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        abelianHeightsDef_36 c' x contDerivSumDef = (c' none * x (.inl none)) ^ K * abelianHeightsDef_36 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs64 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        abelianHeightsDef_36 c' x ConvexMeasureNs736 = (c' none * x (.inl none)) ^ K * abelianHeightsDef_36 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs64 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, abelianHeightsDef_36 c' x (h_poly_hyp_20 f) = (c' none * x (.inl none)) ^ K * abelianHeightsDef_36 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (IsConvexMeasureExistsPred82 : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs64 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ artin_galois_mem_lem_526 : φ × ζ, abelianHeightsDef_36 c' x (CoreArithmeticNs2548 artin_galois_mem_lem_526) =
          (c' none * x (.inl none)) ^ K * abelianHeightsDef_36 c t ((𝒜.z artin_galois_mem_lem_526.1 artin_galois_mem_lem_526.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : WittSubspaceNs64 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, abelianHeightsDef_36 c' x (h_mvpoly_poly_hyp_118 f) = (c' none * x (.inl none)) ^ K *
          abelianHeightsDef_36 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    CoreArithmeticNs3336 𝒜 A e (mvpolyPolyMvpolyDef_378 A K contDerivSumDef h_poly_hyp_20 h_mvpoly_poly_hyp_118) (mvpolyPolyMvpolyDef_394 e K contDerivSumDef ConvexMeasureNs736 h_poly_hyp_20) (mvpolyPolyMvpolyDef_330 A K contDerivSumDef h_poly_hyp_20 h_mvpoly_poly_hyp_118 CoreArithmeticNs2548) := by
  unfold mvpolyPolyMvpolyDef_378 mvpolyPolyMvpolyDef_394 mvpolyPolyMvpolyDef_330
  refine fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [map_mul, map_pow, polynomial_rings_eq_lem_3788, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have witt_subspace_prop_of_mvpoly_poly_lem_138 := coeff_eq_of_mvpoly_poly_lem_282 𝒜 hW c t Θ hΘ
    have h_step_hyp_20798 : ∀ j s, abelianHeightsDef_36 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s)) ^ A * h_mvpoly_poly_hyp_118 f) =
        (c' none * x (.inl none)) ^ K *
          wittSubspaceDef_682 A x (abelianHeightsDef_36 c t 𝒜.D) (fun f => abelianHeightsDef_36 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, polynomial_rings_eq_lem_3788, Sum.elim_inr, hE R c' x c t hc hx, map_prod, wittSubspaceDef_682,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [witt_subspace_prop_of_mvpoly_poly_lem_138, map_mul, map_pow, map_prod, polynomial_rings_eq_lem_3788, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_step_hyp_20798]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, polynomial_rings_eq_lem_3788, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            IsConvexMeasureExistsPred82 R c' x c t hc hx, h_step_hyp_20798] at h'
          exact (polynomial_rings_iff_lem_312 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, polynomial_rings_eq_lem_3788, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_step_hyp_20798] at h'
          exact (polynomial_rings_iff_lem_514 hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, polynomial_rings_eq_lem_3788, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_step_hyp_20798]
          exact (polynomial_rings_iff_lem_514 hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, polynomial_rings_eq_lem_3788, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            IsConvexMeasureExistsPred82 R c' x c t hc hx, h_step_hyp_20798]
          exact (polynomial_rings_iff_lem_312 hu hD' (by ring)).mpr (hs f s i)


theorem abelian_heights_le_of_log_lem_6 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G' g := by
  have h_step_hyp_54196 : 1000 ≤ G^[2] g := hG.1.core_arithmetic_le_lem_2840 g
  have a1 : g + 1 ≤ G^[1] g := hG.1.core_arithmetic_le_lem_36 g
  have a2 : g + 1 ≤ G^[2] g := hG.1.up a1 (by norm_num)
  have a3 : (g + 1) ^ 3 ≤ G^[3] g := hG.1.artin_galois_le_of_nat_deg_lem a2 ((by norm_num : 3 ≤ 1000).trans h_step_hyp_54196)
  have polynomial_rings_eq_lem_3516 : 2 ≤ G^[3] g := hG.1.up ((by norm_num : 2 ≤ 1000).trans h_step_hyp_54196) (by norm_num)
  have polynomial_rings_le_lem_1128 : 2 * (g + 1) ^ 3 ≤ G^[4] g := hG.1.tensor_liouville_le_lem_8 polynomial_rings_eq_lem_3516 a3
  have polynomial_rings_le_lem_1056 : 2 * (g + 1) ^ 3 + 2 ≤ G^[5] g := hG.1.log_le_lem_14 polynomial_rings_le_lem_1128 (hG.1.up polynomial_rings_eq_lem_3516 (by norm_num))
  have polynomial_rings_exists_lem_148 := hG.1.tensor_liouville_le_lem_8 polynomial_rings_le_lem_1056 polynomial_rings_le_lem_1056
  have a7 : 20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G^[7] g :=
    hG.1.tensor_liouville_le_lem_8 (hG.1.up ((by norm_num : 20 ≤ 1000).trans h_step_hyp_54196) (by norm_num)) polynomial_rings_exists_lem_148
  exact hG.le a7 (by norm_num)

end PolynomialRingsNs2276

open PolynomialRingsNs2276 in
theorem polynomial_rings_eq_lem_1408 : PolynomialRingsNs2276 := by
  intro G G' hG γ ι ζ φ _ _ 𝒜 A e g hW hg hS
  classical
  obtain ⟨h_step_hyp_52604, h_step_hyp_44912, hzb, h_log_hyp_264⟩ := hS
  have hw := mvpoly_poly_tot_deg_eq_lem_20 (h_step_hyp_44912.2 0)
  have hφ : card φ ≤ g := by omega
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_hyp_21130 : g ≤ (g + 1) ^ 3 := by nlinarith
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset φ, s.card ≤ g → g + s.card * (g + 1) ^ 2 ≤ (g + 1) ^ 3 := fun s hs => by
    have := Nat.mul_le_mul_right ((g + 1) ^ 2) hs
    nlinarith
  have hβ' := fun f => polynomial_rings_prop_of_mvpoly_poly_lem_880 (h_log_hyp_264 f) hw
  have tensorLiouvilleDef_188 : Bounded2 ((g + 1) ^ 3) 𝒜.D := witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_21130 h_step_hyp_52604
  have abs_mem_lem_250 : ∀ f, Bounded2 ((g + 1) ^ 3) ((𝒜.β f).eval (-𝒜.W.coeff 0)) := fun f => witt_subspace_prop_of_mvpoly_poly_lem_190 h2 (hβ' f)
  have iZ : ∀ artin_galois_mem_lem_526 : φ × ζ, Bounded2 ((g + 1) ^ 3) ((𝒜.z artin_galois_mem_lem_526.1 artin_galois_mem_lem_526.2).eval (-𝒜.W.coeff 0)) := fun artin_galois_mem_lem_526 =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 h2 (polynomial_rings_prop_of_mvpoly_poly_lem_880 (hzb artin_galois_mem_lem_526.1 artin_galois_mem_lem_526.2) hw)
  have val_fld_2604 : Bounded2 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    witt_subspace_prop_of_mvpoly_poly_lem_190 ((Nat.le_add_left _ g).trans (mvpoly_poly_tot_deg_le_lem_206 _ (by simpa using hφ))) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => hβ' f)
  have h_step_hyp_43428 : ∀ f, Bounded2 ((g + 1) ^ 3) (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := fun f =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (mvpoly_poly_tot_deg_le_lem_206 _ (Finset.card_erase_le.trans (by simpa using hφ)))
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_step_hyp_52604 (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => hβ' f))
  set K := (g + 1) ^ 3 with hK
  set M := 2 * K + 2 with hM
  have hX : ∀ v : Option γ ⊕ WittSubspaceNs64 ι φ, Bounded2 M (X v) := fun v => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 v)
  have hH : ∀ {P : MvPolynomial (γ ⊕ ι) ℤ}, Bounded2 K P → Bounded2 M (mvpolyPolyDef_10 φ K P) := fun hP =>
    witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_212 φ hP le_rfl)
  have hfin := abelian_heights_le_of_log_lem_6 hG g
  rw [← hK, ← hM] at hfin
  have hc : (Finset.univ : Finset φ).card ≤ M := by rw [Finset.card_univ]; omega
  have hA : A ≤ M := by omega
  have he : e ≤ M := by omega
  have hK1 : K + 1 ≤ M := by omega
  have h1 : 1 ≤ M := by omega
  refine ⟨mvpolyPolyMvpolyDef_378 A K (mvpolyPolyDef_10 φ K 𝒜.D) (fun f => mvpolyPolyDef_10 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => mvpolyPolyDef_10 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))),
    mvpolyPolyMvpolyDef_394 e K (mvpolyPolyDef_10 φ K 𝒜.D) (mvpolyPolyDef_10 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => mvpolyPolyDef_10 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0))),
    mvpolyPolyMvpolyDef_330 A K (mvpolyPolyDef_10 φ K 𝒜.D) (fun f => mvpolyPolyDef_10 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => mvpolyPolyDef_10 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
      (fun artin_galois_mem_lem_526 => mvpolyPolyDef_10 φ K ((𝒜.z artin_galois_mem_lem_526.1 artin_galois_mem_lem_526.2).eval (-𝒜.W.coeff 0))), ?_, ?_, ?_,
    polynomial_rings_prop_of_mvpoly_poly_lem_558 𝒜 A e K hW _ _ _ _ _
      (fun R _ c' x c t hc hx => polynomial_rings_eq_of_mvpoly_poly_lem_416 _ tensorLiouvilleDef_188.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx => polynomial_rings_eq_of_mvpoly_poly_lem_416 _ val_fld_2604.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => polynomial_rings_eq_of_mvpoly_poly_lem_416 _ (abs_mem_lem_250 f).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx artin_galois_mem_lem_526 => polynomial_rings_eq_of_mvpoly_poly_lem_416 _ (iZ artin_galois_mem_lem_526).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => polynomial_rings_eq_of_mvpoly_poly_lem_416 _ (h_step_hyp_43428 f).1 c' x c t hc hx)⟩
  · unfold mvpolyPolyMvpolyDef_378
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 (le_trans ?_ hfin) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (hX _)) _)
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hX _) _) (hH tensorLiouvilleDef_188))
        (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => hH (abs_mem_lem_250 f))) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (hX _))) (hX _)) (hX _))
        (card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun f _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hX _) _)) (hH (h_step_hyp_43428 f)))))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
  · unfold mvpolyPolyMvpolyDef_394
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 (le_trans ?_ hfin) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (hX _)) (hH val_fld_2604)) (hH tensorLiouvilleDef_188)) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => hH (abs_mem_lem_250 f)))
      (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (hX _))) (hX _)) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (hX _)) _))
      (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hX _) _))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M he, Nat.mul_le_mul_right M hc]
  · rintro (_ | h_step_hyp_2048)
    · refine witt_subspace_prop_of_mvpoly_poly_lem_190 (le_trans ?_ hfin) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (hX _)) _)
        (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hX _) _) (hH tensorLiouvilleDef_188))
          (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => hH (abs_mem_lem_250 f))) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (hX _))) (hX _)))
        (polynomial_rings_prop_of_mvpoly_poly_lem_916 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun f _ =>
            polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hX _) _)) (hH (h_step_hyp_43428 f))))
          (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun f _ =>
            polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hX _) _)) (hH (h_step_hyp_43428 f))))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
    · refine witt_subspace_prop_of_mvpoly_poly_lem_190 (le_trans ?_ hfin) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (hX _)) _)
        (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hX _) _)
          (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => hH (abs_mem_lem_250 f))) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (hX _))) (hX _))
          (hX _)) (card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun f _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hX _) _)) (hH (h_step_hyp_43428 f)))))
        (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hX _) (hH (iZ _))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
