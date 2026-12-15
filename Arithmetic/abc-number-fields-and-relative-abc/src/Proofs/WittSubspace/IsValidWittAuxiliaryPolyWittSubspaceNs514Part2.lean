import Proofs.WittSubspace.IsValidWittAuxiliaryPolyPolynomialRingsLemmasPart2
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
import Foundations.TensorSpectrum.WittJetPolynomialsProdEqSum

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def WittSubspaceNs514 {S : Type} [CommRing S] (Φ : FilteredRingGrading S) (α : ℕ) (γ : ℤ) (m : ℕ)
    (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

def WittMonoCoeffStruct : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : FilteredRingGrading S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : FilteredRingGrading (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ WittSubspaceNs514 p Φ α γ m a) ∧
  (∀ γ a, LinearRecurrenceNs54 Φ γ m a → WittSubspaceNs514 p Φ α γ m a ∧ (a.coeff 0 = 0 → WittSubspaceNs514 p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, WittSubspaceNs514 p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)

def MvpolyPolyDerivStruct32 : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]
    (c : Λ →+* W)
  (Ψ : FilteredRingGrading W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i,
        eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))

def WittMvpolyPolyStruct26 : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ]
    [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff
      (j + 1) +
    (eval₂ c (fun i => MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (a i)) P).coeff (j + 1)

def IsWittSubspaceEqPred1476 : Prop := MvpolyPolyDerivStruct32 → WittMvpolyPolyStruct26 p

def IsSubmoduleCoeffMemPred : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s) (Q : ArtinGaloisNs2104 R s m),
  (∀ N, PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) N Q → PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) N (wittSubspaceDef_594 p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (wittSubspaceDef_594 p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
      eval₂ f v' (wittSubspaceDef_594 p R m e i₀ Q) =
    eval₂ f (fun v => ((suppCoeffDef p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else suppCoeffDef p 1 fun j => v' (v.1, j)) :
          WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q

open Classical in
def sumDef_180 {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b else 0

def IsWittSubspaceExistsPred212 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧
    x ^ p ^ 2 ^ l = 2⁻¹ ∧
  sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
      sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤

def IsWittSubspaceLePred82 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
    x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * sumDef_180 p (m := 2 ^ l) x
        (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
      4 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)

def CoreArithmeticNs950 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
    x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * sumDef_180 p (m := 2 ^ l) x (fun b =>
        Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)

def IsWittSubspaceExistsPred136 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧
    x ^ p ^ 2 ^ l = 2⁻¹ ∧
  sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
      sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * sumDef_180 p (m := 2 ^ l) x
        (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (wittSubspaceDef_192 p i) b) ≤
      4 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * sumDef_180 p (m := 2 ^ l) x (fun b =>
        Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True)

def FinrankSubmoduleSumStruct4 : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R),
      (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

end

end

section

noncomputable section
open scoped ENNReal

namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950

theorem sum_eq_lem_38 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype b (fun i c => c • w i) (fun _ => zero_smul _ _)]
  simp only [smul_eq_mul]

theorem prod_eq_of_sum_lem_26 {σ : Type} [Fintype σ] (x : ℝ≥0∞) (w : σ → ℕ) :
    ∑' b : σ →₀ ℕ, x ^ Finsupp.weight w b = ∏ v, (1 - x ^ w v)⁻¹ := by
  rw [← WittJetPolynomials.prod_eq_of_sum_lem_6, ← (Finsupp.equivFunOnFinite (α := σ) (M := ℕ)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [sum_eq_lem_38, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm, ← pow_mul, mul_comm]

theorem prod_lt_lem_22 {M : Type} [CommMonoid M] {s n : ℕ} (i : Fin s) (h : ℕ → M) :
    ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then h v.2 else 1) =
      ∏ j ∈ Finset.range n, h j := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
    Fin.prod_univ_castSucc]
  simpa using Fin.prod_univ_eq_prod_range h n

theorem prime_abs_sum_le_lem_4 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : ∑ j ∈ Finset.range n, p ^ (j + 1) ≤
    2 * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ p n]
    nlinarith [Nat.mul_le_mul_left (p ^ n) hp]

theorem core_arithmetic_prop_of_prime_lem_56 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ y * sumDef_180 p (m := m) x (fun b => Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ m < l * p ^ m) ≤
      2 ^ l * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v) b := by
  unfold sumDef_180
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v) b =
        Finsupp.weight (wittMvpolyPolyDef_78 p) b + Finsupp.weight (wittSubspaceDef_192 p i) b := by
      simp only [sum_eq_lem_38, mul_add, Finset.sum_add_distrib]
    have h_ne_zero_hyp_236 : (2 : ℝ≥0∞) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
    have h_ne_hyp_254 : (2 : ℝ≥0∞) ^ l ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have h_step_hyp_55360 : (2 : ℝ≥0∞) ^ y ≠ 0 := pow_ne_zero _ two_ne_zero
    have h_ne_hyp_396 : (2 : ℝ≥0∞) ^ y ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((2 : ℝ≥0∞) ^ l)⁻¹ ≤ x ^ Finsupp.weight (wittSubspaceDef_192 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
      calc ((2 : ℝ≥0∞) ^ l)⁻¹ = x ^ (l * p ^ m) := by
            rw [mul_comm, pow_mul, hx, ENNReal.inv_pow]
        _ ≤ x ^ (Finsupp.weight (wittSubspaceDef_192 p i) b + y * p ^ m) := pow_le_pow_of_le_one zero_le hx1 h.le
        _ = x ^ Finsupp.weight (wittSubspaceDef_192 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
            rw [pow_add, mul_comm y, pow_mul, hx, ENNReal.inv_pow]
    have key : (2 : ℝ≥0∞) ^ y ≤ 2 ^ l * x ^ Finsupp.weight (wittSubspaceDef_192 p i) b := by
      calc (2 : ℝ≥0∞) ^ y = 2 ^ y * (2 ^ l * (2 ^ l)⁻¹) := by
            rw [ENNReal.mul_inv_cancel h_ne_zero_hyp_236 h_ne_hyp_254, mul_one]
        _ ≤ 2 ^ y * (2 ^ l * (x ^ Finsupp.weight (wittSubspaceDef_192 p i) b * (2 ^ y)⁻¹)) := by gcongr
        _ = 2 ^ l * x ^ Finsupp.weight (wittSubspaceDef_192 p i) b * (2 ^ y * (2 ^ y)⁻¹) := by ring
        _ = 2 ^ l * x ^ Finsupp.weight (wittSubspaceDef_192 p i) b := by
          rw [ENNReal.mul_inv_cancel h_step_hyp_55360 h_ne_hyp_396, mul_one]
    rw [hw, pow_add]
    calc (2 : ℝ≥0∞) ^ y * x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b
        ≤ 2 ^ l * x ^ Finsupp.weight (wittSubspaceDef_192 p i) b * x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b := by gcongr
      _ = 2 ^ l * (x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b * x ^ Finsupp.weight (wittSubspaceDef_192 p i) b) := by ring
  · simp

theorem core_arithmetic_prop_of_prime_sum_lem_4 (p : ℕ) [Fact p.Prime] {s m : ℕ} (hm : 0 < m) (hmp : 2 * m ≤ p) {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    (m : ℝ≥0∞) * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v) b ≤
      2 * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (wittMvpolyPolyDef_78 p) b := by
  rw [prod_eq_of_sum_lem_26, prod_eq_of_sum_lem_26]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp : 0 < p := by omega
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ wittMvpolyPolyDef_78 p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : wittSubspaceDef_192 p i v = p ^ ((v.2 : ℕ) + 1) := if_pos h.1
      have hW : wittMvpolyPolyDef_78 p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos hp _
      have hg := WittJetPolynomials.polynomial_rings_le_lem_1228 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (Nat.succ_pos _) hq)
      rw [if_pos h, if_pos h, hD, hW, show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) +
          p ^ ((v.2 : ℕ) + 1) =
        ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have matrix_linear_exists_lem_288 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 matrix_linear_exists_lem_288]
      convert hg using 1 <;> ring
    · rw [if_neg h, if_neg h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  have hfac : ∀ k : ℕ, ∏ j ∈ Finset.range k, (j + 2) = (k + 1).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]; ring
  set E := ∑ j ∈ Finset.range n, (j + 2) * p ^ (j + 1) with h_step_hyp_46612
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((n + 1).factorial : ℝ≥0∞) * x ^ E := by
    rw [prod_lt_lem_22 i (fun j => ((j + 2 : ℕ) : ℝ≥0∞) * x ^ ((j + 2) * p ^ (j + 1)))]
    beta_reduce
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, hfac]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [prod_lt_lem_22 i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    beta_reduce
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have mvpoly_poly_tot_deg_le_lem_206 := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at mvpoly_poly_tot_deg_le_lem_206
  have hE : E ≤ p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + 1) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + 1) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + 1) * (2 * p ^ n) := Nat.mul_le_mul_left _ (prime_abs_sum_le_lem_4 (by omega) n)
      _ = 2 * (n + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hmp
      _ = p ^ (n + 1) := by ring
  have hXE : (2⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    rw [← hx]; exact pow_le_pow_of_le_one zero_le hx1.le hE
  have hF0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [← ENNReal.mul_le_mul_iff_right hF0 (ENNReal.natCast_ne_top n.factorial)]
  calc _ = ((n + 1).factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1),
        (1 - x ^ (wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v))⁻¹ := by
        rw [Nat.factorial_succ]; push_cast; ring
    _ = 2 * (2⁻¹ * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v))⁻¹)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (x ^ E * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v))⁻¹)) := by gcongr
    _ = 2 * (((n + 1).factorial : ℝ≥0∞) * x ^ E *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (wittMvpolyPolyDef_78 p v + wittSubspaceDef_192 p i v))⁻¹) := by ring
    _ ≤ 2 * ((n.factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ wittMvpolyPolyDef_78 p v)⁻¹) :=
        by first | (gcongr; done) | (gcongr; exact mvpoly_poly_tot_deg_le_lem_206)
    _ = _ := by ring

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950

open Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950 in
theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_eq_lem_168 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950 p := by
  intro p _
  unfold Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CoreArithmeticNs950
  intro s l x hp _ hx1 hx i y
  have h1 := core_arithmetic_prop_of_prime_lem_56 p (l := l) (y := y) hx1.le hx i
  have h2 := core_arithmetic_prop_of_prime_sum_lem_4 p (Nat.two_pow_pos l) hp hx1 hx i
  have h3 : Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.sumDef_180 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.wittMvpolyPolyDef_78 p) b := by
    simp [Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.sumDef_180]
  rw [h3]
  refine h1.trans ?_
  rw [show (2 : ℝ≥0∞) ^ l = ((2 ^ l : ℕ) : ℝ≥0∞) by norm_num]
  exact h2

end

end

section

noncomputable section
open scoped ENNReal

namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CombinatoricsGraphNs430

def count_2 {α : Type} (A : Set α) : ℝ≥0∞ := ∑' a, A.indicator 1 a

theorem card_ncard_abs_le_lem_10 {α : Type} (A : Set α) : (A.ncard : ℝ≥0∞) ≤ count_2 A := by
  classical
  rcases A.finite_or_infinite with hA | hA
  · rw [Set.ncard_eq_toFinset_card A hA, count_2]
    calc ((hA.toFinset.card : ℕ) : ℝ≥0∞) = ∑ a ∈ hA.toFinset, A.indicator 1 a := by
          rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
          simp
      _ ≤ ∑' a, A.indicator 1 a := ENNReal.sum_le_tsum _
  · rw [hA.ncard]
    simp

theorem ncard_eq_lem_14 {α : Type} {A : Set α} (hA : A.Finite) : (A.ncard : ℝ≥0∞) = count_2 A := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, count_2,
    tsum_eq_sum (s := hA.toFinset) fun a ha => Set.indicator_of_notMem (by simpa using ha) _,
    Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
  simp

theorem supp_sum_le_lem {α : Type} (F : α → ℕ) : ((∑ᶠ a, F a : ℕ) : ℝ≥0∞) ≤ ∑' a,
    (F a : ℝ≥0∞) := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_eq_sum F h]
    push_cast
    exact ENNReal.sum_le_tsum _
  · rw [finsum_of_infinite_support h]
    simp

theorem sum_le_lem_142 (r : ℝ≥0∞) (k : ℕ) :
    ∑' n, (if k ≤ n then r ^ n else 0) = r ^ k * (1 - r)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left,
    ← (add_right_injective k).tsum_eq (f := fun n => if k ≤ n then r ^ n else 0)]
  · simp [pow_add]
  · intro n hn
    by_cases h : k ≤ n
    · exact ⟨n - k, by simp only; omega⟩
    · simp [h] at hn

theorem sum_eq_lem_2102 (h : ℕ → ℝ≥0∞) : ∑' y, h (y / 4) = 4 * ∑' k, h k := by
  rw [← (Nat.divModEquiv 4).symm.tsum_eq]
  have key : ∀ c : ℕ × Fin 4, (Nat.divModEquiv 4).symm c / 4 = c.1 := by
    rintro ⟨k, r⟩
    simp [Nat.divModEquiv] <;> omega
  simp only [key]
  refine (ENNReal.tsum_prod (f := fun a (_ : Fin 4) => h a)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem sum_le_lem_826 (k : ℕ) :
    ∑' y, (if k ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) = 8 * 2⁻¹ ^ k := by
  rw [sum_eq_lem_2102 (fun n => if k ≤ n then (2⁻¹ : ℝ≥0∞) ^ n else 0), sum_le_lem_142,
    ENNReal.one_sub_inv_two, inv_inv]
  ring

theorem combinatorics_graph_le_of_sum_lem_14 : ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) ≤ 8 := by
  let φ : ℤ → ℕ := fun n => 2 * n.natAbs + if n < 0 then 1 else 0
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ] at hab
    have h1 : a.natAbs = b.natAbs := by split_ifs at hab <;> omega
    rcases Int.natAbs_eq_natAbs_iff.1 h1 with h | h
    · exact h
    · split_ifs at hab <;> omega
  have log_height_le_lem_26 : ∀ n, φ n / 4 = n.natAbs / 2 := by
    intro n
    simp only [φ]
    split_ifs <;> omega
  calc ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) = ∑' n : ℤ,
        (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4)) (φ n) := by
        simp only [log_height_le_lem_26]
    _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (k / 4) := ENNReal.tsum_comp_le_tsum_of_injective hφ
        (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4))
    _ = 8 := by
        have := sum_le_lem_826 0
        simpa using this

theorem sum_prod_eq_lem_96 (g : ℤ → ℝ≥0∞) : ∀ s : ℕ, ∑' e : Fin s → ℤ, ∏ i, g (e i) = (∑' n, g n) ^ s
  | 0 => by simp
  | s + 1 => by
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq]
    refine (ENNReal.tsum_prod (f := fun a b => ∏ i,
        g ((Fin.consEquiv fun _ => ℤ) (a, b) i))).trans ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_prod_eq_lem_96 g s, pow_succ]
    try ring

theorem combinatorics_graph_le_lem_1898 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by gcongr

theorem combinatorics_graph_le_lem_2358 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr

theorem combinatorics_graph_eq_lem_4526 (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

theorem combinatorics_graph_eq_lem_3798 (c n t : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = ((c * 2 ^ t : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + n) := by
  push_cast
  rw [pow_add, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ t), mul_comm ((2 : ℝ≥0∞) ^ t),
      combinatorics_graph_eq_lem_4526,
    one_mul]

theorem combinatorics_graph_le_lem_2982 {a b k j : ℕ} (h : a * 2 ^ j ≤ b * 2 ^ k) :
    (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j := by
  rw [combinatorics_graph_eq_lem_3798 a k j, combinatorics_graph_eq_lem_3798 b j k, add_comm k j]
  gcongr

theorem combinatorics_graph_le_lem_328 {a b k j : ℕ} (h : (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j) :
    a * 2 ^ j ≤ b * 2 ^ k := by
  rw [combinatorics_graph_eq_lem_3798 a k j, combinatorics_graph_eq_lem_3798 b j k, add_comm k j] at h
  have h2 := combinatorics_graph_le_lem_1898 h (2 ^ (j + k))
  rw [mul_assoc, mul_assoc, combinatorics_graph_eq_lem_4526, mul_one, mul_one] at h2
  exact_mod_cast h2

theorem combinatorics_graph_le_lem_2538 {a c : ℝ≥0∞} {k : ℕ} (h : 2 ^ k * a ≤ c) : a ≤ c * 2⁻¹ ^ k :=
  calc a = 2⁻¹ ^ k * (2 ^ k * a) := by rw [← mul_assoc, combinatorics_graph_eq_lem_4526, one_mul]
    _ ≤ 2⁻¹ ^ k * c := by gcongr
    _ = c * 2⁻¹ ^ k := mul_comm _ _

theorem combinatorics_graph_le_lem_2810 {a : ℝ≥0∞} (ha : a ≤ 1) {i j : ℕ} (h : i ≤ j) : a ^ j ≤ a ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc a ^ i * a ^ k ≤ a ^ i * 1 := by gcongr; exact pow_le_one₀ (zero_le) ha
    _ = a ^ i := mul_one _

theorem combinatorics_graph_exists_of_sum_lem_12 {x Q a b : ℝ≥0∞} (L R : ℕ → ℕ) (h_ne_zero_hyp_604 : Q ≠ 0) (h_step_hyp_45786 : Q ≠ ⊤)
    (hL : ∑' w, x ^ w * (L w : ℝ≥0∞) ≤ a * Q) (hR : b * Q ≤ ∑' w, x ^ w * (R w : ℝ≥0∞))
    (hab : a < b) :
    ∃ w, L w < R w := by
  by_contra h
  push_neg at h
  have h1 : b * Q ≤ a * Q :=
    hR.trans ((ENNReal.tsum_le_tsum fun w =>
        combinatorics_graph_le_lem_2358 (Nat.cast_le.2 (h w)) _).trans hL)
  have h2 : b ≤ a := by
    have h3 := combinatorics_graph_le_lem_1898 h1 Q⁻¹
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel h_ne_zero_hyp_604 h_step_hyp_45786, mul_one, mul_one] at h3
  exact absurd hab (not_lt.2 h2)

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.CombinatoricsGraphNs430

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem core_arithmetic_eq_lem_16382 (hN : IsWittSubspaceExistsPred212 p) (hU : IsWittSubspaceLePred82 p) (hL : CoreArithmeticNs950 p) :
    IsWittSubspaceExistsPred136 p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, coeff_ne_zero_of_val_lem, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, coeff_ne_zero_of_val_lem, htop, fun i y =>
      ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

end

end
