module
public import Proofs.WittVector.WittMvpolyFinrank
public import Foundations.MvPolynomial.MvpolyPolyEnnrealLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open scoped ENNReal

theorem finsupp_eq_lem_47 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (aux_sym_10461 p) (Finsupp.equivFunOnFinite.symm a) = p * aux_sym_6310.aux_sym_87.wt (aux_sym_6310.aux_sym_6277 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • aux_sym_10461 p v) (fun _ => zero_smul ℕ _), aux_sym_6310.aux_sym_87.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, aux_sym_10461, aux_sym_6310.aux_sym_6277, pow_succ]
  ring

theorem finsupp_lem_31 (p : ℕ) {s m : ℕ} (i : Fin s) (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (aux_sym_1715 p i) (Finsupp.equivFunOnFinite.symm a) = p * aux_sym_6310.aux_sym_87.wt (aux_sym_6310.aux_sym_6729 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • aux_sym_1715 p i v) (fun _ => zero_smul ℕ _), aux_sym_6310.aux_sym_87.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, aux_sym_1715, aux_sym_6310.aux_sym_6729]
  split_ifs <;> ring

theorem finsupp_of_ennreal_nnreal_lem (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    ennrealFinsuppSumDef p (m := m + 1) x A =
      aux_sym_6310.aux_sym_127 (n := s) (m := m) (x ^ p) (aux_sym_6310.aux_sym_6277 p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold ennrealFinsuppSumDef aux_sym_6310.aux_sym_127
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, finsupp_eq_lem_47, pow_mul]
  · simp only [h, ↓reduceIte]

theorem finsupp_le_of_ennreal_nnreal_lem_3 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * ennrealFinsuppSumDef p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (aux_sym_1715 p i) b) ≤
      2 * 2 ^ h * ennrealFinsuppSumDef p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [finsupp_of_ennreal_nnreal_lem, finsupp_of_ennreal_nnreal_lem, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * aux_sym_6310.aux_sym_127 ((z ^ p) ^ 2) (aux_sym_6310.aux_sym_6277 p)
        (fun a => K < Finsupp.weight (aux_sym_1715 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * aux_sym_6310.aux_sym_127 ((z ^ p) ^ 2) (aux_sym_6310.aux_sym_6277 p) (fun a => 2 * u * p ^ m < a.wt (aux_sym_6310.aux_sym_6729 p i)) := by
        gcongr
        refine aux_sym_6310.AuxNs20.aux_sym_6856 _ _ fun a ha => ?_
        rw [finsupp_lem_31] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := aux_sym_6310.aux_lem_12908 hp hz' hh i

theorem finsupp_le_of_prime_ennreal_lem (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * ennrealFinsuppSumDef p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (aux_sym_1715 p i) b) ≤
      4 * ennrealFinsuppSumDef p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with h_step_4499
  have hz2 : z ^ 2 = x := by
    rw [h_step_4499, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := finsupp_le_of_ennreal_nnreal_lem_3 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := ennrealFinsuppSumDef p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (aux_sym_1715 p i) b)
  set Z := ennrealFinsuppSumDef p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have aux_sym_8036 : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right aux_sym_8036 hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end aux_sym_5167.aux_sym_10678.AuxNs27

theorem aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_11 : ∀ (p : ℕ) [Fact p.Prime], aux_sym_5167.aux_sym_10678.AuxNs27.ennrealFinsuppDef p := by
  intro p _ s l x _ _ _ hx i y
  refine aux_sym_5167.aux_sym_10678.AuxNs27.finsupp_le_of_prime_ennreal_lem p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
