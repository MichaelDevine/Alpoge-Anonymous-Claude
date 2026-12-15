module
public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CombinatoricsGraphNs766

open ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950 Polynomial

def mvpolyPolySuppDef_88 (N : ℕ) (f : ℤ[X]) : ℤ := ∑ n ∈ Finset.range N, |f.coeff n|

theorem combinatorics_graph_le_lem_2122 (N : ℕ) (f : ℤ[X]) : 0 ≤ mvpolyPolySuppDef_88 N f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem supp_le_of_mvpoly_poly_lem_16 (N : ℕ) (f g : ℤ[X]) : mvpolyPolySuppDef_88 N (f + g) ≤ mvpolyPolySuppDef_88 N f + mvpolyPolySuppDef_88 N g := by
  unfold mvpolyPolySuppDef_88
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact abs_add_le _ _

theorem coeff_abs_le_lem_22 (N : ℕ) (a : ℤ) (f : ℤ[X]) : mvpolyPolySuppDef_88 N (C a * f) = |a| * mvpolyPolySuppDef_88 N f := by
  unfold mvpolyPolySuppDef_88
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [coeff_C_mul, abs_mul]

theorem coeff_abs_le_lem_6 (N : ℕ) (f : ℤ[X]) : mvpolyPolySuppDef_88 N (X * f) ≤ mvpolyPolySuppDef_88 N f := by
  unfold mvpolyPolySuppDef_88
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', coeff_X_mul_zero, abs_zero, add_zero, Finset.sum_range_succ]
    simp_rw [coeff_X_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem coeff_abs_le_lem_30 (N : ℕ) : mvpolyPolySuppDef_88 N 1 ≤ 1 := by
  unfold mvpolyPolySuppDef_88
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp [coeff_one]

def CombinatoricsGraphNs592 (N : ℕ) (p : ℤ[X]) (c : ℤ) : Prop :=
  ∀ f : ℤ[X], mvpolyPolySuppDef_88 N (p * f) ≤ c * mvpolyPolySuppDef_88 N f

theorem combinatorics_graph_le_lem_2156 (N : ℕ) : CombinatoricsGraphNs592 N 1 1 := fun f => by rw [one_mul, one_mul]

theorem CombinatoricsGraphNs592.mul {N : ℕ} {p q : ℤ[X]} {c d : ℤ} (hp : CombinatoricsGraphNs592 N p c) (hq : CombinatoricsGraphNs592 N q d)
    (hc : 0 ≤ c) : CombinatoricsGraphNs592 N (p * q) (c * d) := fun f => by
  rw [mul_assoc, mul_assoc]
  exact (hp _).trans (mul_le_mul_of_nonneg_left (hq f) hc)

theorem CombinatoricsGraphNs592.mono {N : ℕ} {p : ℤ[X]} {c c' : ℤ} (hp : CombinatoricsGraphNs592 N p c) (h : c ≤ c') :
    CombinatoricsGraphNs592 N p c' := fun f =>
  (hp f).trans (mul_le_mul_of_nonneg_right h (combinatorics_graph_le_lem_2122 N f))

theorem CombinatoricsGraphNs592.pow {N : ℕ} {p : ℤ[X]} {c : ℤ} (hp : CombinatoricsGraphNs592 N p c) (hc : 0 ≤ c) (e : ℕ) :
    CombinatoricsGraphNs592 N (p ^ e) (c ^ e) := by
  induction e with
  | zero => simpa using combinatorics_graph_le_lem_2156 N
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hp (pow_nonneg hc e)

theorem CombinatoricsGraphNs592.sum_prod_mem_of_mvpoly_poly_lem {N : ℕ} {ι : Type*} (s : Finset ι) (p : ι → ℤ[X]) (c : ι → ℤ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hp : ∀ i ∈ s, CombinatoricsGraphNs592 N (p i) (c i)) :
    CombinatoricsGraphNs592 N (∏ i ∈ s, p i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using combinatorics_graph_le_lem_2156 N
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        (fun i hi => hp i (Finset.mem_insert_of_mem hi)))
      (hc a (Finset.mem_insert_self a s))

theorem abs_prod_eq_lem_2 (N : ℕ) (a : ℤ) : CombinatoricsGraphNs592 N (X + C a) (1 + |a|) := fun f => by
  rw [add_mul, add_mul, one_mul, ← coeff_abs_le_lem_22]
  exact (supp_le_of_mvpoly_poly_lem_16 N _ _).trans (add_le_add (coeff_abs_le_lem_6 N f) le_rfl)

variable {k : ℕ} (node : Fin k → ℤ)

theorem abs_prod_le_lem_26 (r : ℤ) : taylor r (polyProdDef_16 node) = ∏ w, (X + C (r - node w)) := by
  rw [taylor_apply, polyProdDef_16, prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem abs_le_lem_532 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ)
    (x y : Fin (2 * b) × Fin k) : |IsPolynomialRingsExistsPred124 node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) := by
  have h_lt_hyp_1960 : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have h_le_hyp_338 : (0 : ℤ) ≤ 2 * H + 1 := by linarith
  have matrixLinearDef_1242 : ∀ (N : ℕ) (a : ℤ), |a| ≤ 2 * H → CombinatoricsGraphNs592 N (X + C a) (2 * H + 1) :=
    fun N a ha => (abs_prod_eq_lem_2 N a).mono (by linarith)
  obtain ⟨⟨m, hm⟩, v⟩ := x
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := y
  have core_arithmetic_eq_lem_15176 := abs_le.1 (hn v)
  have hf : ∀ w ∈ (Finset.univ : Finset (Fin k)),
      CombinatoricsGraphNs592 (m + 1) (X + C (node v - node w)) (2 * H + 1) := by
    intro w _
    apply matrixLinearDef_1242
    have hw := abs_le.1 (hn w)
    rw [abs_le]
    constructor <;> linarith
  have hP := CombinatoricsGraphNs592.sum_prod_mem_of_mvpoly_poly_lem (N := m + 1) Finset.univ (fun w => X + C (node v - node w))
    (fun _ => (2 * H + 1 : ℤ)) (fun _ _ => h_le_hyp_338) hf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hP
  have hB : CombinatoricsGraphNs592 (m + 1) (taylor (node v) (X ^ i * polyProdDef_16 node ^ j))
      ((2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j) := by
    rw [taylor_mul, taylor_X_pow, taylor_pow, abs_prod_le_lem_26]
    exact ((matrixLinearDef_1242 _ _ (by rw [abs_le]; constructor <;> linarith)).pow h_le_hyp_338 i).mul
      (hP.pow (pow_nonneg h_le_hyp_338 k) j) (pow_nonneg h_le_hyp_338 i)
  have hc : (0 : ℤ) ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j := by positivity
  have hcoeff : |(taylor (node v) (X ^ i * polyProdDef_16 node ^ j)).coeff m|
      ≤ mvpolyPolySuppDef_88 (m + 1) (taylor (node v) (X ^ i * polyProdDef_16 node ^ j)) :=
    Finset.single_le_sum (f := fun n => |(taylor (node v) (X ^ i * polyProdDef_16 node ^ j)).coeff n|)
      (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ m)
  have h1 := hB 1
  rw [mul_one] at h1
  have hidx : i + k * j ≤ 6 * k * b := by
    have h := Nat.mul_le_mul_left k (show j + 1 ≤ 2 * b by omega)
    nlinarith
  calc |IsPolynomialRingsExistsPred124 node b (⟨m, hm⟩, v) (⟨j, hj⟩, ⟨i, hi⟩)|
      = |(taylor (node v) (X ^ i * polyProdDef_16 node ^ j)).coeff m| := rfl
    _ ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j :=
      hcoeff.trans (h1.trans (mul_le_of_le_one_right hc (coeff_abs_le_lem_30 _)))
    _ = (2 * H + 1) ^ (i + k * j) := by rw [pow_add, pow_mul]
    _ ≤ (4 * H : ℤ) ^ (i + k * j) := pow_le_pow_left₀ h_le_hyp_338 (by linarith) _
    _ ≤ (4 * H : ℤ) ^ (6 * k * b) := pow_le_pow_right₀ (by linarith) hidx

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.CombinatoricsGraphNs766
