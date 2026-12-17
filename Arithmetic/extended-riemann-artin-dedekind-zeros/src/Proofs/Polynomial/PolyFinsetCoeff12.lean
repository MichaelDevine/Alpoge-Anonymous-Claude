module
public import Proofs.Polynomial.PolyMatrixFinset11

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs6776.PolyFinsetNs4

open aux_sym_10207.aux_sym_4778.AuxNs6776 Polynomial

def coeffSumDef_13 (N : ℕ) (f : ℤ[X]) : ℤ := ∑ n ∈ Finset.range N, |f.coeff n|

theorem le_of_poly_lem_90 (N : ℕ) (f : ℤ[X]) : 0 ≤ coeffSumDef_13 N f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem aux_le_lem_10104 (N : ℕ) (f g : ℤ[X]) : coeffSumDef_13 N (f + g) ≤ coeffSumDef_13 N f + coeffSumDef_13 N g := by
  unfold coeffSumDef_13
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact abs_add_le _ _

theorem eq_of_poly_lem_108 (N : ℕ) (a : ℤ) (f : ℤ[X]) : coeffSumDef_13 N (C a * f) = |a| * coeffSumDef_13 N f := by
  unfold coeffSumDef_13
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [coeff_C_mul, abs_mul]

theorem le_of_poly_lem_15 (N : ℕ) (f : ℤ[X]) : coeffSumDef_13 N (X * f) ≤ coeffSumDef_13 N f := by
  unfold coeffSumDef_13
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', coeff_X_mul_zero, abs_zero, add_zero, Finset.sum_range_succ]
    simp_rw [coeff_X_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem aux_le_lem_4977 (N : ℕ) : coeffSumDef_13 N 1 ≤ 1 := by
  unfold coeffSumDef_13
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp [coeff_one]

def AuxNs3856 (N : ℕ) (p : ℤ[X]) (c : ℤ) : Prop :=
  ∀ f : ℤ[X], coeffSumDef_13 N (p * f) ≤ c * coeffSumDef_13 N f

theorem aux_lem_23122 (N : ℕ) : AuxNs3856 N 1 1 := fun f => by rw [one_mul, one_mul]

theorem AuxNs3856.mul {N : ℕ} {p q : ℤ[X]} {c d : ℤ} (hp : AuxNs3856 N p c) (hq : AuxNs3856 N q d)
    (hc : 0 ≤ c) : AuxNs3856 N (p * q) (c * d) := fun f => by
  rw [mul_assoc, mul_assoc]
  exact (hp _).trans (mul_le_mul_of_nonneg_left (hq f) hc)

theorem AuxNs3856.mono {N : ℕ} {p : ℤ[X]} {c c' : ℤ} (hp : AuxNs3856 N p c) (h : c ≤ c') :
    AuxNs3856 N p c' := fun f =>
  (hp f).trans (mul_le_mul_of_nonneg_right h (le_of_poly_lem_90 N f))

theorem AuxNs3856.pow {N : ℕ} {p : ℤ[X]} {c : ℤ} (hp : AuxNs3856 N p c) (hc : 0 ≤ c) (e : ℕ) :
    AuxNs3856 N (p ^ e) (c ^ e) := by
  induction e with
  | zero => simpa using aux_lem_23122 N
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hp (pow_nonneg hc e)

theorem AuxNs3856.aux_decl_100 {N : ℕ} {ι : Type*} (s : Finset ι) (p : ι → ℤ[X]) (c : ι → ℤ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hp : ∀ i ∈ s, AuxNs3856 N (p i) (c i)) :
    AuxNs3856 N (∏ i ∈ s, p i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_23122 N
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        (fun i hi => hp i (Finset.mem_insert_of_mem hi)))
      (hc a (Finset.mem_insert_self a s))

theorem aux_lem_8077 (N : ℕ) (a : ℤ) : AuxNs3856 N (X + C a) (1 + |a|) := fun f => by
  rw [add_mul, add_mul, one_mul, ← eq_of_poly_lem_108]
  exact (aux_le_lem_10104 N _ _).trans (add_le_add (le_of_poly_lem_15 N f) le_rfl)

variable {k : ℕ} (node : Fin k → ℤ)

theorem prod_eq_lem_82 (r : ℤ) : taylor r (polyProdDef_9 node) = ∏ w, (X + C (r - node w)) := by
  rw [taylor_apply, polyProdDef_9, prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem aux_le_lem_2502 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ)
    (x y : Fin (2 * b) × Fin k) : |aux_sym_2849 node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) := by
  have h_step_47210 : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have h_step_1207 : (0 : ℤ) ≤ 2 * H + 1 := by linarith
  have aux_sym_8385 : ∀ (N : ℕ) (a : ℤ), |a| ≤ 2 * H → AuxNs3856 N (X + C a) (2 * H + 1) :=
    fun N a ha => (aux_lem_8077 N a).mono (by linarith)
  obtain ⟨⟨m, hm⟩, v⟩ := x
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := y
  have aux_sym_6589 := abs_le.1 (hn v)
  have hf : ∀ w ∈ (Finset.univ : Finset (Fin k)),
      AuxNs3856 (m + 1) (X + C (node v - node w)) (2 * H + 1) := by
    intro w _
    apply aux_sym_8385
    have hw := abs_le.1 (hn w)
    rw [abs_le]
    constructor <;> linarith
  have hP := AuxNs3856.aux_decl_100 (N := m + 1) Finset.univ (fun w => X + C (node v - node w))
    (fun _ => (2 * H + 1 : ℤ)) (fun _ _ => h_step_1207) hf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hP
  have hB : AuxNs3856 (m + 1) (taylor (node v) (X ^ i * polyProdDef_9 node ^ j))
      ((2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j) := by
    rw [taylor_mul, taylor_X_pow, taylor_pow, prod_eq_lem_82]
    exact ((aux_sym_8385 _ _ (by rw [abs_le]; constructor <;> linarith)).pow h_step_1207 i).mul
      (hP.pow (pow_nonneg h_step_1207 k) j) (pow_nonneg h_step_1207 i)
  have hc : (0 : ℤ) ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j := by positivity
  have hcoeff : |(taylor (node v) (X ^ i * polyProdDef_9 node ^ j)).coeff m|
      ≤ coeffSumDef_13 (m + 1) (taylor (node v) (X ^ i * polyProdDef_9 node ^ j)) :=
    Finset.single_le_sum (f := fun n => |(taylor (node v) (X ^ i * polyProdDef_9 node ^ j)).coeff n|)
      (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ m)
  have h1 := hB 1
  rw [mul_one] at h1
  have hidx : i + k * j ≤ 6 * k * b := by
    have h := Nat.mul_le_mul_left k (show j + 1 ≤ 2 * b by omega)
    nlinarith
  calc |aux_sym_2849 node b (⟨m, hm⟩, v) (⟨j, hj⟩, ⟨i, hi⟩)|
      = |(taylor (node v) (X ^ i * polyProdDef_9 node ^ j)).coeff m| := rfl
    _ ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j :=
      hcoeff.trans (h1.trans (mul_le_of_le_one_right hc (aux_le_lem_4977 _)))
    _ = (2 * H + 1) ^ (i + k * j) := by rw [pow_add, pow_mul]
    _ ≤ (4 * H : ℤ) ^ (i + k * j) := pow_le_pow_left₀ h_step_1207 (by linarith) _
    _ ≤ (4 * H : ℤ) ^ (6 * k * b) := pow_le_pow_right₀ (by linarith) hidx

end aux_sym_10207.aux_sym_4778.AuxNs6776.PolyFinsetNs4
