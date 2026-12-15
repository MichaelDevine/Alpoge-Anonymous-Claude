import Proofs.MatrixLinear.MatrixLinearNs1342MvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IsMvpolyPolyEqPred104 r} {s : Finset (IsMvpolyPolyEqPred104 r)} {col I : Finset (Fin r)} {i : Fin r}

theorem polynomial_rings_le_lem_8 {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]
theorem polynomial_rings_not_lem_24 (a : ℤ) : (-1 : ℂ) ^ a * (-1) ^ a = 1 := by rw [← mul_zpow]; simp
variable (A col) in
def matrix_det_ne_zero_of_lin_indep_lem_4 (v u : IsMvpolyPolyEqPred104 r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (A *ᵥ u) i
theorem artin_galois_not_lem_62 : matrix_det_ne_zero_of_lin_indep_lem_4 A col v u * matrix_det_ne_zero_of_lin_indep_lem_4 A col v u = 1 := polynomial_rings_not_lem_24 _
theorem core_arithmetic_ne_lem_38 : sumDef_8 A ϖ col (u + v) m = sumDef_8 A ϖ col u m * sumDef_8 A ϖ col v m := by
  simp only [sumDef_8, Pi.add_apply, add_mul, sum_add_distrib, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
theorem ArtinGaloisNs2632.mvpoly_poly_eq_lem_14 (h : ArtinGaloisNs2632 A I v) : ArtinGaloisNs2632 A I (-v) := ⟨by simpa [mulVec_neg] using h.1, fun i a => by simp [h.2 i a]⟩
theorem ArtinGaloisNs2632.mono {I' : Finset (Fin r)} (h : ArtinGaloisNs2632 A I v) (l : I ⊆ I') : ArtinGaloisNs2632 A I' v := ⟨h.1, fun i a => h.2 i fun b => a (l b)⟩
theorem ArtinGaloisNs2632.ex (h : ArtinGaloisNs2632 A I v) : ∃ i ∈ I, 0 < v i * (A *ᵥ v) i := by
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (A *ᵥ v) i)
    (by rw [sum_const_zero]; exact two_pos.trans_eq h.1.symm)
  exact ⟨i, by_contra fun n => by simp [h.2 i n] at p, p⟩
theorem ArtinGaloisNs2632.IsPolynomialRingsIffPred48 (h : ArtinGaloisNs2632 A I v) : IsPolynomialRingsIffPred48 I v = 0 := sum_eq_zero fun i a => h.2 i (mem_compl.1 a)
theorem matrix_linear_mem_lem_666 : IsPolynomialRingsIffPred48 I (u + v) = IsPolynomialRingsIffPred48 I u + IsPolynomialRingsIffPred48 I v := sum_add_distrib
theorem mvpoly_poly_mem_lem_184 (h : ArtinGaloisNs2632 A I v) : zmodDef_102 A ϖ s col v ∈ complexAnalyticDef_6 A ϖ s col I := Submodule.subset_span (.inl ⟨v, h, rfl⟩)
variable (A ϖ s) in
def PolynomialRingsNs216 (v : IsMvpolyPolyEqPred104 r) : CombinatoricsGraphNs978 s := matrix_linear_le_lem_12 fun p => v ⬝ᵥ wt A ϖ p
theorem matrix_linear_eq_zero_lem_1400 : PolynomialRingsNs216 A ϖ s (Pi.single i 1) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by simp [PolynomialRingsNs216, matrix_linear_le_lem_12]
theorem submodule_matrix_sum_lt_lem (h : ∀ i ∉ I, v i = 0) : PolynomialRingsNs216 A ϖ s v ∈ complexAnalyticDef_6 A ϖ s col I := by
  rw [show PolynomialRingsNs216 A ϖ s v = ∑ i, (v i : ℂ) • diagonal fun p : s => (wt A ϖ p i : ℂ) from Matrix.ext fun p q => by
    by_cases e : p = q <;> simp [PolynomialRingsNs216, matrix_linear_le_lem_12, e, dotProduct, Matrix.sum_apply]]
  refine sum_mem fun i _ => ?_
  by_cases a : i ∈ I
  exacts [Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, a, rfl⟩)), by simp [h i a]]
theorem card_abs_le_of_matrix_lem_16 {P : Submodule ℂ (CombinatoricsGraphNs978 s)} (a : ∀ v, ArtinGaloisNs2632 A I v → zmodDef_102 A ϖ s col v ∈ P) (b : ∀ i ∈ I, PolynomialRingsNs216 A ϖ s (Pi.single i 1) ∈ P) :
    complexAnalyticDef_6 A ϖ s col I ≤ P := Submodule.span_le.2 (by
  rintro _ (⟨v, h, rfl⟩ | ⟨i, h, rfl⟩)
  exacts [a v h, Set.mem_of_eq_of_mem matrix_linear_eq_zero_lem_1400.symm (b i h)])
theorem mvpoly_poly_tot_deg_le_lem {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d' q) :
    diagonal d * zmodDef_102 A ϖ s col v = zmodDef_102 A ϖ s col v * diagonal d' := Matrix.ext fun p q => by
  simp only [diagonal_mul, mul_diagonal, zmodDef_102, of_apply]
  split_ifs with e
  exacts [h p q e ▸ mul_comm _ _, by simp]
theorem derivCoeffDef_4 {d : s → ℤ} {c : ℤ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d q + c) :
    matrix_linear_le_lem_12 d * zmodDef_102 A ϖ s col v - zmodDef_102 A ϖ s col v * matrix_linear_le_lem_12 d = (c : ℂ) • zmodDef_102 A ϖ s col v := by
  rw [matrix_linear_le_lem_12, mvpoly_poly_tot_deg_le_lem (d' := fun q => d q + c) fun p q e => by rw [h p q e, Int.cast_add], ← mul_sub, diagonal_sub]
  simp [← smul_eq_mul_diagonal]

namespace MatrixLinearNs2862
variable (w : MatrixLinearNs2862 A ϖ s col)
include w
theorem polynomial_rings_eq_lem_7108 (v : IsMvpolyPolyEqPred104 r) : v ᵥ* A = A *ᵥ v := by rw [← mulVec_transpose, w.sym]
theorem supp_coeff_eq_lem_16 (u v : IsMvpolyPolyEqPred104 r) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by rw [dotProduct_mulVec, w.polynomial_rings_eq_lem_7108, dotProduct_comm]
theorem coreArithmeticDef_1110 (m v : IsMvpolyPolyEqPred104 r) : wt A ϖ (m + v) = wt A ϖ m - A *ᵥ v := by rw [wt, wt, add_vecMul, w.polynomial_rings_eq_lem_7108 v, sub_sub]
theorem deriv_eq_zero_lem (v : IsMvpolyPolyEqPred104 r) (i : Fin r) (c : ℤ) : v ⬝ᵥ A *ᵥ Pi.single i c = c * (A *ᵥ v) i := by rw [w.supp_coeff_eq_lem_16, single_dotProduct]
theorem polynomial_rings_exists_lem_12 (i : Fin r) (c : ℤ) : (A *ᵥ Pi.single i c) i = 2 * c := by simp [w.two]
theorem cont_measurable_norm_eq_lem (u v : IsMvpolyPolyEqPred104 r) : (u + v) ⬝ᵥ A *ᵥ (u + v) = u ⬝ᵥ A *ᵥ u + 2 * (u ⬝ᵥ A *ᵥ v) + v ⬝ᵥ A *ᵥ v := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, w.supp_coeff_eq_lem_16 v u]; ring
theorem artin_galois_eq_lem_4368 (a : i ∈ I) {c : ℤ} (h : ∀ i ∉ I, v i = 0) (n : v ⬝ᵥ A *ᵥ v + 2 * (c * (A *ᵥ v) i) + c * (2 * c) = 2) :
    ArtinGaloisNs2632 A I (v + Pi.single i c) := ⟨by rwa [w.cont_measurable_norm_eq_lem, w.deriv_eq_zero_lem, w.deriv_eq_zero_lem, w.polynomial_rings_exists_lem_12], fun j b => by simp [h j b, ne_of_mem_of_not_mem a b]⟩
theorem matrix_linear_eq_zero_lem_142 (a : i ∈ I) : ArtinGaloisNs2632 A I (Pi.single i 1) := by simpa using w.artin_galois_eq_lem_4368 (v := 0) (c := 1) a (by simp) (by simp)
theorem propIndicator {P : IsMvpolyPolyEqPred104 r → Prop} (z : P 0) (h : ∀ m ∈ s, ∀ i, wt A ϖ m i = 1 → P m → P (m + Pi.single i 1)) : ∀ m ∈ s, P m := by
  classical
  by_contra! n
  obtain ⟨m, a, b⟩ := exists_min_image {m ∈ s | ¬ P m} (fun m => ∑ i, m i) (n.imp fun m => mem_filter.2)
  obtain ⟨a, c⟩ := mem_filter.1 a
  obtain ⟨i, e⟩ := w.deriv_norm_integral_le_lem_2 m a fun e => c (e ▸ z)
  have k := e ▸ w.norm_le_lem_972 m a i
  have := b _ (mem_filter.2 ⟨k, fun q => c (by
    simpa [add_assoc, ← Pi.single_add] using h _ k i (by rw [w.coreArithmeticDef_1110, Pi.sub_apply, w.polynomial_rings_exists_lem_12, e]; rfl) q)⟩)
  simp [sum_add_distrib] at this
theorem convex_measure_eq_lem_10 (a : m ∈ s) (b : m + v ∈ s) : 2 * (v ⬝ᵥ wt A ϖ m) = v ⬝ᵥ A *ᵥ v := by
  have k := w.propIndicator (P := fun m => 2 * (m ⬝ᵥ ϖ) = m ⬝ᵥ A *ᵥ m) (by simp) fun m _ i e q => by
    rw [wt, w.polynomial_rings_eq_lem_7108, Pi.sub_apply] at e
    rw [w.cont_measurable_norm_eq_lem, w.deriv_eq_zero_lem, w.deriv_eq_zero_lem, w.polynomial_rings_exists_lem_12, add_dotProduct, single_dotProduct]
    omega
  have := k _ b
  rw [w.cont_measurable_norm_eq_lem, add_dotProduct, w.supp_coeff_eq_lem_16 m v] at this
  rw [wt, w.polynomial_rings_eq_lem_7108, dotProduct_sub]
  linarith [k _ a]
theorem core_arithmetic_prop_lem_2778 {P : IsMvpolyPolyEqPred104 r → Prop} (z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → P (Pi.single i c)) (h : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 →
    ∀ v, ArtinGaloisNs2632 A I v → c * (A *ᵥ v) i = -1 → P v → P (v + Pi.single i c)) (a : ArtinGaloisNs2632 A I v) : P v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, b, p⟩ := a.ex
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ 0 < c * (A *ᵥ v) i ∧ (v i + -c).natAbs < (v i).natAbs := by
    rcases mul_pos_iff.1 p with p | p
    exacts [⟨1, .inl rfl, by omega, by omega⟩, ⟨-1, .inr rfl, by omega, by omega⟩]
  have k : v = v + Pi.single i (-c) + Pi.single i c := by simp [add_assoc, ← Pi.single_add]
  rw [k]
  by_cases q : v + Pi.single i (-c) = 0
  · rw [q, zero_add]; exact z i b c c1
  have := w.pos _ q
  rw [w.cont_measurable_norm_eq_lem, w.deriv_eq_zero_lem, w.deriv_eq_zero_lem, w.polynomial_rings_exists_lem_12, a.1] at this
  have t := w.artin_galois_eq_lem_4368 (c := -c) b a.2 (by rw [a.1]; rcases c1 with rfl | rfl <;> omega)
  refine h i b c c1 _ t ?_ (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, by simpa using matrix_linear_eq_lem_12938⟩) t rfl)
  · rw [mulVec_add, Pi.add_apply, w.polynomial_rings_exists_lem_12]
    rcases c1 with rfl | rfl <;> omega
  · by_cases q : j = i
    exacts [by simpa [q] using matrix_linear_eq_lem_12938.le, by simp [q]]
theorem core_arithmetic_le_lem_5026 (h : ArtinGaloisNs2632 A I v) : ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s) := by
  have z : ∀ i c, c = 1 ∨ c = -1 → ∀ m ∈ s, c * wt A ϖ m i ≤ 1 ∧ (c * wt A ϖ m i = 1 → m + Pi.single i c ∈ s) := fun i c a m b => by
    have := abs_le.1 (w.IsMvpolyPolyCardExistsPred10 m b i)
    exact ⟨by rcases a with rfl | rfl <;> omega, fun e => (by rcases a with rfl | rfl <;> omega : wt A ϖ m i = c) ▸ w.norm_le_lem_972 m b i⟩
  refine w.core_arithmetic_prop_lem_2778 (P := fun v => ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s))
    (fun i _ c a => by simpa only [single_dotProduct] using z i c a) (fun i _ c a v _ e ih m b => ?_) h
  rw [add_dotProduct, single_dotProduct]
  have k := ih m b
  rcases (z i c a m b).1.eq_or_lt with q | q
  · have := ih _ ((z i c a m b).2 q)
    rw [w.coreArithmeticDef_1110, dotProduct_sub, w.deriv_eq_zero_lem, add_right_comm, add_assoc] at this
    exact ⟨by omega, fun t => this.2 (by omega)⟩
  · exact ⟨by omega, fun t => add_assoc m _ _ ▸ (z i c a _ (k.2 (by omega))).2 (by rw [w.coreArithmeticDef_1110, Pi.sub_apply, mul_sub]; omega)⟩
theorem up (h : ArtinGaloisNs2632 A I v) (a : m ∈ s) : (m + v ∈ s ↔ v ⬝ᵥ wt A ϖ m = 1) ∧ -1 ≤ v ⬝ᵥ wt A ϖ m ∧ v ⬝ᵥ wt A ϖ m ≤ 1 :=
  ⟨⟨fun b => by have := w.convex_measure_eq_lem_10 a b; rw [h.1] at this; omega, (w.core_arithmetic_le_lem_5026 h m a).2⟩,
    by have := (w.core_arithmetic_le_lem_5026 h.mvpoly_poly_eq_lem_14 m a).1; rw [neg_dotProduct] at this; omega, (w.core_arithmetic_le_lem_5026 h m a).1⟩
theorem matrix_linear_eq_lem_10968 : sumDef_8 A ϖ col v (m + u) = sumDef_8 A ϖ col v m * matrix_det_ne_zero_of_lin_indep_lem_4 A col v u := by
  rw [sumDef_8, sumDef_8, matrix_det_ne_zero_of_lin_indep_lem_4, ← zpow_add₀ (by norm_num)]
  exact polynomial_rings_le_lem_8 ⟨-∑ i ∈ col, v i * (A *ᵥ u) i, by simp only [w.coreArithmeticDef_1110, Pi.sub_apply, mul_sub, sum_sub_distrib]; ring⟩
theorem sum_mem_lem_1080 : matrix_det_ne_zero_of_lin_indep_lem_4 A col u v = (-1) ^ (u ⬝ᵥ A *ᵥ v) * matrix_det_ne_zero_of_lin_indep_lem_4 A col v u := by
  rw [matrix_det_ne_zero_of_lin_indep_lem_4, matrix_det_ne_zero_of_lin_indep_lem_4, ← zpow_add₀ (by norm_num)]
  refine polynomial_rings_le_lem_8 ((congrArg Even (?_ : _ = ∑ i, ∑ j, u i * (A i j * v j) * ((if i ∈ col then 1 else 0) -
    (1 + if j ∈ col then 1 else 0)))).mpr (even_sum _ fun i _ => even_sum _ fun j _ => ?_))
  · simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_one, mul_zero, mulVec, dotProduct, mul_sum,
      sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
    congr 2
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← congrFun₂ w.sym j i, transpose_apply]; ring)
  by_cases e : i = j
  · rw [e, w.two]
    exact ((even_two.mul_right _).mul_left _).mul_right _
  by_cases z : A i j = 0
  · simp [z]
  · refine Even.mul_left ?_ _
    simp only [w.col i j e z]
    by_cases q : j ∈ col <;> simp [q]
theorem matrixDef_688 (p q : s) : (zmodDef_102 A ϖ s col u * zmodDef_102 A ϖ s col v) p q =
    if p.1 + u ∈ s then matrix_det_ne_zero_of_lin_indep_lem_4 A col v u * zmodDef_102 A ϖ s col (u + v) p q else 0 := by
  rw [mul_apply]
  split_ifs with a
  · rw [sum_eq_single ⟨_, a⟩ (fun k _ n => by simp [zmodDef_102, mt Subtype.ext n]) (by simp)]
    simp only [zmodDef_102, of_apply, if_true, add_assoc, w.matrix_linear_eq_lem_10968, core_arithmetic_ne_lem_38]
    split_ifs <;> ring
  · exact sum_eq_zero fun k _ => by simp [zmodDef_102, ne_of_mem_of_not_mem k.2 a]
theorem matrix_linear_le_of_matrix_lem_2 (a : ArtinGaloisNs2632 A I u) (b : ArtinGaloisNs2632 A I v) (c : -1 ≤ u ⬝ᵥ A *ᵥ v) : zmodDef_102 A ϖ s col u * zmodDef_102 A ϖ s col v - zmodDef_102 A ϖ s col v * zmodDef_102 A ϖ s col u =
    (if u ⬝ᵥ A *ᵥ v = -1 then matrix_det_ne_zero_of_lin_indep_lem_4 A col v u else 0) • zmodDef_102 A ϖ s col (u + v) := Matrix.ext fun p q => by
  by_cases e : q.1 = p.1 + (u + v)
  · have := w.convex_measure_eq_lem_10 p.2 (e ▸ q.2)
    obtain ⟨a1, a2, a3⟩ := w.up a p.2
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := w.up b p.2
    rw [w.cont_measurable_norm_eq_lem, a.1, b.1, add_dotProduct] at this
    simp only [Matrix.sub_apply, w.matrixDef_688, a1, mvpoly_poly_eq_lem_1986, add_comm v u, w.sum_mem_lem_1080 (u := u) (v := v), Matrix.smul_apply, smul_eq_mul]
    obtain h | h : u ⬝ᵥ A *ᵥ v = -1 ∨ u ⬝ᵥ A *ᵥ v = 0 := by omega
    all_goals simp only [h]; split_ifs <;> first | omega | contradiction | simp
  · simp only [Matrix.sub_apply, w.matrixDef_688, add_comm v u]
    simp [zmodDef_102, e]
theorem MatrixLinearNs312 : (zmodDef_102 A ϖ s col v)ᵀ = matrix_det_ne_zero_of_lin_indep_lem_4 A col (-v) v • zmodDef_102 A ϖ s col (-v) := Matrix.ext fun p q => by
  simp only [zmodDef_102, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul, eq_add_neg_iff_add_eq, eq_comm (a := p.1)]
  split_ifs with e
  · rw [← e, w.matrix_linear_eq_lem_10968, mul_left_comm, artin_galois_not_lem_62, mul_one]
    exact polynomial_rings_le_lem_8 ⟨_, by simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, sub_neg_eq_add]; rfl⟩
  · simp
theorem abs_eq_zero_lem_334 (h : ArtinGaloisNs2632 A I v) : zmodDef_102 A ϖ s col v * (zmodDef_102 A ϖ s col v)ᵀ = idealSumDef {p | v ⬝ᵥ wt A ϖ p.1 = 1} ∧
    (zmodDef_102 A ϖ s col v)ᵀ * zmodDef_102 A ϖ s col v = idealSumDef {p | v ⬝ᵥ wt A ϖ p.1 = -1} ∧ zmodDef_102 A ϖ s col v * zmodDef_102 A ϖ s col v = 0 := by
  have z : zmodDef_102 A ϖ s col 0 = 1 := Matrix.ext fun p q => by simp [zmodDef_102, sumDef_8, one_apply, eq_comm]
  have k : matrix_det_ne_zero_of_lin_indep_lem_4 A col v (-v) = matrix_det_ne_zero_of_lin_indep_lem_4 A col (-v) v := by simp [matrix_det_ne_zero_of_lin_indep_lem_4, mulVec_neg]
  refine ⟨Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_⟩
  · by_cases e : p = q <;> simp [w.MatrixLinearNs312, w.matrixDef_688, z, (w.up h q.2).1, idealSumDef, e, artin_galois_not_lem_62]
  · by_cases e : p = q <;> simp [w.MatrixLinearNs312, w.matrixDef_688, z, (w.up h.mvpoly_poly_eq_lem_14 q.2).1, idealSumDef, e, artin_galois_not_lem_62, k, neg_eq_iff_eq_neg]
  · have : q.1 ≠ p.1 + (v + v) := fun e => by
      have := w.convex_measure_eq_lem_10 p.2 (e ▸ q.2)
      rw [w.cont_measurable_norm_eq_lem, h.1, add_dotProduct] at this
      have := (w.up h p.2).2.2
      omega
    rw [w.matrixDef_688]
    simp [zmodDef_102, this]
theorem matrix_linear_eq_lem_8816 (h : ArtinGaloisNs2632 A I v) : zmodDef_102 A ϖ s col v * (zmodDef_102 A ϖ s col v)ᵀ - (zmodDef_102 A ϖ s col v)ᵀ * zmodDef_102 A ϖ s col v = PolynomialRingsNs216 A ϖ s v := by
  rw [(w.abs_eq_zero_lem_334 h).1, (w.abs_eq_zero_lem_334 h).2.1, idealSumDef, idealSumDef, diagonal_sub]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨-, a, b⟩ := w.up h p.2
  simp only [mem_filter, mem_univ, true_and]
  generalize v ⬝ᵥ wt A ϖ p.1 = x at a b
  interval_cases x <;> simp
theorem MatrixLinearNs1970 : PolynomialRingsNs216 A ϖ s u * zmodDef_102 A ϖ s col v - zmodDef_102 A ϖ s col v * PolynomialRingsNs216 A ϖ s u = ((u ⬝ᵥ A *ᵥ v : ℤ) : ℂ) • zmodDef_102 A ϖ s col v :=
  derivCoeffDef_4 fun p q e => by rw [e, w.coreArithmeticDef_1110, dotProduct_sub, sub_add_cancel]
theorem submodule_mem_lem_360 (h : ArtinGaloisNs2632 A I v) : (zmodDef_102 A ϖ s col v)ᵀ ∈ complexAnalyticDef_6 A ϖ s col I := w.MatrixLinearNs312 ▸ Submodule.smul_mem _ _ (mvpoly_poly_mem_lem_184 h.mvpoly_poly_eq_lem_14)
theorem matrix_linear_eq_lem_1642 (p q : s) : zmodDef_102 A ϖ s col (Pi.single i 1) p q = if q.1 = p.1 + Pi.single i 1 then 1 else 0 := by
  refine ite_congr rfl (fun e => ?_) fun _ => rfl
  have := (w.up (w.matrix_linear_eq_zero_lem_142 (mem_univ i)) p.2).1.1 (e ▸ q.2)
  rw [single_dotProduct, one_mul] at this
  rw [sumDef_8, sum_eq_zero fun j _ => by by_cases q : j = i <;> simp [q, this], zpow_zero]
theorem tot_deg_le_lem_164 (i : Fin r) : ∃ m ∈ s, wt A ϖ m i = 1 := by
  classical
  have := (w.con.2 {i | ∃ m ∈ s, wt A ϖ m i ≠ 0} (subset_univ _) ((Function.ne_iff.1 w.z.2).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, 0, w.z.1, by simpa [wt] using h⟩) fun i a j _ z => by
      obtain ⟨m, b, c⟩ := (mem_filter.1 a).2
      refine mem_filter.2 ⟨mem_univ _, by_contra fun n => ?_⟩
      push Not at n
      have := n _ (w.norm_le_lem_972 m b i)
      simp [w.coreArithmeticDef_1110, n m b, c, ← congrFun₂ w.sym j i, z] at this).ge (mem_univ i)
  obtain ⟨m, a, b⟩ := (mem_filter.1 this).2
  have := abs_le.1 (w.IsMvpolyPolyCardExistsPred10 m a i)
  by_cases e : wt A ϖ m i = 1
  exacts [⟨m, a, e⟩, ⟨_, w.norm_le_lem_972 m a i, by rw [w.coreArithmeticDef_1110, Pi.sub_apply, w.polynomial_rings_exists_lem_12]; omega⟩]
theorem matrix_linear_ne_zero_lem_226 (i : Fin r) : zmodDef_102 A ϖ s col (Pi.single i 1) ≠ 0 := fun z => by
  obtain ⟨m, a, e⟩ := w.tot_deg_le_lem_164 i
  exact one_ne_zero (((w.matrix_linear_eq_lem_1642 _ _).trans (if_pos rfl)).symm.trans (congrFun₂ z ⟨m, a⟩ ⟨_, e ▸ w.norm_le_lem_972 m a i⟩))
end MatrixLinearNs2862

end PureShimura.MatrixLinearNs1342
