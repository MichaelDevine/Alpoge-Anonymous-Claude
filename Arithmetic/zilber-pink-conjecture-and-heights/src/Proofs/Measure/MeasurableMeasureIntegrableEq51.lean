import Mathlib
import Proofs.Measure.MeasurableMeasureIntegrable162
set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open MeasureTheory Metric

theorem aux_eq_lem_4475 {n : ℕ} (L : MatrixSumStruct n) (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have hj : ∀ i j a b, (∑ l, ((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) -
      ∑ l, ((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R) = ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i j a b
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M a b : ℤ) : R)) (L.jac i j)
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    push_cast at h
    exact h
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  have e1 : ∀ l, (∑ i, x i * ((L.c i a l : ℤ) : R)) * (∑ j, y j * ((L.c j l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ l, (∑ j, y j * ((L.c j a l : ℤ) : R)) * (∑ i, x i * ((L.c i l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2]
  rw [Finset.sum_comm (f := fun l i => ∑ j, x i * y j * _), Finset.sum_comm (f := fun l i => ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)))]
  rw [← Finset.sum_sub_distrib]
  have aux_sym_7858 : ∀ i, (∑ l, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R))) -
      ∑ l, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) =
      ∑ j, x i * y j * ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_comm (f := fun l j => x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hj]
  simp only [aux_sym_7858]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc (∑ k, ∑ j, ∑ i, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R))
      = ∑ k, ∑ i, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring

section h_step_6608
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)

theorem complex_eq_lem_307 (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) = I • ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_neg, mulVec_smul, mulVec_add, h3,
    Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem complex_eq_lem_446 (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) = -I • (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, mulVec_smul, h3,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_smul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem complex_eq_lem_70 (v : Fin n → ℂ) (h : A *ᵥ v = I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (-v j) * I_sq

theorem complex_eq_lem_500 (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : ((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.neg_apply]
  linear_combination (-v j) * I_sq

theorem complex_eq_zero_lem_15 (v : Fin n → ℂ) (h : A *ᵥ v = 0) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  simp [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h]

theorem complex_eq_zero_lem_52 (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.zero_apply]
  ring

end h_step_6608

section h_step_51126
variable (D : AuxStruct54)

theorem complex_eq_lem_277 (y : aux_sym_3583 D.n ℝ) : ad D.L ℂ (aux_sym_135 y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext a b
  simp [ad, Matrix.sum_apply, aux_sym_135]

theorem aux_eq_lem_10259 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ aux_sym_8060 D.L) : D.aux_sym_905 y ^ 3 = -D.aux_sym_905 y := by
  have h : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := hy.1
  show ad D.L ℂ (aux_sym_135 y) ^ 3 = -ad D.L ℂ (aux_sym_135 y)
  rw [complex_eq_lem_277, ← map_pow, h, map_neg]

theorem complex_eq_lem_126 {n : ℕ} (L : MatrixSumStruct n) (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem complex_eq_zero_lem_48 {n : ℕ} (L : MatrixSumStruct n) (x : Fin n → ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.zero_apply]
  have e : ∑ j, (∑ i, x i * ((L.c i k j : ℤ) : ℂ)) * x j = ∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have hS : (∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ)) = -∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  linear_combination hS / 2

theorem eq_of_complex_lem_884 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ aux_sym_8060 D.L) (v : aux_sym_3583 D.n ℂ) :
    D.pm y *ᵥ (D.pm y *ᵥ v) = D.pm y *ᵥ v :=
  complex_eq_lem_500 (D.aux_sym_905 y) _ (complex_eq_lem_446 (D.aux_sym_905 y) (aux_eq_lem_10259 D hy) v)

theorem aux_eq_lem_2503 {x : aux_sym_3583 D.n ℝ} (hx : x ∈ aux_sym_8060 D.L) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := by
  have i0 := eq_of_complex_lem_884 D D.mem
  have aux_sym_9982 := eq_of_complex_lem_884 D hx
  set aux_sym_9284 := D.pm D.y₀ with h_step_17208
  set h_step_24266 := D.pm x with hQx
  set T := h_step_24266 * aux_sym_9284 + (1 - h_step_24266) * (1 - aux_sym_9284) with hT
  set c := aux_sym_135 D.y₀
  set u := T⁻¹ *ᵥ (h_step_24266 *ᵥ c) with hu
  suffices hu' : aux_sym_9284 *ᵥ u = u by
    show aux_sym_9284 *ᵥ (I • u) = I • u
    rw [mulVec_smul, hu']
  by_cases h_step_23456 : IsUnit T.det
  · have h_step_73 : T *ᵥ u = h_step_24266 *ᵥ c := by
      rw [hu, mulVec_mulVec, mul_nonsing_inv _ h_step_23456, one_mulVec]
    set a := aux_sym_9284 *ᵥ u with ha
    set w := u - a with hw
    have h_step_13673 : h_step_24266 *ᵥ a + (w - h_step_24266 *ᵥ w) = h_step_24266 *ᵥ c := by
      rw [← h_step_73, hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
    have hQa : h_step_24266 *ᵥ a = h_step_24266 *ᵥ c := by
      have := congrArg (h_step_24266 *ᵥ ·) h_step_13673
      simp only [mulVec_add, mulVec_sub, aux_sym_9982] at this
      simpa using this
    have h1 : w - h_step_24266 *ᵥ w = 0 := by
      have := h_step_13673; rw [hQa] at this; simpa using this
    have h_step_37359 : aux_sym_9284 *ᵥ w = 0 := by rw [hw, mulVec_sub, ha, i0, sub_self]
    have h_step_33833 : T *ᵥ w = 0 := by
      rw [hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, h_step_37359,
        mulVec_zero, zero_add, sub_zero, h1]
    have hw0 : w = 0 := by
      have := congrArg (T⁻¹ *ᵥ ·) h_step_33833
      simpa [mulVec_mulVec, nonsing_inv_mul _ h_step_23456] using this
    exact (sub_eq_zero.1 hw0).symm
  · rw [hu, nonsing_inv_apply_not_isUnit _ h_step_23456, zero_mulVec, mulVec_zero]

theorem aux_eq_lem_7173 {x : aux_sym_3583 D.n ℝ} (hx : x ∈ aux_sym_8060 D.L) :
    D.aux_sym_905 D.y₀ *ᵥ D.co D.y₀ x = -I • D.co D.y₀ x := by
  have h := complex_eq_lem_446 (D.aux_sym_905 D.y₀) (aux_eq_lem_10259 D D.mem) (D.co D.y₀ x)
  have hc := aux_eq_lem_2503 D hx
  change D.aux_sym_905 D.y₀ *ᵥ (D.pm D.y₀ *ᵥ D.co D.y₀ x) = -I • (D.pm D.y₀ *ᵥ D.co D.y₀ x) at h
  rwa [hc] at h

theorem aux_eq_lem_9063 {x : aux_sym_3583 D.n ℝ} (hx : x ∈ aux_sym_8060 D.L) :
    D.aux_sym_68 D.y₀ * D.e2 (D.co D.y₀ x) * D.aux_sym_68 D.y₀ = D.aux_sym_68 D.y₀ := by
  set A := D.aux_sym_905 D.y₀ with hA
  set Z := D.co D.y₀ x
  set P := D.aux_sym_68 D.y₀ with hP
  have aux_sym_5044 := aux_eq_lem_10259 D D.mem
  have h_step_7981 : A *ᵥ Z = -I • Z := aux_eq_lem_7173 D hx
  have hcomm : A * ad D.L ℂ Z = -I • ad D.L ℂ Z + ad D.L ℂ Z * A := by
    have hj := aux_eq_lem_4475 D.L ℂ (aux_sym_135 D.y₀) Z
    change ad D.L ℂ (A *ᵥ Z) = A * ad D.L ℂ Z - ad D.L ℂ Z * A at hj
    rw [h_step_7981, complex_eq_lem_126] at hj
    rw [hj]; abel
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  set u := P *ᵥ v with hu
  have h_step_1139 : A *ᵥ u = I • u := complex_eq_lem_307 A aux_sym_5044 v
  have h_step_32599 : P *ᵥ u = u := complex_eq_lem_70 A u h_step_1139
  set t := ad D.L ℂ Z *ᵥ u with ht
  have h_step_31185 : A *ᵥ t = 0 := by
    rw [ht, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, h_step_1139, mulVec_smul]
    simp
  have h_step_26073 : P *ᵥ t = 0 := complex_eq_zero_lem_15 A t h_step_31185
  set s := ad D.L ℂ Z *ᵥ t with hs
  have hAs : A *ᵥ s = -I • s := by
    rw [hs, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, h_step_31185, mulVec_zero, add_zero]
  have hPs : P *ᵥ s = 0 := complex_eq_zero_lem_52 A s hAs
  have hE : D.e2 Z *ᵥ u = u + t + (2 : ℂ)⁻¹ • s := by
    simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    rfl
  rw [hE, mulVec_add, mulVec_add, mulVec_smul, h_step_32599, h_step_26073, hPs, smul_zero, add_zero, add_zero]

theorem aux_eq_lem_10428 : aux_sym_6806 D D.y₀ = 1 := by
  have h0 : D.pm D.y₀ *ᵥ aux_sym_135 D.y₀ = 0 := by
    simp only [AuxStruct54.pm, AuxStruct54.aux_sym_905, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, complex_eq_zero_lem_48, mulVec_zero,
      smul_zero, sub_zero]
  have hc : D.co D.y₀ D.y₀ = 0 := by
    simp only [AuxStruct54.co, h0, mulVec_zero, smul_zero]
  simp only [aux_sym_10665.aux_sym_6806, hc, star_zero, neg_zero, AuxStruct54.e2]
  simp [ad]

theorem aux_eq_lem_13790 {x : aux_sym_3583 D.n ℝ} (hx : x ∈ aux_sym_8060 D.L) : D.aux_sym_9256 (aux_sym_6806 D D.y₀) x = 1 := by
  simp only [AuxStruct54.aux_sym_9256, aux_eq_lem_10428, Matrix.mul_one, aux_eq_lem_9063 D hx, add_sub_cancel, det_one]

theorem aux_eq_lem_5828 : aux_decl_156 D D.y₀ = 1 := by
  simp only [aux_sym_10665.aux_decl_156, aux_eq_lem_13790 D D.mem, norm_one]

theorem aux_eq_lem_2225 {x : aux_sym_3583 D.n ℝ} (hx : x ∈ aux_sym_8060 D.L) : aux_sym_7793 D x D.y₀ = aux_decl_156 D x := by
  simp only [aux_sym_7793, aux_eq_lem_5828, aux_eq_lem_13790 D hx, norm_one, one_pow, div_one, mul_one]

end h_step_51126

section h_step_40067
variable (D : AuxStruct54)

theorem aux_mem_lem_1272 {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hx

theorem aux_mem_lem_583 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem aux_lem_4673 {g : aux_sym_5046 D.n ℝ} (hg : g ∈ aux_sym_11009 D) : aux_sym_4497 D g :=
  connectedComponentIn_subset {g : aux_sym_5046 D.n ℝ | aux_sym_4497 D g} 1 hg

theorem aux_lt_lem_668 (aux_sym_4231 : AuxNs1720) {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) : 0 < aux_decl_156 D x := by
  obtain ⟨c, -, h⟩ := aux_sym_4231 D.n
  have := (h D le_rfl x hx D.y₀ (aux_mem_lem_583 D)).1
  rwa [aux_eq_lem_2225 D (aux_mem_lem_1272 D hx)] at this

theorem aux_eq_lem_7001 (h_step_11496 : aux_sym_8323) (aux_sym_4231 : AuxNs1720) {g : aux_sym_5046 D.n ℝ} (hg : aux_sym_4497 D g) {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X)
    (hy : y ∈ D.X) : aux_sym_7793 D (g *ᵥ x) (g *ᵥ y) = aux_sym_7793 D x y := by
  have e1 := ((h_step_11496 D y hy).2.2.1 x hx).2.2.2 g hg
  have e2 := ((h_step_11496 D x hx).2.2.1 x hx).2.2.2 g hg
  have h_step_21217 := ((h_step_11496 D y hy).2.2.1 y hy).2.2.2 g hg
  have aux_sym_7858 := (h_step_11496 D x hx).2.1
  have h_step_25258 := (h_step_11496 D y hy).2.1
  have aux_sym_755 := (h_step_11496 D (g *ᵥ x) (hg.2 x hx)).2.1
  have h_step_26975 := (h_step_11496 D (g *ᵥ y) (hg.2 y hy)).2.1
  rw [aux_sym_755, aux_sym_7858] at e2
  rw [h_step_26975, h_step_25258] at h_step_21217
  have aux_sym_6544 := congrArg (‖·‖) e2
  have h_step_44002 := congrArg (‖·‖) h_step_21217
  have n1 := congrArg (‖·‖) e1
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs] at n1 aux_sym_6544 h_step_44002
  have aux_sym_5889 := aux_lt_lem_668 D aux_sym_4231 hx
  have gy := aux_lt_lem_668 D aux_sym_4231 hy
  have h_step_32252 := (aux_lt_lem_668 D aux_sym_4231 (hg.2 x hx)).le
  have h_step_40111 := (aux_lt_lem_668 D aux_sym_4231 (hg.2 y hy)).le
  rw [abs_of_nonneg h_step_32252, abs_of_pos aux_sym_5889] at aux_sym_6544
  rw [abs_of_nonneg h_step_40111, abs_of_pos gy] at h_step_44002
  set a := ‖aux_sym_10170 D g x‖
  set b := ‖aux_sym_10170 D g y‖
  have ha : a ≠ 0 := by rintro h; rw [h] at aux_sym_6544; simp at aux_sym_6544; linarith
  have hb : b ≠ 0 := by rintro h; rw [h] at h_step_44002; simp at h_step_44002; linarith
  simp only [aux_sym_7793]
  rw [← aux_sym_6544, ← h_step_44002, ← n1]
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hb)
  rw [show aux_decl_156 D (g *ᵥ x) * a * a * (aux_decl_156 D (g *ᵥ y) * b * b) = aux_decl_156 D (g *ᵥ x) * aux_decl_156 D (g *ᵥ y) * (a * b) ^ 2 by ring,
    show (‖D.aux_sym_9256 (aux_sym_6806 D (g *ᵥ y)) (g *ᵥ x)‖ * a * b) ^ 2 = ‖D.aux_sym_9256 (aux_sym_6806 D (g *ᵥ y)) (g *ᵥ x)‖ ^ 2 * (a * b) ^ 2 by ring,
    mul_div_mul_right _ _ hab]

theorem aux_le_lem_7042 (m : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ m ≤ 1 + 2 ^ m * t := by
  have : (1 + t) ^ m ≤ 1 + (2 ^ m - 1) * t := by
    induction m with
    | zero => simp
    | succ k ih =>
      have h2 : (0 : ℝ) ≤ 2 ^ k - 1 := by have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num); linarith
      calc (1 + t) ^ (k + 1) = (1 + t) ^ k * (1 + t) := pow_succ _ _
        _ ≤ (1 + (2 ^ k - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 1 + (2 ^ (k + 1) - 1) * t := by
          rw [pow_succ]; nlinarith [mul_nonneg h2 (mul_nonneg h0 (sub_nonneg.2 h1))]
  linarith

end h_step_40067

section h_step_40233
variable (D : AuxStruct54)

def auxDef_4422 (g : aux_sym_6047 D.n) : ℝ := aux_decl_452 D D.y₀ (of g *ᵥ D.y₀)

theorem continuous_lem_56 : Continuous (auxDef_4422 D) := by
  have aux_sym_6589 : Continuous fun g : aux_sym_6047 D.n => (of g *ᵥ D.y₀ - D.y₀) :=
    ((continuous_id (X := aux_sym_6047 D.n)).matrix_mulVec continuous_const).sub continuous_const
  exact aux_sym_6589.dotProduct (continuous_const.matrix_mulVec aux_sym_6589)

theorem aux_le_lem_2521 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ aux_sym_8060 D.L) (v : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_8639 D y v := by
  have h : (D.aux_sym_6532 y).PosDef := hy.2
  have := h.posSemidef.dotProduct_mulVec_nonneg v
  simpa [aux_sym_8639] using this

noncomputable def auxDef_11356 (aux_sym_4231 : AuxNs1720) : ℕ := Classical.choose (aux_sym_4231 D.n)

theorem aux_lt_lem_1275 (aux_sym_4231 : AuxNs1720) : 0 < auxDef_11356 D aux_sym_4231 := (Classical.choose_spec (aux_sym_4231 D.n)).1

theorem aux_lt_lem_752 (aux_sym_4231 : AuxNs1720) {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < aux_sym_7793 D x y :=
  ((Classical.choose_spec (aux_sym_4231 D.n)).2 D le_rfl x hx y hy).1

theorem aux_le_lem_6529 (aux_sym_4231 : AuxNs1720) {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    aux_sym_7793 D x y * (1 + aux_decl_452 D y x / auxDef_11356 D aux_sym_4231) ≤ 1 :=
  ((Classical.choose_spec (aux_sym_4231 D.n)).2 D le_rfl x hx y hy).2.1

theorem aux_le_lem_652 (aux_sym_4231 : AuxNs1720) {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ aux_sym_7793 D x y * (1 + aux_decl_452 D y x) ^ auxDef_11356 D aux_sym_4231 :=
  ((Classical.choose_spec (aux_sym_4231 D.n)).2 D le_rfl x hx y hy).2.2.1

theorem aux_le_lem_3774 (aux_sym_4231 : AuxNs1720) {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : aux_sym_3583 D.n ℝ) :
    aux_sym_8639 D x v ≤ (1 + √(aux_decl_452 D y x)) ^ auxDef_11356 D aux_sym_4231 * aux_sym_8639 D y v :=
  ((Classical.choose_spec (aux_sym_4231 D.n)).2 D le_rfl x hx y hy).2.2.2.1 v

theorem ennreal_le_of_measure_lem {ν : Measure (aux_sym_6047 D.n)} (hH : measureDef D ν) (h_step_11496 : aux_sym_8323) (h_step_15831 : auxDef_144) (aux_sym_4231 : AuxNs1720) (h_step_39488 : finsetCardDef_78)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | auxDef_4422 D g ≤ s} ≤ (⌊(2 * √s / √(r / (auxDef_11356 D aux_sym_4231 * 2 ^ auxDef_11356 D aux_sym_4231 *
      (1 + √s) ^ auxDef_11356 D aux_sym_4231)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | auxDef_4422 D g ≤ r} := by
  set c := auxDef_11356 D aux_sym_4231 with h_step_47321
  have hc : 0 < c := aux_lt_lem_1275 D aux_sym_4231
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with h_step_52427
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.aux_sym_6532 D.y₀).PosDef := D.mem.2
  have hy0 := aux_mem_lem_583 D
  have hnq := aux_le_lem_2521 D D.mem
  have h_step_45646 : ∀ v, aux_sym_8639 D D.y₀ (-v) = aux_sym_8639 D D.y₀ v := by intro v; simp [aux_sym_8639, Matrix.mulVec_neg]
  let O : Set (aux_sym_3583 D.n ℝ) := {x | (∃ h ∈ aux_sym_11009 D, x = h *ᵥ D.y₀) ∧ aux_sym_8639 D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (aux_sym_3583 D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ aux_sym_8639 D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := h_step_39488 D.n ((δ ^ 2)⁻¹ • D.aux_sym_6532 D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v aux_sym_6589
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 aux_sym_6589
      refine ⟨?_, ?_⟩
      · have h1 : aux_sym_8639 D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have aux_sym_8036 : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem aux_sym_8036 hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have h_step_42453 : ∀ x ∈ O, ∃ x' ∈ F, aux_sym_8639 D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [aux_sym_8639] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' aux_sym_8036
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) aux_sym_8036
        · rw [h]; exact hcon z' h'
        · rw [h', ← h_step_45646, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' aux_sym_8036
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have h_step_1316 : ∀ x' ∈ F, ∃ h ∈ aux_sym_11009 D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh h_step_41708 hhx using h_step_1316
  have hsub : {g : aux_sym_6047 D.n | auxDef_4422 D g ≤ s} ⊆ (aux_sym_11009 D : Set (aux_sym_6047 D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases h_step_47354 : g ∈ (aux_sym_11009 D : Set (aux_sym_6047 D.n))
    · right
      set x := of g *ᵥ D.y₀ with h_step_5469
      have h_step_30374 : x ∈ O := ⟨⟨of g, h_step_47354, rfl⟩, hg⟩
      obtain ⟨x', h_step_50451, hlt⟩ := h_step_42453 x h_step_30374
      refine Set.mem_iUnion₂.2 ⟨x', h_step_50451, ?_⟩
      set h := hh x' with h_step_41166
      have h_step_48353 : h ∈ aux_sym_11009 D := h_step_41708 x' h_step_50451
      have h_step_2136 : x' = h *ᵥ D.y₀ := hhx x' h_step_50451
      have h_step_55861 := aux_lem_4673 D h_step_48353
      have h_step_42674 : h⁻¹ ∈ aux_sym_11009 D := ((h_step_15831 D).2.2.1 h h_step_48353).2.1
      have h_step_49850 := aux_lem_4673 D h_step_42674
      have h_step_51427 : x ∈ D.X := (aux_lem_4673 D h_step_47354).2 D.y₀ hy0
      have hpX : x' ∈ D.X := h_step_2136 ▸ h_step_55861.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := h_step_49850.2 x h_step_51427
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [h_step_2136, mulVec_mulVec, nonsing_inv_mul _ h_step_55861.1.1, one_mulVec]
      show aux_decl_452 D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have h_step_27897 : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [h_step_27897]
      have ha : aux_decl_452 D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := aux_le_lem_3774 D aux_sym_4231 hpX hy0 (x - x')
        have hs' : aux_decl_452 D D.y₀ x' ≤ s := (hF.1 h_step_50451).2
        calc aux_decl_452 D x' x = aux_sym_8639 D x' (x - x') := rfl
          _ ≤ (1 + √(aux_decl_452 D D.y₀ x')) ^ c * aux_sym_8639 D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have aux_sym_5082 : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have aux_sym_9449 : 0 ≤ aux_decl_452 D x' x := aux_le_lem_2521 D (aux_mem_lem_1272 D hpX) _
      have aux_sym_799 : aux_decl_452 D x' x ≤ r / (c * 2 ^ c) := ha.trans aux_sym_5082.le
      have aux_sym_514 : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have h_step_46994 : aux_decl_452 D x' x ≤ 1 := aux_sym_799.trans ((div_le_one (by linarith)).2 (hr1.trans aux_sym_514))
      have hb1 := aux_le_lem_6529 D aux_sym_4231 hix hy0
      rw [← hip, aux_eq_lem_7001 D h_step_11496 aux_sym_4231 h_step_49850 h_step_51427 hpX] at hb1
      rw [hip] at hb1
      have hb2 := aux_le_lem_652 D aux_sym_4231 h_step_51427 hpX
      have aux_sym_989 := aux_lt_lem_752 D aux_sym_4231 h_step_51427 hpX
      have hle : 1 + aux_decl_452 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + aux_decl_452 D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) aux_sym_989
      have hbe := aux_le_lem_7042 c aux_sym_9449 h_step_46994
      have h_step_53852 : (2 : ℝ) ^ c * aux_decl_452 D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * aux_decl_452 D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : aux_decl_452 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact h_step_47354
  have hqm : Measurable (auxDef_4422 D) := (continuous_lem_56 D).measurable
  have hU : ∀ x' ∈ F, ν {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | auxDef_4422 D g ≤ r} := by
    intro x' hx'
    have hinv := ((h_step_15831 D).2.2.1 _ (h_step_41708 x' hx')).2.1
    have hm : @Measure.map (aux_sym_6047 D.n) (aux_sym_6047 D.n) _ _ (fun g : aux_sym_6047 D.n => ((hh x')⁻¹ * of g : aux_sym_5046 D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (aux_sym_6047 D.n) (aux_sym_6047 D.n) _ _ fun g : aux_sym_6047 D.n => ((hh x')⁻¹ * of g : aux_sym_5046 D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := aux_sym_6047 D.n))).measurable
    have aux_sym_6184 : MeasurableSet {g : aux_sym_6047 D.n | auxDef_4422 D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (aux_sym_6047 D.n) (aux_sym_6047 D.n) _ _ (fun g : aux_sym_6047 D.n => ((hh x')⁻¹ * of g : aux_sym_5046 D.n ℝ)) ν)
          {g | auxDef_4422 D g ≤ r} := (Measure.map_apply hL aux_sym_6184).symm
      _ = ν {g | auxDef_4422 D g ≤ r} := by rw [hm]
  have h_step_41509 : ν (aux_sym_11009 D : Set (aux_sym_6047 D.n))ᶜ = 0 := hH.1
  calc ν {g | auxDef_4422 D g ≤ s}
      ≤ ν ((aux_sym_11009 D : Set (aux_sym_6047 D.n))ᶜ ∪ ⋃ x' ∈ F, {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (aux_sym_11009 D : Set (aux_sym_6047 D.n))ᶜ + ν (⋃ x' ∈ F, {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq h_step_41509) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | auxDef_4422 D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | auxDef_4422 D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

end h_step_40233

section h_step_16233
variable (D : AuxStruct54)

theorem complex_continuous_lem_2 {n : ℕ} (L : MatrixSumStruct n) : Continuous fun Z : Fin n → ℂ => ad L ℂ Z := by
  unfold ad
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem measurable_lem_116 : Measurable (aux_decl_156 D) := by
  set P0 := D.aux_sym_68 D.y₀
  set aux_sym_9284 := D.pm D.y₀
  have hA : Continuous fun y : aux_sym_3583 D.n ℝ => D.aux_sym_905 y :=
    (complex_continuous_lem_2 D.L).comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have aux_sym_6094 : Continuous fun y : aux_sym_3583 D.n ℝ => D.pm y := by
    show Continuous fun y : aux_sym_3583 D.n ℝ => (2 : ℂ)⁻¹ • (I • D.aux_sym_905 y - D.aux_sym_905 y ^ 2)
    exact (continuous_const (y := (2 : ℂ)⁻¹)).smul (((continuous_const (y := I)).smul hA).sub (hA.pow 2))
  have hT : Continuous fun y : aux_sym_3583 D.n ℝ => D.pm y * aux_sym_9284 + (1 - D.pm y) * (1 - aux_sym_9284) :=
    (aux_sym_6094.mul continuous_const).add ((continuous_const.sub aux_sym_6094).mul continuous_const)
  have aux_sym_6589 : Continuous fun y : aux_sym_3583 D.n ℝ => D.pm y *ᵥ aux_sym_135 D.y₀ := aux_sym_6094.matrix_mulVec continuous_const
  have aux_sym_6395 : Measurable fun y : aux_sym_3583 D.n ℝ => I * ((D.pm y * aux_sym_9284 + (1 - D.pm y) * (1 - aux_sym_9284)).det)⁻¹ :=
    measurable_const.mul (hT.matrix_det.measurable.inv)
  have hadj : Continuous fun y : aux_sym_3583 D.n ℝ => (D.pm y * aux_sym_9284 + (1 - D.pm y) * (1 - aux_sym_9284)).adjugate *ᵥ (D.pm y *ᵥ aux_sym_135 D.y₀) :=
    hT.matrix_adjugate.matrix_mulVec aux_sym_6589
  have aux_sym_8282 : Measurable fun y : aux_sym_3583 D.n ℝ => D.co D.y₀ y := by
    have e : (fun y : aux_sym_3583 D.n ℝ => D.co D.y₀ y) = fun y => fun i =>
        (I * ((D.pm y * aux_sym_9284 + (1 - D.pm y) * (1 - aux_sym_9284)).det)⁻¹) *
          ((D.pm y * aux_sym_9284 + (1 - D.pm y) * (1 - aux_sym_9284)).adjugate *ᵥ (D.pm y *ᵥ aux_sym_135 D.y₀)) i := by
      funext y i
      simp only [AuxStruct54.co, Matrix.inv_def, Ring.inverse_eq_inv, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    rw [e]
    exact measurable_pi_iff.2 fun i => aux_sym_6395.mul ((continuous_apply i).comp hadj).measurable
  have aux_sym_5187 : Continuous fun Z : aux_sym_3583 D.n ℂ => D.e2 Z := by
    unfold AuxStruct54.e2
    exact (continuous_const.add (complex_continuous_lem_2 D.L)).add
      ((continuous_const (y := (2 : ℂ)⁻¹)).smul ((complex_continuous_lem_2 D.L).pow 2))
  have hH : Continuous fun Z : aux_sym_3583 D.n ℂ =>
      ‖(P0 * D.e2 (-star Z) * D.e2 Z * P0 + (1 - P0)).det‖ :=
    continuous_norm.comp (((((continuous_const.mul (aux_sym_5187.comp (continuous_star.neg))).mul aux_sym_5187).mul
      continuous_const).add continuous_const).matrix_det)
  exact hH.measurable.comp aux_sym_8282

end h_step_16233

section h_step_43719

theorem aux_le_lem_2735 (N m : ℕ) (hm : m ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    ((N + 1 - m : ℕ) : ℝ) ^ m / m.factorial * u ^ m ≤ (1 + u) ^ N := by
  have h1 : (N.choose m : ℝ) * u ^ m ≤ (1 + u) ^ N := by
    rw [add_comm, add_pow]
    have := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (N - i) * (N.choose i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    simpa [mul_comm] using this
  exact (mul_le_mul_of_nonneg_right (Nat.pow_le_choose m N) (by positivity)).trans h1

theorem aux_le_lem_6707 (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, fun k hk X hX => ?_⟩
  set N := k / 2
  have h_step_10881 : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h_step_53081 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := aux_le_lem_2735 N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have aux_sym_3668 : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have h_step_35146 : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have aux_sym_3668 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have h_step_2030 : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have h_step_54076 : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have aux_sym_8976 : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have h_step_54353 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

end h_step_43719

section h_step_44052
variable (D : AuxStruct54)

theorem ennreal_le_of_measure_lem_2 {ν : Measure (aux_sym_6047 D.n)} (hH : measureDef D ν) (h_step_11496 : aux_sym_8323) (h_step_15831 : auxDef_144) (aux_sym_4231 : AuxNs1720) (h_step_39488 : finsetCardDef_78) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | auxDef_4422 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | auxDef_4422 D g ≤ 1 / k} := by
  set c := auxDef_11356 D aux_sym_4231
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast aux_lt_lem_1275 D aux_sym_4231
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, fun k hk s hs => ?_⟩
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact h_step_53081
  refine (ennreal_le_of_measure_lem D hH h_step_11496 h_step_15831 aux_sym_4231 h_step_39488 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with aux_sym_5944
  have h_step_1054 : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [aux_sym_5944, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have h_step_33515 : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have aux_sym_1427 : 0 ≤ k * s := by positivity
  have h_step_53239 : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have aux_sym_1266 : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

end h_step_44052

section h_step_4031
variable (D : AuxStruct54)

theorem aux_le_lem_8685 (aux_sym_4231 : AuxNs1720) {g : aux_sym_6047 D.n} (hg : g ∈ (aux_sym_11009 D : Set (aux_sym_6047 D.n))) :
    0 < aux_decl_156 D (of g *ᵥ D.y₀) ∧ aux_decl_156 D (of g *ᵥ D.y₀) * (1 + auxDef_4422 D g / auxDef_11356 D aux_sym_4231) ≤ 1 ∧
      1 ≤ aux_decl_156 D (of g *ᵥ D.y₀) * (1 + auxDef_4422 D g) ^ auxDef_11356 D aux_sym_4231 ∧ 0 ≤ auxDef_4422 D g := by
  have hy0 := aux_mem_lem_583 D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (aux_lem_4673 D hg).2 D.y₀ hy0
  have hr := aux_eq_lem_2225 D (aux_mem_lem_1272 D hx)
  refine ⟨?_, ?_, ?_, aux_le_lem_2521 D D.mem _⟩
  · rw [← hr]; exact aux_lt_lem_752 D aux_sym_4231 hx hy0
  · rw [← hr]; exact aux_le_lem_6529 D aux_sym_4231 hx hy0
  · rw [← hr]; exact aux_le_lem_652 D aux_sym_4231 hx hy0

theorem aux_le_lem_8724 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) : √(a ^ k) ≤ a ^ (k / 2) := by
  have : a ^ k ≤ (a ^ (k / 2)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  calc √(a ^ k) ≤ √((a ^ (k / 2)) ^ 2) := Real.sqrt_le_sqrt this
    _ = a ^ (k / 2) := Real.sqrt_sq (by positivity)

theorem mem_of_measure_lem_2 {ν : Measure (aux_sym_6047 D.n)} (hH : measureDef D ν) : ∀ᵐ g ∂ν, g ∈ (aux_sym_11009 D : Set (aux_sym_6047 D.n)) :=
  ae_iff.2 hH.1

theorem integral_ennreal_le_of_measure_lem_2 {ν : Measure (aux_sym_6047 D.n)} (hH : measureDef D ν) (aux_sym_4231 : AuxNs1720) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (h_step_47766 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | auxDef_4422 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | auxDef_4422 D g ≤ 1 / k})
    (h_step_2030 : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (auxDef_11356 D aux_sym_4231 * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * auxDef_4422 D g}, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | auxDef_4422 D g ≤ 1 / k} := by
  set c := auxDef_11356 D aux_sym_4231
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast aux_lt_lem_1275 D aux_sym_4231
  have aux_sym_6640 : 1 ≤ k := by omega
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have h_step_22640 : 0 < ρ := by positivity
  have hqm : Measurable (auxDef_4422 D) := (continuous_lem_56 D).measurable
  set S : ℕ → Set (aux_sym_6047 D.n) := fun j => {g | ρ * 2 ^ j ≤ auxDef_4422 D g ∧ auxDef_4422 D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | auxDef_4422 D g ≤ 1 / k}
  have hsub : {g : aux_sym_6047 D.n | R ≤ k * auxDef_4422 D g} ⊆ ⋃ j, S j := by
    intro g hg
    have h_step_10759 : ρ ≤ auxDef_4422 D g := by
      rw [hρ, div_le_iff₀ aux_sym_6142, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (auxDef_4422 D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, auxDef_4422 D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ h_step_22640] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact h_step_10759
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := mem_of_measure_lem_2 D hH
  have h_step_12338 : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have h_step_54353 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have h_step_46593 : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have h_step_50624 : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem h_step_50624, ae_restrict_of_ae hG] with g h_step_2469 h_step_47354
      obtain ⟨h0, h1, -, aux_sym_2439⟩ := aux_le_lem_8685 D aux_sym_4231 h_step_47354
      refine ENNReal.ofReal_le_ofReal ?_
      have aux_sym_1386 : 1 ≤ 1 + auxDef_4422 D g / c := le_add_of_nonneg_right (by positivity)
      have h_step_22516 : aux_decl_156 D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : aux_decl_156 D (of g *ᵥ D.y₀) ≤ (1 + auxDef_4422 D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ≤ aux_decl_156 D (of g *ᵥ D.y₀) ^ (k / 2) := aux_le_lem_8724 h0.le h_step_22516 k
        _ ≤ ((1 + auxDef_4422 D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + auxDef_4422 D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact h_step_2469.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | auxDef_4422 D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact h_step_47766 k aux_sym_6640 _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have h_step_3210 : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [h_step_3210]
          have hk' := h_step_2030 k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, h_step_46593]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have h_step_54523 : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * auxDef_4422 D g}, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum h_step_12338
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, h_step_54523]

end h_step_4031

theorem aux_lem_18950 : auxDef_12447 := by
  intro h_step_11496 h_step_15831 aux_sym_4231 h_step_39488 D ν hH
  obtain ⟨A, hA, P, h_step_47766⟩ := ennreal_le_of_measure_lem_2 D hH h_step_11496 h_step_15831 aux_sym_4231 h_step_39488
  obtain ⟨A₁, hA₁, h_step_2030⟩ := aux_le_lem_6707 (auxDef_11356 D aux_sym_4231) P (aux_lt_lem_1275 D aux_sym_4231)
  set c := auxDef_11356 D aux_sym_4231 with h_step_47321
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast aux_lt_lem_1275 D aux_sym_4231
  set E := Real.exp c with hE
  have h_step_4308 : 0 < E := Real.exp_pos _
  refine ⟨(1 + 2 * (A * A₁)) * E, fun ε hε => ⟨2 * (A * A₁) * E / ε + 1, 4 * (P + 1) + 2, fun k hk => ?_⟩⟩
  dsimp only
  have aux_sym_6640 : 1 ≤ k := by omega
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  set m := ν {g | auxDef_4422 D g ≤ 1 / k} with h_step_20199
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := mem_of_measure_lem_2 D hH
  have hqm : Measurable (auxDef_4422 D) := (continuous_lem_56 D).measurable
  have hcont : Continuous fun g : aux_sym_6047 D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := aux_sym_6047 D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : aux_sym_6047 D.n => aux_decl_156 D (of g *ᵥ D.y₀) := (measurable_lem_116 D).comp hcont.measurable
  have h_step_31256 : Measurable fun g : aux_sym_6047 D.n => aux_decl_156 D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have aux_sym_4595 : Measurable fun g : aux_sym_6047 D.n => √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) := h_step_31256.sqrt
  have h_step_44514 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have aux_sym_2202 : ∀ᵐ g ∂ν, 0 ≤ aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∧
      aux_decl_156 D (of g *ᵥ D.y₀) ^ k ≤ √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∧ √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (auxDef_4422 D g ≤ 1 / k → E⁻¹ ≤ aux_decl_156 D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, aux_sym_2439⟩ := aux_le_lem_8685 D aux_sym_4231 hg
    set a := aux_decl_156 D (of g *ᵥ D.y₀)
    have aux_sym_4153 : a ≤ 1 := by
      have : 1 ≤ 1 + auxDef_4422 D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le aux_sym_4153
    have h_step_48997 : 0 ≤ a ^ k := by positivity
    refine ⟨h_step_48997, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq h_step_48997).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + auxDef_4422 D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + auxDef_4422 D g) ^ c)]
      have hb2 : ((1 + auxDef_4422 D g) ^ c) ^ k ≤ E := by
        calc ((1 + auxDef_4422 D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + auxDef_4422 D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + auxDef_4422 D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : aux_sym_6047 D.n | 1 ≤ k * auxDef_4422 D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have aux_sym_6184 : MeasurableSet {g : aux_sym_6047 D.n | auxDef_4422 D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have h_step_15753 := integral_ennreal_le_of_measure_lem_2 D hH aux_sym_4231 hA hA₁ h_step_47766 h_step_2030 hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have h_step_20283 : ∫⁻ g in {g : aux_sym_6047 D.n | 1 ≤ k * auxDef_4422 D g}ᶜ, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : aux_sym_6047 D.n | 1 ≤ k * auxDef_4422 D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (aux_sym_2202.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : aux_sym_6047 D.n | 1 ≤ k * auxDef_4422 D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * auxDef_4422 D g < 1 := not_le.1 hg
          show auxDef_4422 D g ≤ 1 / k
          rw [le_div_iff₀ aux_sym_6142]; linarith [mul_comm (auxDef_4422 D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add h_step_15753 h_step_20283
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have h_step_43311 : ∫⁻ g, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : aux_sym_6047 D.n => √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨aux_sym_4595.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 h_step_43311⟩
  have h_step_5244 : ∫⁻ g, ENNReal.ofReal (aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (aux_sym_2202.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have h_step_15818 : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : aux_sym_6047 D.n | auxDef_4422 D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : aux_sym_6047 D.n | auxDef_4422 D g ≤ 1 / k}, ENNReal.ofReal (aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem aux_sym_6184, ae_restrict_of_ae aux_sym_2202] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (aux_sym_2202.mono fun g h => h.1) h_step_31256.aestronglyMeasurable
  have h_step_36126 : ∫ g, √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) aux_sym_4595.aestronglyMeasurable
  have h_step_35881 := h_step_5244.trans_lt h_step_43311
  have h_step_37784 : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have h_step_11860 : E⁻¹ * m.toReal ≤ ∫ g, aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono h_step_35881.ne h_step_15818
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) h_step_11860, ?_, ?_⟩
  · rw [h_step_36126]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
  · set R := 2 * (A * A₁) * E / ε + 1 with h_step_40938
    have hR1 : 1 ≤ R := by have : 0 ≤ 2 * (A * A₁) * E / ε := by positivity
                           linarith
    have h_step_12408 : 0 < R := by linarith
    have ht := integral_ennreal_le_of_measure_lem_2 D hH aux_sym_4231 hA hA₁ h_step_47766 h_step_2030 hk hR1
    have hT : MeasurableSet {g : aux_sym_6047 D.n | R ≤ k * auxDef_4422 D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have h_step_39840 : ∫ g in {g : aux_sym_6047 D.n | R ≤ k * auxDef_4422 D g}, √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : aux_sym_6047 D.n | R ≤ k * auxDef_4422 D g}, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) aux_sym_4595.aestronglyMeasurable
    show ∫ g in {g : aux_sym_6047 D.n | R ≤ k * auxDef_4422 D g}, √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [h_step_39840]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have h_step_3676 : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [← mul_div_assoc, div_le_iff₀ h_step_12408, h_step_40938]
      have : ε * E⁻¹ * (2 * (A * A₁) * E / ε + 1) = 2 * (A * A₁) + ε * E⁻¹ := by field_simp
      rw [this]
      have : 0 ≤ ε * E⁻¹ := by positivity
      linarith
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end aux_sym_6671.aux_sym_10278
