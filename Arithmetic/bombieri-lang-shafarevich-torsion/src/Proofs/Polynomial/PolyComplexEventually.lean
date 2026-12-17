import Mathlib
import Proofs.Polynomial.PolyMatrixRingHom5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P.AuxNs1651

open Filter Topology Polynomial

noncomputable section

theorem nhds_of_complex_lem_13 (f : AuxStruct4) (g : ℂ → ℂ) (h : ((g : ℂ → ℂ) : aux_sym_4746) = (f : aux_sym_4746)) :
    aux_sym_262 f =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (by rw [complex_eq_lem_432, h])

theorem nhds_lem_8 (f g : AuxStruct4) : aux_sym_262 (f + g) =ᶠ[𝓝 0] aux_sym_262 f + aux_sym_262 g :=
  nhds_of_complex_lem_13 _ _ (by rw [Germ.coe_add, complex_eq_lem_432, complex_eq_lem_432]; rfl)

theorem nhds_lem_6 (f g : AuxStruct4) : aux_sym_262 (f * g) =ᶠ[𝓝 0] aux_sym_262 f * aux_sym_262 g :=
  nhds_of_complex_lem_13 _ _ (by rw [Germ.coe_mul, complex_eq_lem_432, complex_eq_lem_432]; rfl)

theorem nhds_lem_9 (f : AuxStruct4) (k : ℕ) : aux_sym_262 (f ^ k) =ᶠ[𝓝 0] aux_sym_262 f ^ k :=
  nhds_of_complex_lem_13 _ _ (by rw [Germ.coe_pow, complex_eq_lem_432]; exact (SubmonoidClass.coe_pow f k).symm)

theorem nhds_of_complex_lem (c : ℂ) : aux_sym_262 (AuxStruct4.const c) =ᶠ[𝓝 0] fun _ => c := nhds_of_complex_lem_13 _ _ rfl

theorem nhds_lem_12 : aux_sym_262 (0 : AuxStruct4) =ᶠ[𝓝 0] 0 := nhds_of_complex_lem_13 _ _ rfl

theorem nhds_sum_mem_of_finset_lem {ι : Type*} (s : Finset ι) (f : ι → AuxStruct4) :
    aux_sym_262 (∑ i ∈ s, f i) =ᶠ[𝓝 0] ∑ i ∈ s, aux_sym_262 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nhds_lem_12
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nhds_lem_8 _ _).trans (EventuallyEq.add EventuallyEq.rfl ih)

def aux_sym_8921 (G : Polynomial (Polynomial ℂ)) : ℕ :=
  ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).natDegree

theorem poly_coeff_le_of_complex_lem (G : Polynomial (Polynomial ℂ)) (j : ℕ) :
    (G.coeff j).natDegree ≤ aux_sym_8921 G := by
  by_cases hj : j ≤ G.natDegree
  · exact Finset.single_le_sum (f := fun j => (G.coeff j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    simp

def aux_decl_427 (p : Polynomial ℂ) (D : ℕ) (a b : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (D + 1), p.coeff l * a ^ l * b ^ (D - l)

theorem aux_sym_7095 (p : Polynomial ℂ) (D : ℕ) (hp : p.natDegree ≤ D) (a b : ℂ) (hb : b ≠ 0) :
    aux_decl_427 p D a b = b ^ D * p.eval (a / b) := by
  rw [aux_decl_427, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← pow_sub_mul_pow b hl', div_pow]
  field_simp

def aux_sym_4071 (p : Polynomial ℂ) (D : ℕ) (A B : AuxStruct4) : AuxStruct4 :=
  ∑ l ∈ Finset.range (D + 1), AuxStruct4.const (p.coeff l) * A ^ l * B ^ (D - l)

theorem nhds_of_poly_complex_lem (p : Polynomial ℂ) (D : ℕ) (A B : AuxStruct4) :
    aux_sym_262 (aux_sym_4071 p D A B) =ᶠ[𝓝 0] fun t => aux_decl_427 p D (aux_sym_262 A t) (aux_sym_262 B t) := by
  have h_step_12338 : ∀ l ∈ Finset.range (D + 1),
      ∀ᶠ t in 𝓝 (0 : ℂ), aux_sym_262 (AuxStruct4.const (p.coeff l) * A ^ l * B ^ (D - l)) t =
        p.coeff l * aux_sym_262 A t ^ l * aux_sym_262 B t ^ (D - l) := by
    intro l _
    filter_upwards [nhds_lem_6 (AuxStruct4.const (p.coeff l) * A ^ l) (B ^ (D - l)),
      nhds_lem_6 (AuxStruct4.const (p.coeff l)) (A ^ l), nhds_of_complex_lem (p.coeff l), nhds_lem_9 A l,
      nhds_lem_9 B (D - l)] with t h1 h2 h3 h4 h5
    simp only [Pi.mul_apply, Pi.pow_apply] at h1 h2 h4 h5
    rw [h1, h2, h3, h4, h5]
  filter_upwards [nhds_sum_mem_of_finset_lem (Finset.range (D + 1))
      (fun l => AuxStruct4.const (p.coeff l) * A ^ l * B ^ (D - l)),
    (Filter.eventually_all_finset _).2 h_step_12338] with t h1 h2
  rw [aux_sym_4071, h1, Finset.sum_apply, aux_decl_427]
  exact Finset.sum_congr rfl h2

def aux_sym_2222 (G : Polynomial (Polynomial ℂ)) (A B : AuxStruct4) : Polynomial AuxStruct4 :=
  ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.C (aux_sym_4071 (G.coeff j) (aux_sym_8921 G) A B) * X ^ j

theorem poly_coeff_le_of_complex_lem_2 (G : Polynomial (Polynomial ℂ)) (A B : AuxStruct4) (j : ℕ) :
    (aux_sym_2222 G A B).coeff j = if j ≤ G.natDegree then aux_sym_4071 (G.coeff j) (aux_sym_8921 G) A B else 0 := by
  simp only [aux_sym_2222, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem poly_le_of_complex_lem_5 (G : Polynomial (Polynomial ℂ)) (A B : AuxStruct4) :
    (aux_sym_2222 G A B).natDegree ≤ G.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [poly_coeff_le_of_complex_lem_2, if_neg (not_le.mpr hN)]

def aux_sym_3402 (A B : AuxStruct4) : Prop :=
  ∀ p : Polynomial ℂ, p ≠ 0 → ∃ᶠ t in 𝓝 (0 : ℂ), aux_sym_262 B t ≠ 0 ∧ p.eval (aux_sym_262 A t / aux_sym_262 B t) ≠ 0

theorem ne_zero_of_poly_complex_lem_6 {A B : AuxStruct4} (h_step_22190 : aux_sym_3402 A B) {p : Polynomial ℂ} (hp : p ≠ 0) {D : ℕ}
    (hD : p.natDegree ≤ D) : aux_sym_4071 p D A B ≠ 0 := by
  intro h0
  have h1 := nhds_of_poly_complex_lem p D A B
  rw [h0] at h1
  obtain ⟨t, ⟨hb, aux_sym_398⟩, h2⟩ := ((h_step_22190 p hp).and_eventually (h1.symm.trans nhds_lem_12)).exists
  simp only [Pi.zero_apply] at h2
  rw [aux_sym_7095 p D hD _ _ hb] at h2
  exact mul_ne_zero (pow_ne_zero D hb) aux_sym_398 h2

theorem ne_zero_of_poly_complex_lem_3 {A B : AuxStruct4} (h_step_22190 : aux_sym_3402 A B) {G : Polynomial (Polynomial ℂ)} (hG : G ≠ 0) :
    aux_sym_2222 G A B ≠ 0 := by
  intro h
  have h1 := congrArg (fun F => Polynomial.coeff F G.natDegree) h
  simp only [poly_coeff_le_of_complex_lem_2, le_refl, if_true, coeff_zero] at h1
  exact ne_zero_of_poly_complex_lem_6 h_step_22190 (leadingCoeff_ne_zero.mpr hG) (poly_coeff_le_of_complex_lem G _) h1

theorem complex_eventually_ne_zero_of_poly_lem (G : Polynomial (Polynomial ℂ)) (A B : AuxStruct4) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x y : ℂ, aux_sym_262 B t ≠ 0 → x = aux_sym_262 A t / aux_sym_262 B t → evalEval x y G = 0 →
      (aux_decl_609 (aux_sym_2222 G A B) t).IsRoot y := by
  have hj : ∀ j ∈ Finset.range (G.natDegree + 1), ∀ᶠ t in 𝓝 (0 : ℂ),
      aux_sym_262 ((aux_sym_2222 G A B).coeff j) t = aux_decl_427 (G.coeff j) (aux_sym_8921 G) (aux_sym_262 A t) (aux_sym_262 B t) := by
    intro j hj
    rw [poly_coeff_le_of_complex_lem_2, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    exact nhds_of_poly_complex_lem _ _ _ _
  filter_upwards [(Filter.eventually_all_finset _).2 hj, nhds_lem_12] with t h1 h0 x y hb hx hG
  have h_step_23571 := poly_le_of_complex_lem_5 G A B
  have e1 : (aux_decl_609 (aux_sym_2222 G A B) t).eval y =
      ∑ j ∈ Finset.range (G.natDegree + 1), aux_sym_262 ((aux_sym_2222 G A B).coeff j) t * y ^ j := by
    rw [aux_decl_609, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h_step_23571)) ?_
    intro j _ hj
    have : (aux_sym_2222 G A B).natDegree < j := by
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [coeff_eq_zero_of_natDegree_lt this, h0, Pi.zero_apply, zero_mul]
  have e2 : evalEval x y G =
      ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).eval x * y ^ j := by
    rw [evalEval, eval_eq_sum_range (p := G), eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow]
  show (aux_decl_609 (aux_sym_2222 G A B) t).eval y = 0
  rw [e1, Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
  have aux_sym_7858 : ∑ j ∈ Finset.range (G.natDegree + 1),
      aux_decl_427 (G.coeff j) (aux_sym_8921 G) (aux_sym_262 A t) (aux_sym_262 B t) * y ^ j = aux_sym_262 B t ^ aux_sym_8921 G * evalEval x y G := by
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aux_sym_7095 _ _ (poly_coeff_le_of_complex_lem G j) _ _ hb, hx]
    ring
  rw [aux_sym_7858, hG, mul_zero]

end

end aux_sym_1422.P.AuxNs1651
