import Proofs.WittVector.WittNumberFieldMvpoly44
import Proofs.NumberField.NumberFieldPolyRingHomEq7

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs3829.AuxNs400
open Polynomial NumberField aux_sym_5167.AuxNs4750.AuxNs400

section Quotient
variable {R : Type} [CommRing R]

def polyIdealAlgHomDef_2 (G : R[X]) (u : R) : AdjoinRoot (taylor u G) ≃ₐ[R] AdjoinRoot G :=
  Ideal.quotientEquivAlg (Ideal.span {taylor u G}) (Ideal.span {G}) (taylorEquiv u).symm (by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    exact ((taylorEquiv u).symm_apply_apply G).symm)

theorem norm_eq_of_poly_lem (G H : R[X]) (u : R) :
    Algebra.norm R (AdjoinRoot.mk (taylor u G) (taylor u H)) = Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [← Algebra.norm_eq_of_algEquiv (polyIdealAlgHomDef_2 G u) (AdjoinRoot.mk (taylor u G) (taylor u H))]
  congr 1
  exact congrArg (Ideal.Quotient.mk (Ideal.span {G})) ((taylorEquiv u).symm_apply_apply H)

theorem of_poly_lem_15 [IsDomain R] {G : R[X]} (hG : Irreducible G) (u : R) : Irreducible (taylor u G) :=
  (MulEquiv.irreducible_iff (f := (taylorEquiv u).toRingEquiv.toMulEquiv)).2 hG

end Quotient

section AuxNs972
variable {K : Type} [Field K]

theorem eq_of_poly_lem_79 (u v : K[X][X]) : D.aux_decl_179 (u * v) = D.aux_decl_179 u * v + u * D.aux_decl_179 v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, D.aux_sym_4573, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem poly_eq_zero_lem_24 : D.aux_decl_179 (X : K[X][X]) = 0 := by
  have h := D.eq_of_poly_lem_228 (1 : K[X][X])
  rwa [one_mul, ← C_1, D.eq_of_poly_lem_239, derivative_one, C_0, zero_mul] at h

theorem eq_of_poly_lem_176 (u : K[X]) (G : K[X][X]) :
    D.aux_decl_179 (taylor u G) = taylor u (D.aux_decl_179 G) + C (derivative u) * taylor u (derivative G) := by
  have hY : D.aux_decl_179 (X + C u : K[X][X]) = C (derivative u) := by rw [D.eq_of_poly_lem_206, poly_eq_zero_lem_24, D.eq_of_poly_lem_239, zero_add]
  refine Polynomial.induction_on G (fun b => ?_) (fun p q hp hq => ?_) (fun n b h => ?_)
  · rw [taylor_C, D.eq_of_poly_lem_239, taylor_C, derivative_C, map_zero, mul_zero, add_zero]
  · rw [map_add, D.eq_of_poly_lem_206, hp, hq, D.eq_of_poly_lem_206, map_add, derivative_add, map_add]
    ring
  · have e : C b * X ^ (n + 1) = C b * X ^ n * X := by ring
    have hd : derivative (C b * X ^ n * X) = derivative (C b * X ^ n) * X + C b * X ^ n := by
      rw [derivative_mul, derivative_X, mul_one]
    rw [e, taylor_mul, taylor_X, eq_of_poly_lem_79, h, hY, D.eq_of_poly_lem_228, hd]
    simp only [map_add, taylor_mul, taylor_X]
    ring

theorem eq_of_poly_lem_105 {R : Type} [CommRing R] (u : R) (G : R[X]) :
    derivative (taylor u G) = taylor u (derivative G) := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]

def aux_sym_4519 (l : K) (G : K[X][X]) : K[X][X] := taylor (-(C l * X)) G

theorem aux_lem_30641 (l : K) (G H : K[X][X]) : aux_sym_4519 l (G * H) = aux_sym_4519 l G * aux_sym_4519 l H := taylor_mul _ _ _

theorem aux_eq_lem_11518 (l : K) (p : K[X]) : aux_sym_4519 l (C p) = C p := taylor_C _ _

theorem eq_of_poly_lem_35 (l : K) (G : K[X][X]) :
    D.aux_decl_179 (aux_sym_4519 l G) = aux_sym_4519 l (D.aux_decl_179 G) - C (C l) * aux_sym_4519 l (derivative G) := by
  rw [aux_sym_4519, eq_of_poly_lem_176, derivative_neg, derivative_C_mul_X, map_neg, neg_mul, ← sub_eq_add_neg]
  rfl

theorem eq_of_poly_lem_215 (l : K) (G : K[X][X]) : derivative (aux_sym_4519 l G) = aux_sym_4519 l (derivative G) :=
  eq_of_poly_lem_105 _ _

theorem aux_lem_30324 (l : K) (G H : K[X][X]) : aux_sym_2804 (aux_sym_4519 l G) (aux_sym_4519 l H) = aux_sym_2804 G H :=
  norm_eq_of_poly_lem G H _

theorem poly_coeff_le_lem_65 {a N : ℕ} (ha : 1 ≤ a) {G : K[X][X]} (hS : AuxNs38 a N G) (l : K) (i : ℕ) :
    ((aux_sym_4519 l G).coeff i).natDegree ≤ a * (N - i) := by
  have hlt : (hasseDeriv i G).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le G i).trans ((Nat.sub_le _ _).trans hS.deg.le))
  have hu : (-(C l * X) : K[X]).natDegree ≤ 1 := by
    rw [natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  rw [aux_sym_4519, taylor_coeff, eval_eq_sum_range' hlt]
  refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  rw [hasseDeriv_coeff]
  by_cases hm : m + i ≤ N
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have h1 : ((((m + i).choose i : ℕ) : K[X]) * G.coeff (m + i)).natDegree ≤ a * (N - (m + i)) := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_natCast, zero_add]
      exact hS.wt _
    have h2 := natDegree_pow_le_of_le m hu
    refine natDegree_mul_le.trans ((add_le_add h1 h2).trans ?_)
    have e1 : N - (m + i) = k := by omega
    have e2 : N - i = m + k := by omega
    rw [e1, e2]
    nlinarith
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hS.deg]; omega), mul_zero, zero_mul, natDegree_zero]
    exact Nat.zero_le _

theorem of_poly_lem_260 {a N : ℕ} (ha : 1 ≤ a) {G : K[X][X]} (hS : AuxNs38 a N G) (l : K) : AuxNs38 a N (aux_sym_4519 l G) :=
  ⟨by rw [Monic, aux_sym_4519, leadingCoeff_taylor]; exact hS.monic, by rw [aux_sym_4519, natDegree_taylor]; exact hS.deg,
    poly_coeff_le_lem_65 ha hS l⟩

theorem of_poly_lem_74 {a N l : ℕ} {G : K[X][X]} (hD : AuxStruct29 a N l G) : AuxStruct29 a N 0 (aux_sym_4519 (l : K) G) := by
  have e1 : aux_sym_2804 (aux_sym_4519 (l : K) G) (derivative (aux_sym_4519 (l : K) G)) = aux_sym_2804 G (derivative G) := by
    rw [eq_of_poly_lem_215, aux_lem_30324]
  have e2 : aux_sym_2804 (aux_sym_4519 (l : K) G) (((0 : ℕ) : K[X][X]) * derivative (aux_sym_4519 (l : K) G) - D.aux_decl_179 (aux_sym_4519 (l : K) G)) =
      aux_sym_2804 G ((l : K[X][X]) * derivative G - D.aux_decl_179 G) := by
    rw [← aux_lem_30324 (l : K) G ((l : K[X][X]) * derivative G - D.aux_decl_179 G)]
    congr 1
    have hl : ((l : ℕ) : K[X][X]) = C (C (l : K)) := by simp
    rw [eq_of_poly_lem_35, hl]
    simp only [aux_sym_4519, map_sub, taylor_mul, taylor_C, Nat.cast_zero, zero_mul]
    ring
  refine ⟨hD.a1, hD.N2, of_poly_lem_260 hD.a1 hD.shape _, by rw [e1]; exact hD.ne, fun h h1 h2 => ?_⟩
  rw [e1] at h1 ⊢
  rw [e2] at h2
  exact hD.R h h1 h2

theorem of_poly_ring_hom_lem_3 {L : Type} [Field L] (ι : K →+* L) {G : K[X][X]}
    (hG : Irreducible (G.map (mapRingHom ι))) (l : K) : Irreducible ((aux_sym_4519 l G).map (mapRingHom ι)) := by
  rw [aux_sym_4519, map_taylor]
  exact of_poly_lem_15 hG _

theorem eval_eq_of_poly_lem_6 (G : K[X][X]) (q : K[X]) (t : K) :
    (G.eval q).eval t = (G.map (evalRingHom t)).eval (q.eval t) := by
  rw [eval_map]
  change evalRingHom t (eval₂ (RingHom.id _) q G) = _
  rw [hom_eval₂, RingHom.comp_id]
  rfl

theorem eq_of_poly_lem_202 (l : K) (G : K[X][X]) (s t : K) : D.aux_sym_7609 (aux_sym_4519 l G) t (s + l * t) = D.aux_sym_7609 G t s := by
  simp only [D.aux_sym_7609]
  rw [aux_sym_4519, taylor_eval, eval_eq_of_poly_lem_6, eval_eq_of_poly_lem_6]
  congr 1
  simp only [eval_add, eval_C, eval_neg, eval_mul, eval_X]
  ring

theorem of_poly_lem_68 {a N : ℕ} {c : K} {G : K[X][X]} (hD : AuxStruct29 a N 0 G) (hc : c ≠ 0) :
    AuxStruct29 a N 0 (G.scaleRoots (C c)) := by
  have h_step_16576 := hD.shape.monic
  have aux_sym_8921 := hD.shape.deg
  have hN : 1 ≤ N := by have := hD.N2; omega
  have hk : IsUnit (C c) := Polynomial.isUnit_C.2 (Ne.isUnit hc)
  have e1 : aux_sym_2804 (G.scaleRoots (C c)) (derivative (G.scaleRoots (C c))) =
      Algebra.norm K[X] (AdjoinRoot.of G (C c ^ (N - 1))) * aux_sym_2804 G (derivative G) := by
    show Algebra.norm K[X] _ = _
    rw [norm_eq_of_poly_lem_2 G _ hk, eq_of_poly_lem_161 aux_sym_8921, norm_of_poly_lem_4]
    rfl
  have e2 : aux_sym_2804 (G.scaleRoots (C c)) (((0 : ℕ) : K[X][X]) * derivative (G.scaleRoots (C c)) -
      D.aux_decl_179 (G.scaleRoots (C c))) =
      Algebra.norm K[X] (AdjoinRoot.of G (C c ^ N)) * aux_sym_2804 G (((0 : ℕ) : K[X][X]) * derivative G - D.aux_decl_179 G) := by
    simp only [Nat.cast_zero, zero_mul, zero_sub]
    show Algebra.norm K[X] _ = _
    rw [norm_eq_of_poly_lem_2 G _ hk, neg_comp, eq_of_poly_lem_87 aux_sym_8921, ← mul_neg, norm_of_poly_lem_4]
    rfl
  have hu1 := norm_of_poly_lem G (hk.pow (N - 1))
  have hu2 := norm_of_poly_lem G (hk.pow N)
  have h_step_12376 : ∀ {v : K[X]} (x : K[X]), IsUnit v → (v * x).natDegree = x.natDegree := fun x aux_sym_6589 => by
    obtain ⟨e, he, rfl⟩ := Polynomial.isUnit_iff.1 aux_sym_6589
    exact natDegree_C_mul he.ne_zero
  refine ⟨hD.a1, hD.N2, ⟨(monic_scaleRoots_iff _).2 h_step_16576, by rw [natDegree_scaleRoots, aux_sym_8921], fun i => ?_⟩,
    ?_, fun h h1 h2 => ?_⟩
  · rw [coeff_scaleRoots, ← C_pow]
    exact (natDegree_mul_C_le _ _).trans (hD.shape.wt i)
  · rw [e1]
    exact mul_ne_zero hu1.ne_zero hD.ne
  · rw [e1] at h1 ⊢
    rw [e2] at h2
    rw [h_step_12376 _ hu1]
    exact hD.R h (hu1.dvd_mul_left.1 h1) (hu2.dvd_mul_left.1 h2)

end AuxNs972

section AuxNs6858
variable {F : Type} [Field F] [NumberField F]

theorem coeff_le_of_poly_lem_28 (S : Subring F) {G : F[X][X]} {N l : ℕ} (hG : G.natDegree ≤ N) {B : ℝ} (hB0 : 0 ≤ B)
    (hS : ∀ i k, (G.coeff i).coeff k ∈ S) (hB : ∀ i k, house ((G.coeff i).coeff k) ≤ B) (i k : ℕ) :
    ((aux_sym_4519 (l : F) G).coeff i).coeff k ∈ S ∧
      house (((aux_sym_4519 (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * B) := by
  have hlt : (hasseDeriv i G).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le G i).trans ((Nat.sub_le _ _).trans hG))
  have h_step_12338 : ∀ m, ((hasseDeriv i G).coeff m * (-(C (l : F) * X)) ^ m).coeff k =
      (((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) := by
    intro m
    have hc : ((((m + i).choose i : ℕ)) : F[X]) = C ((((m + i).choose i : ℕ)) : F) := (map_natCast C _).symm
    have e : (hasseDeriv i G).coeff m * (-(C (l : F) * X)) ^ m =
        C ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m) * (G.coeff (m + i) * X ^ m) := by
      rw [hasseDeriv_coeff, hc, C_mul, C_pow, C_neg]
      ring
    rw [e, coeff_C_mul, coeff_mul_X_pow']
  have hsum : ((aux_sym_4519 (l : F) G).coeff i).coeff k = ∑ m ∈ Finset.range (N + 1),
      (((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) := by
    rw [aux_sym_4519, taylor_coeff, eval_eq_sum_range' hlt, finsetSum_coeff]
    exact Finset.sum_congr rfl fun m _ => h_step_12338 m
  have hl : house (-(l : F)) = l := by
    rw [show -(l : F) = ((-(l : ℤ) : ℤ) : F) by push_cast; ring, house_intCast]
    simp
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have h_step_35672 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rw [hsum]
  refine ⟨S.sum_mem fun m _ => S.mul_mem (S.mul_mem (natCast_mem S _) (S.pow_mem (S.neg_mem (natCast_mem S l)) _))
    (by split_ifs; exacts [hS _ _, S.zero_mem]), ?_⟩
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ m ∈ Finset.range (N + 1), house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m *
        (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0))
      ≤ ∑ _m ∈ Finset.range (N + 1), (2 * ((l : ℝ) + 1)) ^ N * B := Finset.sum_le_sum fun m hm => ?_
    _ = (N + 1) * ((2 * (l + 1)) ^ N * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  rw [Finset.mem_range] at hm
  by_cases aux_sym_1068 : m ≤ k ∧ m + i ≤ N
  · simp only [aux_sym_1068.1, ↓reduceIte]
    have h1 : (((m + i).choose i : ℕ) : ℝ) ≤ 2 ^ N := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) aux_sym_1068.2)
    have h2 : (l : ℝ) ^ m ≤ ((l : ℝ) + 1) ^ N :=
      (pow_le_pow_left₀ h_step_35672 (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
    calc house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (G.coeff (m + i)).coeff (k - m))
        ≤ house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m) * house ((G.coeff (m + i)).coeff (k - m)) :=
          house_mul_le _ _
      _ ≤ ((((m + i).choose i : ℕ) : ℝ) * (l : ℝ) ^ m) * B := by
          refine mul_le_mul ((house_mul_le _ _).trans ?_) (hB _ _) (house_nonneg _) (by positivity)
          rw [aux_sym_5167.D.aux_eq_lem_12985, ← hl]
          exact mul_le_mul_of_nonneg_left (house_pow _ _).le (Nat.cast_nonneg _)
      _ ≤ (2 ^ N * ((l : ℝ) + 1) ^ N) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hB0
      _ = (2 * ((l : ℝ) + 1)) ^ N * B := by rw [mul_pow]
  · have hz : (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) = 0 := by
      split_ifs with h
      · have h' := not_and.1 aux_sym_1068 h
        rw [coeff_eq_zero_of_natDegree_lt (p := G) (n := m + i) (by omega), coeff_zero]
      · rfl
    rw [hz, mul_zero, h0]
    positivity

end AuxNs6858

end aux_sym_5167.AuxNs4750.AuxNs3829.AuxNs400
