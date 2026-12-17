import Proofs.WittVector.WittMvpolyPoly53
import Proofs.Polynomial.PolyFinsetCoeff3

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial
open D (aux_sym_1455 mvpolyAlgHomDef_11 aux_sym_7418 aux_sym_7609 aux_decl_179)

namespace AuxNs5737

section
variable {K : Type} [Field K]

theorem aux_sym_6537 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) {i j : ℕ} (hi : i ∈ u.support)
    (hj : j ∈ (u.coeff i).support) : ((j + a * i : ℕ) : ℤ) ≤ n := by
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast Polynomial.le_natDegree_of_mem_supp j hj
  push_cast
  linarith

theorem aux_le_lem_10580 {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) (he : 2 * (N : ℤ) * n + d ≤ e) {i j : ℕ}
    (hi : i ∈ u.support) (hj : j ∈ (u.coeff i).support) : 2 * N * (j + a * i) + d ≤ e := by
  have h3 := aux_sym_6537 hu hi hj
  have h4 : (2 * N : ℤ) * ((j + a * i : ℕ) : ℤ) ≤ 2 * N * n := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : ((2 * N * (j + a * i) + d : ℕ) : ℤ) ≤ e := by push_cast at h4 ⊢; linarith
  exact_mod_cast h5

theorem mvpoly_eq_of_poly_ring_hom_lem_3 {L : Type} [Field L] (f : aux_sym_1455 K →+* L) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u)
    (he : 2 * (N : ℤ) * n ≤ e) (hw : f (MvPolynomial.X (2, 0)) ≠ 0) :
    f (hom a N e u) = f (MvPolynomial.X (2, 0)) ^ e *
      aux_sym_7609 (u.map (mapRingHom (f.comp MvPolynomial.C))) (f (MvPolynomial.X (0, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N))
        (f (MvPolynomial.X (1, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N * a)) := by
  rw [aux_sym_7609, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum, hom, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := aux_le_lem_10580 (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  rw [hm, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, RingHom.coe_comp, Function.comp_apply]
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem mvpoly_eval_lem_20 {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) (he : 2 * (N : ℤ) * n ≤ e)
    (ξ : Fin 3 × Fin 2 → K) (hw : ξ (2, 0) ≠ 0) :
    MvPolynomial.eval ξ (hom a N e u) =
      ξ (2, 0) ^ e * aux_sym_7609 u (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) := by
  have h := mvpoly_eq_of_poly_ring_hom_lem_3 (MvPolynomial.eval ξ) hu he (by simpa using hw)
  have hc : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id K := by ext; simp
  rw [hc, Polynomial.mapRingHom_id, Polynomial.map_id] at h
  simpa using h

theorem of_poly_lem_60 (p : ℕ) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u)
    (he : 2 * (N : ℤ) * n ≤ e) : (hom a N e u).IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) e := by
  rw [hom, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle := aux_le_lem_10580 (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ),
      ((MvPolynomial.X v : aux_sym_1455 K) ^ k).IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (k * aux_sym_5807 (auxDef_11965 a N) p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (aux_sym_5807 (auxDef_11965 a N) p) ((u.coeff i).coeff j)).mul
    (hx (0, 0) j)).mul (hx (1, 0) i)).mul (hx (2, 0) m)
  rw [hm, Nat.add_sub_cancel]
  convert this using 1
  simp only [aux_sym_5807, auxDef_11965]
  simp
  ring

theorem mvpoly_of_poly_lem {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) (he : 2 * (N : ℤ) * n + d ≤ e) :
    (MvPolynomial.X (2, 0) : aux_sym_1455 K) ^ d ∣ hom a N e u := by
  rw [hom, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have hle := aux_le_lem_10580 hu he hi hj
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

theorem aux_eq_zero_lem_5 (a N e : ℕ) : hom a N e (0 : K[X][X]) = 0 := by simp [hom]

theorem aux_eq_lem_13212 (a N e : ℕ) (u v : K[X][X]) : hom a N e (u + v) = hom a N e u + hom a N e v := by
  unfold hom
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem mvpoly_eq_lem_229 (a N e i j : ℕ) (k : K) :
    hom a N e (monomial i (monomial j k)) = (MvPolynomial.C k : aux_sym_1455 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i)) := by
  unfold hom
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem eq_of_poly_lem_89 (a N : ℕ) (G H : K[X][X]) : mvpolyPolySumDef_9 a N (G + H) = mvpolyPolySumDef_9 a N G + mvpolyPolySumDef_9 a N H := by
  unfold mvpolyPolySumDef_9
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem mvpoly_eq_lem_62 (a N i j : ℕ) (k : K) :
    mvpolyPolySumDef_9 a N (monomial i (monomial j k)) = MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  unfold mvpolyPolySumDef_9
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem eq_of_poly_lem_206 (u v : K[X][X]) : aux_decl_179 (u + v) = aux_decl_179 u + aux_decl_179 v := by
  unfold aux_decl_179
  exact Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => by simp

theorem eq_of_poly_lem_125 (i : ℕ) (c : K[X]) : aux_decl_179 (monomial i c) = monomial i (derivative c) := by
  unfold aux_decl_179
  rw [Polynomial.sum_monomial_index _ _ (by simp)]

theorem eq_of_poly_lem_67 (a N : ℕ) (G : K[X][X]) : mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a N G) = hom a N (2 * N * (a * N)) G := by
  rw [mvpolyPolySumDef_9, hom, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, D.mvpolyAlgHomDef_11, MvPolynomial.rename_X, MvPolynomial.rename_C]
  rw [Nat.sub_sub, Nat.mul_sub, add_comm (a * i) j]

theorem mvpoly_eq_of_poly_lem_2 (a N : ℕ) (G : K[X][X]) :
    mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 1 (mvpolyPolySumDef_9 a N G)) = hom a N (2 * N * (a * N) - 2 * N * a) (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [eq_of_poly_lem_89, map_add, map_add, hG, hH, derivative_add, aux_eq_lem_13212]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, eq_of_poly_lem_89, map_add, map_add, hc, hd, derivative_add, aux_eq_lem_13212]
    | monomial j k =>
      have aux_sym_1068 : (monomial j k : K[X]) * (n : K[X]) = monomial j (k * n) := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, ← map_natCast (C : K →+* K[X]) n]
        ring
      rw [mvpoly_eq_lem_62, derivative_monomial, aux_sym_1068]
      rcases n with _ | n
      · simp [aux_eq_zero_lem_5]
      · rw [Nat.add_sub_cancel, mvpoly_eq_lem_229]
        have hE : 2 * N * (a * N - a * (n + 1) - j) = 2 * N * (a * N) - 2 * N * a - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.mvpolyAlgHomDef_11, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem mvpoly_eq_of_poly_lem_3 (a N : ℕ) (G : K[X][X]) :
    mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 0 (mvpolyPolySumDef_9 a N G)) = hom a N (2 * N * (a * N) - 2 * N) (aux_decl_179 G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [eq_of_poly_lem_89, map_add, map_add, hG, hH, eq_of_poly_lem_206, aux_eq_lem_13212]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, eq_of_poly_lem_89, map_add, map_add, hc, hd, ← aux_eq_lem_13212, ← eq_of_poly_lem_206]
    | monomial j k =>
      rw [mvpoly_eq_lem_62, eq_of_poly_lem_125, derivative_monomial]
      rcases j with _ | j
      · simp [aux_eq_zero_lem_5]
      · rw [Nat.add_sub_cancel, mvpoly_eq_lem_229]
        have hE : 2 * N * (a * N - a * n - (j + 1)) = 2 * N * (a * N) - 2 * N - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.mvpolyAlgHomDef_11, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem of_poly_lem_129 {a N : ℕ} {G : K[X][X]} (hG : aux_sym_7418 a (a * N : ℕ) G) :
    (mvpolyPolySumDef_9 a N G).IsWeightedHomogeneous (auxDef_11965 a N) (2 * N * (a * N)) := by
  rw [mvpolyPolySumDef_9, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ a * N := by exact_mod_cast aux_sym_6537 hG hi hj
  obtain ⟨m, hm⟩ : ∃ m, a * N = j + a * i + m := ⟨a * N - (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3) (k : ℕ),
      ((MvPolynomial.X v : MvPolynomial (Fin 3) K) ^ k).IsWeightedHomogeneous (auxDef_11965 a N) (k * auxDef_11965 a N v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (auxDef_11965 a N) ((G.coeff i).coeff j)).mul
    (hx 0 j)).mul (hx 1 i)).mul (hx 2 (2 * N * m))
  rw [show a * N - a * i - j = m by omega]
  convert this using 1
  simp only [auxDef_11965]
  simp
  rw [hm]
  ring

theorem mvpoly_eval_eq_of_ring_hom_lem_8 {L : Type} [CommRing L] (f : aux_sym_1455 K →+* L) (C0 : MvPolynomial (Fin 3) K) :
    f (mvpolyAlgHomDef_11 K C0) = MvPolynomial.eval₂ (f.comp MvPolynomial.C) (fun j => f (MvPolynomial.X (j, 0))) C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [D.mvpolyAlgHomDef_11]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    simp [D.mvpolyAlgHomDef_11]

theorem mvpoly_eval_eq_of_ring_hom_lem_2 {L : Type} [Field L] (φ : K →+* L) (C0 : MvPolynomial (Fin 3) K) (τ σ : L) :
    aux_sym_7609 ((mvpolyPolyAevalDef_20 C0).map (mapRingHom φ)) τ σ = MvPolynomial.eval₂ φ ![τ, σ, 1] C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_20, aux_sym_7609]
  | add p q hp hq =>
    rw [mvpolyPolyAevalDef_20, map_add, Polynomial.map_add, ← mvpolyPolyAevalDef_20, ← mvpolyPolyAevalDef_20, MvPolynomial.eval₂_add, ← hp, ← hq]
    simp [aux_sym_7609]
  | mul_X p j hp =>
    rw [mvpolyPolyAevalDef_20, map_mul, Polynomial.map_mul, ← mvpolyPolyAevalDef_20, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    simp only [aux_sym_7609, Polynomial.eval_mul]
    congr 1
    fin_cases j <;> simp

theorem mvpoly_eval_eq_of_ring_hom_lem_11 {σ R L : Type} [CommSemiring R] [CommSemiring L] (g : R →+* L) {w : σ → ℕ} {n : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsWeightedHomogeneous w n) (c : L) (x : σ → L) :
    MvPolynomial.eval₂ g (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval₂ g x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval₂_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

abbrev aux_sym_907 (K : Type) [Field K] := FractionRing (aux_sym_1455 K)

theorem alg_hom_injective_lem_5 : Function.Injective (algebraMap (aux_sym_1455 K) (aux_sym_907 K)) := IsFractionRing.injective _ _

theorem mvpoly_alg_hom_ne_zero_lem_17 (v : Fin 3 × Fin 2) : algebraMap (aux_sym_1455 K) (aux_sym_907 K) (MvPolynomial.X v) ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap (aux_sym_1455 K) (aux_sym_907 K)), alg_hom_injective_lem_5.eq_iff]
  exact MvPolynomial.X_ne_zero _

theorem eq_of_mvpoly_lem_241 {a N e : ℕ} {n : ℤ} {C0 : MvPolynomial (Fin 3) K} (hC : C0.IsWeightedHomogeneous (auxDef_11965 a N) e)
    (hw : aux_sym_7418 a n (mvpolyPolyAevalDef_20 C0)) (he : 2 * (N : ℤ) * n ≤ e) : mvpolyAlgHomDef_11 K C0 = hom a N e (mvpolyPolyAevalDef_20 C0) := by
  apply alg_hom_injective_lem_5
  have hX := mvpoly_alg_hom_ne_zero_lem_17 (K := K) (2, 0)
  rw [mvpoly_eq_of_poly_ring_hom_lem_3 _ hw he hX, mvpoly_eval_eq_of_ring_hom_lem_2, mvpoly_eval_eq_of_ring_hom_lem_8]
  set W := algebraMap (aux_sym_1455 K) (aux_sym_907 K) (MvPolynomial.X (2, 0))
  have aux_sym_2202 : (fun j : Fin 3 => algebraMap (aux_sym_1455 K) (aux_sym_907 K) (MvPolynomial.X (j, 0))) = fun j =>
      W ^ auxDef_11965 a N j * ![algebraMap (aux_sym_1455 K) (aux_sym_907 K) (MvPolynomial.X (0, 0)) / W ^ (2 * N),
        algebraMap (aux_sym_1455 K) (aux_sym_907 K) (MvPolynomial.X (1, 0)) / W ^ (2 * N * a), 1] j := by
    funext j
    fin_cases j <;> simp [auxDef_11965, W] <;> field_simp
  rw [aux_sym_2202, mvpoly_eval_eq_of_ring_hom_lem_11 _ hC]

theorem aux_lem_4254 {a N e e' : ℕ} {n n' : ℤ} {u v : K[X][X]} (hu : aux_sym_7418 a n u) (aux_sym_6589 : aux_sym_7418 a n' v)
    (he : 2 * (N : ℤ) * n ≤ e) (aux_sym_7719 : 2 * (N : ℤ) * n' ≤ e') :
    hom a N (e + e') (u * v) = hom a N e u * hom a N e' v := by
  have huv : aux_sym_7418 a (n + n') (u * v) := (D.aux_lem_28977 K a).1 _ _ _ _ hu aux_sym_6589
  apply alg_hom_injective_lem_5
  have hX := mvpoly_alg_hom_ne_zero_lem_17 (K := K) (2, 0)
  rw [map_mul, mvpoly_eq_of_poly_ring_hom_lem_3 _ huv (by push_cast; linarith) hX, mvpoly_eq_of_poly_ring_hom_lem_3 _ hu he hX, mvpoly_eq_of_poly_ring_hom_lem_3 _ aux_sym_6589 aux_sym_7719 hX,
    Polynomial.map_mul]
  simp only [aux_sym_7609, Polynomial.eval_mul]
  ring

theorem mvpoly_eq_of_poly_lem_5 {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) (he : 2 * (N : ℤ) * n ≤ e) :
    hom a N (e + d) u = MvPolynomial.X (2, 0) ^ d * hom a N e u := by
  apply alg_hom_injective_lem_5
  have hX := mvpoly_alg_hom_ne_zero_lem_17 (K := K) (2, 0)
  rw [map_mul, mvpoly_eq_of_poly_ring_hom_lem_3 _ hu (by push_cast; linarith) hX, mvpoly_eq_of_poly_ring_hom_lem_3 _ hu he hX, map_pow]
  ring

theorem mvpoly_lem_131 {p : ℕ} [Fact p.Prime] [CharP K p] {a N e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (auxDef_11965 a N) e) :
    MvPolynomial.X (2, 0) ^ p *
        (∑ j, mvpolyAlgHomDef_11 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + mvpolyAlgHomDef_11 K C0) -
      (e : aux_sym_1455 K) * MvPolynomial.X (2, 1) * mvpolyAlgHomDef_11 K W ^ p =
      MvPolynomial.X (2, 0) ^ p * mvpolyAlgHomDef_11 K C0 + mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 1 W) ^ p * lead p (2 * N * a) 1 +
        mvpolyAlgHomDef_11 K (MvPolynomial.pderiv 0 W) ^ p * lead p (2 * N) 0 := by
  have aux_sym_1276 : ∀ n : ℕ, ((n : aux_sym_1455 K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have h_step_4308 := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, auxDef_11965, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at h_step_4308
  have hE := congrArg (mvpolyAlgHomDef_11 K) h_step_4308
  simp only [map_add, map_mul, map_natCast, D.mvpolyAlgHomDef_11, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, aux_sym_1276] at hP
  simp only [map_pow, Fin.sum_univ_three, lead, D.mvpolyAlgHomDef_11]
  linear_combination MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) * hP

end

end AuxNs5737

end aux_sym_5167.AuxNs4750
