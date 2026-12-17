module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

theorem of_mvpoly_lem_162 {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

theorem of_mvpoly_lem_63 {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

theorem sum_mem_of_mvpoly_finset_lem_13 {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k) {n : ℕ}
    (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))

theorem of_mvpoly_lem_384 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) : (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))

theorem of_mvpoly_lem_328 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1 (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))

theorem of_mvpoly_lem_427 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

theorem of_mvpoly_ring_hom_lem_24 {k' : Type*} [CommRing k'] (f : k →+* k') {φ : MvPolynomial (Fin 2) k}
    {n : ℕ} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])

theorem mvpoly_lem_149 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem of_mvpoly_lem_365 (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine sum_mem_of_mvpoly_finset_lem_13 _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights

theorem finsupp_eq_lem_31 (a b : ℕ) (d : Fin 2 →₀ ℕ) : Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, aux_sym_5167.AuxNs191.wt]

theorem of_mvpoly_lem_334 (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (mvpolyCoeffSumDef_31 p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    of_mvpoly_lem_384 (of_mvpoly_lem_365 p h) (by simpa using h.pow p)
  unfold mvpolyCoeffSumDef_31
  exact sum_mem_of_mvpoly_finset_lem_13 _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))

section Expansion
variable {R : Type*} [CommRing R]

def polyFinsetCoeffDef_12 (T : ℕ) (u v : R) (Q : Polynomial R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range (T + 1), Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)

theorem eq_zero_of_poly_lem_35 {T j : ℕ} (hj : T < j) (u v : R) (Q : Polynomial R) : polyFinsetCoeffDef_12 T u v Q j = 0 := by
  unfold polyFinsetCoeffDef_12
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]
  simp

theorem poly_finset_eq_lem_12 {T : ℕ} (u v : R) {Q : Polynomial R} (hQ : Q.natDegree ≤ T) :
    Polynomial.C (u ^ T) * Q = ∑ j ∈ Finset.range (T + 1),
      Polynomial.C (polyFinsetCoeffDef_12 T u v Q j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  set om := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have hQ' : Q = ∑ i ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Q.as_sum_range' (T + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have hX : Polynomial.C u * Polynomial.X = om + Polynomial.C (-v) := by
    rw [hom, map_neg]
    ring
  have key : ∀ i ∈ Finset.range (T + 1), Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (Q.coeff i * u ^ (T - i) * (i.choose j : R) * (-v) ^ (i - j)) *
        om ^ j := by
    intro i hi
    have h_step_53039 : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hu : u ^ T = u ^ (T - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel h_step_53039]
    have h1 : Polynomial.C (u ^ T) * (Polynomial.C (Q.coeff i) * Polynomial.X ^ i) =
        Polynomial.C (Q.coeff i * u ^ (T - i)) * (Polynomial.C u * Polynomial.X) ^ i := by
      rw [hu, mul_pow]
      simp only [map_mul, map_pow]
      ring
    rw [h1, hX, add_pow, Finset.mul_sum, Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ T + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, map_natCast, map_neg]
      ring
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  conv_lhs => rw [hQ']
  rw [Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polyFinsetCoeffDef_12, map_sum, Finset.sum_mul]

def polyLinearMapRingHomDef_2 (T : ℕ) (u v : R) (j : ℕ) : Polynomial R →ₗ[R] R where
  toFun Q := polyFinsetCoeffDef_12 T u v Q j
  map_add' Q₁ Q₂ := by simp only [polyFinsetCoeffDef_12, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    simp only [polyFinsetCoeffDef_12, Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

end Expansion

section h_step_30626
variable (p : ℕ) [Fact p.Prime]

theorem mvpoly_alg_hom_eq_lem_66 (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    AuxNs4987 p l m Ψ ^ p = C (algebraMap (ZMod p) (aux_sym_7328 p) l) * pderiv 0 (mvpolyDef_159 p Ψ) ^ p +
      C (algebraMap (ZMod p) (aux_sym_7328 p) m) * pderiv 1 (mvpolyDef_159 p Ψ) ^ p := by
  have : CharP (aux_sym_7328 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_7328 p)).injective p
  have hc : ∀ t : ZMod p, (C (algebraMap (ZMod p) (aux_sym_7328 p) t) : aux_sym_7579 p) ^ p = C (algebraMap (ZMod p) (aux_sym_7328 p) t) := by
    intro t
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  rw [AuxNs4987, add_pow_char, mul_pow, mul_pow, hc, hc]

theorem poly_alg_hom_eq_of_mvpoly_lem_2 (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    mvpolyPolyAlgHomDef_35 p a b l m Ψ = Polynomial.C (AuxNs4987 p l m Ψ ^ p) * Polynomial.X + Polynomial.C
      (C (algebraMap (ZMod p) (aux_sym_7328 p) l) * (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Ψ) -
        C (algebraMap (ZMod p) (aux_sym_7328 p) m) * (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Ψ)) := by
  rw [mvpoly_alg_hom_eq_lem_66]
  simp only [mvpolyPolyAlgHomDef_35, mvpolyPolyDef_21, mvpolyPolyDef_38, map_add, map_sub, map_mul]
  ring

theorem alg_hom_zmod_exists_of_mvpoly_lem {a b δ : ℕ} (l m : ZMod p) {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : Φ.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) δ) (ha : a ≤ δ) (hb : b ≤ δ) (h_step_49023 : a = b ∨ l * m = 0) :
    ∃ g : ℕ, (AuxNs4987 p l m Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) g ∧
      (C (algebraMap (ZMod p) (aux_sym_7328 p) l) * (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Φ) -
        C (algebraMap (ZMod p) (aux_sym_7328 p) m) * (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Φ)).IsWeightedHomogeneous
          (aux_sym_5167.AuxNs191.wt a b) (p * g + p * (a + b)) := by
  have hP : (mvpolyDef_159 p Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) δ := of_mvpoly_ring_hom_lem_24 _ hΦ
  have hX : (pderiv 0 (mvpolyDef_159 p Φ)).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (δ - a) := by
    simpa [aux_sym_5167.AuxNs191.wt] using mvpoly_lem_149 hP 0
  have hY : (pderiv 1 (mvpolyDef_159 p Φ)).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (δ - b) := by
    simpa [aux_sym_5167.AuxNs191.wt] using mvpoly_lem_149 hP 1
  have hc : (mvpolyDef_50 p Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (p * δ) :=
    of_mvpoly_ring_hom_lem_24 _ (of_mvpoly_lem_334 p hΦ)
  have hA : (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (p * b + p * δ) :=
    of_mvpoly_lem_162
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (aux_sym_7328 p) (aux_sym_5167.AuxNs191.wt a b) 1).pow p)).mul hc)
      (by simp [aux_sym_5167.AuxNs191.wt])
  have hB : (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (p * a + p * δ) :=
    of_mvpoly_lem_162
      (((isWeightedHomogeneous_C _ _).mul ((isWeightedHomogeneous_X (aux_sym_7328 p) (aux_sym_5167.AuxNs191.wt a b) 0).pow p)).mul hc)
      (by simp [aux_sym_5167.AuxNs191.wt])
  rcases h_step_49023 with hab | hlm
  · refine ⟨δ - a, ?_, ?_⟩
    · rw [AuxNs4987]
      exact (of_mvpoly_lem_427 hX _).add
        (of_mvpoly_lem_427 (of_mvpoly_lem_162 hY (by rw [hab])) _)
    · refine of_mvpoly_lem_384
        (of_mvpoly_lem_427 (of_mvpoly_lem_162 hA ?_) _)
        (of_mvpoly_lem_427 (of_mvpoly_lem_162 hB ?_) _)
      · zify [ha]
        ring
      · subst hab
        zify [ha]
        ring
  · rcases mul_eq_zero.1 hlm with hl | hm
    · refine ⟨δ - b, ?_, ?_⟩
      · rw [AuxNs4987]
        simp only [hl, map_zero, zero_mul, zero_add]
        exact of_mvpoly_lem_427 hY _
      · simp only [hl, map_zero, zero_mul, zero_sub]
        exact of_mvpoly_lem_328 (of_mvpoly_lem_427
          (of_mvpoly_lem_162 hB (by zify [hb]; ring)) _)
    · refine ⟨δ - a, ?_, ?_⟩
      · rw [AuxNs4987]
        simp only [hm, map_zero, zero_mul, add_zero]
        exact of_mvpoly_lem_427 hX _
      · simp only [hm, map_zero, zero_mul, sub_zero]
        exact of_mvpoly_lem_427 (of_mvpoly_lem_162 hA (by zify [ha]; ring)) _

theorem aux_lem_11061 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {h : aux_sym_7579 p}
    (hh : h.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) 0) (aux_sym_8036 : h ≠ 0) : IsUnit h := by
  have hC : h = C (h.coeff 0) := by
    ext d
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · by_contra hcd
      have hw := hh hcd
      rw [finsupp_eq_lem_31] at hw
      obtain ⟨h0, h1⟩ := Nat.add_eq_zero_iff.1 hw
      refine hd (Finsupp.ext fun i => ?_)
      fin_cases i
      · simp [(Nat.mul_eq_zero.1 h0).resolve_right ha.ne']
      · simp [(Nat.mul_eq_zero.1 h1).resolve_right hb.ne']
  rw [hC]
  exact (isUnit_iff_ne_zero.2 fun h0 => aux_sym_8036 (by rw [hC, h0, map_zero])).map C

def aux_sym_10904 (q : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 q.1 + Finsupp.single 1 q.2

theorem aux_injective_lem_124 : Function.Injective aux_sym_10904 := by
  intro q q' h
  have h0 := congrArg (fun d => d 0) h
  have h1 := congrArg (fun d => d 1) h
  simp [aux_sym_10904] at h0 h1
  exact Prod.ext h0 h1

def aux_sym_450 (a b E j : ℕ) : Finset (ℕ × ℕ) :=
  if p * (a + b) * j ≤ E then
    (Finset.range (E - p * (a + b) * j + 1) ×ˢ Finset.range (E - p * (a + b) * j + 1)).filter
      fun q => a * q.1 + b * q.2 = E - p * (a + b) * j
  else ∅

abbrev AuxNs985 (a b E T : ℕ) : Type := (j : Fin (T + 1)) → aux_sym_450 p a b E j → aux_sym_7328 p

def sumDef_95 (a b E T : ℕ) (f : AuxNs985 p a b E T) (j : Fin (T + 1)) : aux_sym_7579 p :=
  ∑ q : aux_sym_450 p a b E j, monomial (aux_sym_10904 q.1) (f j q)

def auxDef_6349 (a b E T : ℕ) : AuxNs985 p a b E T →ₗ[aux_sym_7328 p] aux_sym_1448 p where
  toFun f := ∑ j : Fin (T + 1), Polynomial.monomial (j : ℕ) (sumDef_95 p a b E T f j)
  map_add' f g := by simp [sumDef_95, Finset.sum_add_distrib]
  map_smul' c f := by simp [sumDef_95, Finset.smul_sum, Polynomial.smul_monomial, MvPolynomial.smul_monomial]

variable {p}

theorem coeff_eq_lem_165 {a b E T : ℕ} (f : AuxNs985 p a b E T) (j : Fin (T + 1)) :
    (auxDef_6349 p a b E T f).coeff j = sumDef_95 p a b E T f j := by
  simp only [auxDef_6349, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg fun h => hij (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem coeff_eq_zero_lem_34 {a b E T : ℕ} (f : AuxNs985 p a b E T) {j : ℕ} (hj : T < j) :
    (auxDef_6349 p a b E T f).coeff j = 0 := by
  simp only [auxDef_6349, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)

theorem aux_lem_11916 {a b E T : ℕ} (f : AuxNs985 p a b E T) : coeffDef_16 p a b E (auxDef_6349 p a b E T f) := by
  intro j
  by_cases h_step_23378 : j < T + 1
  · have hc : (auxDef_6349 p a b E T f).coeff j = sumDef_95 p a b E T f ⟨j, h_step_23378⟩ := coeff_eq_lem_165 f ⟨j, h_step_23378⟩
    rw [hc]
    constructor
    · refine sum_mem_of_mvpoly_finset_lem_13 _ _ fun q _ => isWeightedHomogeneous_monomial _ _ _ ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold aux_sym_450 at hq
      split_ifs at hq with hE
      · rw [Finset.mem_filter] at hq
        rw [finsupp_eq_lem_31, ← hq.2]
        simp [aux_sym_10904, mul_comm]
      · simp at hq
    · intro hE
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases q with ⟨x, hq⟩
      dsimp only [Fin.val_mk] at hq
      unfold aux_sym_450 at hq
      rw [if_neg (by omega)] at hq
      simp at hq
  · rw [coeff_eq_zero_lem_34 f (by omega)]
    exact ⟨of_mvpoly_lem_63 rfl _, fun _ => rfl⟩

theorem poly_le_lem_148 {a b E T : ℕ} (f : AuxNs985 p a b E T) : (auxDef_6349 p a b E T f).natDegree ≤ T :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hj => coeff_eq_zero_lem_34 f (by exact_mod_cast hj)

theorem aux_ne_zero_lem_767 {a b E T : ℕ} {f : AuxNs985 p a b E T} (hf : f ≠ 0) : auxDef_6349 p a b E T f ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hj
  intro h0
  apply hq
  have hc := congrArg (fun P : aux_sym_1448 p => (P.coeff j).coeff (aux_sym_10904 q.1)) h0
  simp only [coeff_eq_lem_165, Polynomial.coeff_zero, MvPolynomial.coeff_zero, sumDef_95, coeff_sum,
    coeff_monomial] at hc
  rw [Finset.sum_eq_single q] at hc
  · simpa using hc
  · intro q' _ hq'
    rw [if_neg fun he => hq' (Subtype.ext (aux_injective_lem_124 he))]
  · intro h
    exact absurd (Finset.mem_univ q) h

theorem finrank_finset_le_lem_3 (a b E T : ℕ) : Module.finrank (aux_sym_7328 p) (AuxNs985 p a b E T) =
    ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then aux_sym_3053 a b (E - p * (a + b) * j) else 0) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun j => (aux_sym_450 p a b E j).card) (T + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold aux_sym_450 aux_sym_3053
  split_ifs <;> simp

theorem aux_lem_1871 {a b E T aux_sym_4892 j : ℕ} {u v : aux_sym_7579 p} {Q : aux_sym_1448 p} (hQ : coeffDef_16 p a b E Q)
    (hu : u.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) aux_sym_4892)
    (aux_sym_6589 : v.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (aux_sym_4892 + p * (a + b))) (hj : j ≤ T) :
    (polyFinsetCoeffDef_12 T u v Q j).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (E + T * aux_sym_4892 - j * (aux_sym_4892 + p * (a + b))) := by
  unfold polyFinsetCoeffDef_12
  refine sum_mem_of_mvpoly_finset_lem_13 _ _ fun i hi => ?_
  have h_step_53039 : i ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  by_cases hji : j ≤ i
  swap
  · exact of_mvpoly_lem_63 (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp) _
  by_cases hE : p * (a + b) * i ≤ E
  swap
  · exact of_mvpoly_lem_63 (by rw [(hQ i).2 (by omega)]; simp) _
  have hc : ((i.choose j : ℕ) : aux_sym_7579 p).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) 0 := by
    rw [← map_natCast (C : aux_sym_7328 p →+* aux_sym_7579 p)]
    exact isWeightedHomogeneous_C _ _
  refine of_mvpoly_lem_162 ((((hQ i).1.mul (hu.pow (T - i))).mul hc).mul
    ((of_mvpoly_lem_328 aux_sym_6589).pow (i - j))) ?_
  simp only [smul_eq_mul, add_zero]
  have h1 : j * aux_sym_4892 ≤ T * aux_sym_4892 := Nat.mul_le_mul_right aux_sym_4892 hj
  have h2 : p * (a + b) * j ≤ p * (a + b) * i := Nat.mul_le_mul_left _ hji
  have h3 : j * (aux_sym_4892 + p * (a + b)) ≤ E + T * aux_sym_4892 := by nlinarith
  zify [hE, h_step_53039, hji, h3]
  ring

end h_step_30626

theorem ne_zero_of_finrank_linear_map_lem_2 {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (F : V →ₗ[k] W)
    (h : Module.finrank k W < Module.finrank k V) : ∃ x, x ≠ 0 ∧ F x = 0 := by
  have h1 := F.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range F).finrank_le
  have hk : 0 < Module.finrank k (LinearMap.ker F) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hk
  exact ⟨x, fun h0 => hx ((Submodule.coe_eq_zero).1 h0), LinearMap.mem_ker.1 x.2⟩

theorem aux_lem_23874 (h_step_15672 : linearMapPrimeCoprimeDef) (h_step_42293 : polyPrimeFinsetDef_3) (h_step_45847 : polyPrimeFinsetDef_8) : mvpolyPolyZmodDef_4 := by
  intro p _ a b δ E T n l m Φ ha hb hab hdvd _ hΦ aux_sym_8036 hrel h_step_49023 h_step_40890
  have hh : (mvpolyDef_159 p Φ).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) δ := of_mvpoly_ring_hom_lem_24 _ hΦ
  have hlt : Module.finrank (aux_sym_7328 p) ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → aux_sym_7328 p) <
      Module.finrank (aux_sym_7328 p) (AuxNs985 p a b E T) := by
    rw [finrank_finset_le_lem_3, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => p * (n - j) * (δ / (a * b))) (T + 1)]
    exact h_step_40890
  by_cases hu : IsUnit (mvpolyDef_159 p Φ)
  · obtain ⟨f, hf, -⟩ := ne_zero_of_finrank_linear_map_lem_2
      (0 : AuxNs985 p a b E T →ₗ[aux_sym_7328 p] ((j : Fin (T + 1)) → Fin (p * (n - j) * (δ / (a * b))) → aux_sym_7328 p)) hlt
    exact ⟨auxDef_6349 p a b E T f, aux_ne_zero_lem_767 hf, aux_lem_11916 f, poly_le_lem_148 f,
      0, 0, 0, fun _ => 0, of_mvpoly_lem_63 rfl 0, isRelPrime_zero_left.2 hu,
      fun _ => dvd_zero _, by simp⟩
  have hδ : δ ≠ 0 := fun h0 => hu (aux_lem_11061 p ha hb (h0 ▸ hh) aux_sym_8036)
  have hab' : a * b ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ) hdvd
  have h_step_48822 : a ≤ δ := le_trans (Nat.le_mul_of_pos_right a hb) hab'
  have h_step_896 : b ≤ δ := le_trans (Nat.le_mul_of_pos_left b ha) hab'
  obtain ⟨g, hg, aux_sym_6589⟩ := alg_hom_zmod_exists_of_mvpoly_lem p l m hΦ h_step_48822 h_step_896 h_step_49023
  rw [poly_alg_hom_eq_of_mvpoly_lem_2]
  have h_step_2567 : (AuxNs4987 p l m Φ ^ p).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (p * g) := by
    simpa using hg.pow p
  have h_step_49645 : IsRelPrime (AuxNs4987 p l m Φ ^ p) (mvpolyDef_159 p Φ) := hrel.pow_left
  generalize AuxNs4987 p l m Φ ^ p = u at h_step_2567 h_step_49645 ⊢
  generalize (C (algebraMap (ZMod p) (aux_sym_7328 p) l) * (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Φ) -
    C (algebraMap (ZMod p) (aux_sym_7328 p) m) * (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Φ)) = v at aux_sym_6589 ⊢
  choose L hL using fun j : Fin (T + 1) => h_step_15672 p a b δ (p * (n - j))
    (E + T * (p * g) - j * (p * g + p * (a + b))) (mvpolyDef_159 p Φ) ha hb hab hdvd aux_sym_8036 hh
  let F := LinearMap.pi fun j : Fin (T + 1) => (L j).comp
    (((polyLinearMapRingHomDef_2 T u v j).restrictScalars (aux_sym_7328 p)).comp (auxDef_6349 p a b E T))
  obtain ⟨f, hf, hF⟩ := ne_zero_of_finrank_linear_map_lem_2 F hlt
  refine ⟨auxDef_6349 p a b E T f, aux_ne_zero_lem_767 hf, aux_lem_11916 f, poly_le_lem_148 f,
    u ^ T, T * (p * g), T, fun j => polyFinsetCoeffDef_12 T u v (auxDef_6349 p a b E T f) j,
    by simpa using h_step_2567.pow T, h_step_49645.pow_left, fun j => ?_,
    poly_finset_eq_lem_12 u v (poly_le_lem_148 f)⟩
  beta_reduce
  by_cases h_step_23378 : j ≤ T
  · have hz := congrFun hF ⟨j, by omega⟩
    have := hL ⟨j, by omega⟩ _ (aux_lem_1871 (aux_lem_11916 f) h_step_2567 aux_sym_6589 h_step_23378) hz
    rw [← mul_tsub]
    exact this
  · rw [eq_zero_of_poly_lem_35 (by omega)]
    exact dvd_zero _

end aux_sym_5167.AuxNs191.aux_sym_9507
