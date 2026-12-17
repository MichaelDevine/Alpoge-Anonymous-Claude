import Mathlib
import Proofs.NumberField.NumberFieldDerivationMvpoly12
import Proofs.Derivation.DerivationMvpolyPowerSeriesEq2
import Proofs.Derivation.DerivationMvpolyFinset5
import Proofs.MvPolynomial.MvpolyAlgHomFinsetMem
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M

namespace DerivationMvpolyNs31

open MvPolynomial aux_sym_8266 aux_sym_8266.E

section AuxNs6552

variable {σ τ R : Type*} [CommRing R]

theorem aux_le_lem_4379 {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f p)

theorem mvpoly_le_lem_20 (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow (g i) (s i)).trans
    (Nat.mul_le_mul_left _ (hg i))) ?_
  simp only [mul_one]
  exact le_totalDegree hs

theorem aux_lem_22624 {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a + b).totalDegree ≤ max p q :=
  (totalDegree_add a b).trans (max_le_max ha hb)

theorem aux_lem_7426 {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a - b).totalDegree ≤ max p q :=
  (totalDegree_sub a b).trans (max_le_max ha hb)

theorem aux_lem_23233 {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem aux_lem_22092 {a : MvPolynomial σ R} {p : ℕ} (ha : a.totalDegree ≤ p) : (-a).totalDegree ≤ p := by
  rw [totalDegree_neg]; exact ha

theorem aux_lem_21514 {a : MvPolynomial σ R} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem aux_decl_278 (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  classical
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem mvpoly_le_lem_191 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem mvpoly_le_lem_300 : (1 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem aux_lem_8307 : (0 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_zero]

end AuxNs6552

theorem mvpoly_le_lem_246 (i : Fin 5) : (e ℤ (X i)).totalDegree ≤ 2 := by
  rw [DerivationMvpolyNs13.aux_sym_5869]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact aux_lem_8307.trans (by norm_num)
  · exact aux_lem_8307.trans (by norm_num)
  · exact (aux_lem_7426 (aux_lem_21514 2 (aux_decl_278 _)) (aux_decl_278 _)).trans (by norm_num)
  · exact (aux_lem_23233 (mvpoly_le_lem_191 _) (aux_lem_7426 (aux_lem_23233 (aux_decl_278 _) (aux_decl_278 _)) (aux_decl_278 _))).trans (by norm_num)
  · exact (aux_lem_23233 (mvpoly_le_lem_191 _) (aux_lem_7426 (aux_lem_23233 (aux_decl_278 _) (aux_decl_278 _)) (aux_lem_21514 2 (aux_decl_278 _)))).trans (by norm_num)

theorem mvpoly_le_lem_235 (i : Fin 5) : (h ℤ (X i)).totalDegree ≤ 2 := by
  rw [DerivationMvpolyNs13.aux_sym_10169]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact aux_lem_8307.trans (by norm_num)
  · exact aux_lem_8307.trans (by norm_num)
  · exact (aux_lem_23233 (mvpoly_le_lem_191 _) (aux_decl_278 _)).trans (by norm_num)
  · exact (aux_lem_23233 (mvpoly_le_lem_191 _) (aux_decl_278 _)).trans (by norm_num)
  · exact (aux_lem_23233 (mvpoly_le_lem_191 _) (aux_decl_278 _)).trans (by norm_num)

theorem mvpoly_le_lem_189 (i : Fin 5) : (aux_sym_5926 ℤ (X i)).totalDegree ≤ 2 := by
  rw [DerivationMvpolyNs13.aux_sym_5288]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact aux_lem_8307.trans (by norm_num)
  · exact aux_lem_8307.trans (by norm_num)
  · exact mvpoly_le_lem_300.trans (by norm_num)
  · exact aux_lem_8307.trans (by norm_num)
  · exact aux_lem_8307.trans (by norm_num)

theorem mvpoly_le_lem_132 (m i : Fin 3) : (matrixDef_156 ℤ m i).totalDegree ≤ 2 := by
  simp only [matrixDef_156, Matrix.of_apply]
  fin_cases m
  · exact mvpoly_le_lem_246 _
  · exact mvpoly_le_lem_235 _
  · exact mvpoly_le_lem_189 _

theorem mvpoly_matrix_le_lem_4 {σ R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)) (c : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ c) (m i : Fin 3) : (M.adjugate m i).totalDegree ≤ c + c := by
  rw [Matrix.adjugate_fin_three]
  fin_cases m <;> fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (aux_lem_7426 (aux_lem_23233 (h _ _) (h _ _)) (aux_lem_23233 (h _ _) (h _ _))).trans (max_self _).le
  · exact (aux_lem_22624 (aux_lem_22092 (aux_lem_23233 (h _ _) (h _ _))) (aux_lem_23233 (h _ _) (h _ _))).trans (max_self _).le
  · exact (aux_lem_7426 (aux_lem_23233 (h _ _) (h _ _)) (aux_lem_23233 (h _ _) (h _ _))).trans (max_self _).le
  · exact (aux_lem_22624 (aux_lem_22092 (aux_lem_23233 (h _ _) (h _ _))) (aux_lem_23233 (h _ _) (h _ _))).trans (max_self _).le
  · exact (aux_lem_7426 (aux_lem_23233 (h _ _) (h _ _)) (aux_lem_23233 (h _ _) (h _ _))).trans (max_self _).le
  · exact (aux_lem_22624 (aux_lem_22092 (aux_lem_23233 (h _ _) (h _ _))) (aux_lem_23233 (h _ _) (h _ _))).trans (max_self _).le
  · exact (aux_lem_7426 (aux_lem_23233 (h _ _) (h _ _)) (aux_lem_23233 (h _ _) (h _ _))).trans (max_self _).le
  · exact (aux_lem_22624 (aux_lem_22092 (aux_lem_23233 (h _ _) (h _ _))) (aux_lem_23233 (h _ _) (h _ _))).trans (max_self _).le
  · exact (aux_lem_7426 (aux_lem_23233 (h _ _) (h _ _)) (aux_lem_23233 (h _ _) (h _ _))).trans (max_self _).le

theorem aux_le_lem_9591 (m i : Fin 3) : ((matrixDef_156 ℤ).adjugate m i).totalDegree ≤ 4 :=
  mvpoly_matrix_le_lem_4 (matrixDef_156 ℤ) 2 mvpoly_le_lem_132 m i

theorem mvpoly_le_lem_130 (i : Fin 5) : (D ℤ (X i : auxDef_8039 ℤ)).totalDegree ≤ 3 :=
  (aux_sym_8266.G.DerivationMvpolyNs34.mvpoly_le_lem_2 (X i)).trans (by have := aux_decl_278 (R := ℤ) i; omega)

theorem mvpoly_le_lem_306 : (AuxNs261 ℤ).totalDegree ≤ 3 :=
  (aux_lem_7426 (aux_lem_21514 3 (aux_decl_278 (R := ℤ) (3 : Fin 5))) (aux_lem_21514 2 (aux_decl_278 (R := ℤ) (4 : Fin 5)))).trans (by norm_num)

theorem aux_decl_49 {aux_sym_9700 : Type*} [Field aux_sym_9700] [CharZero aux_sym_9700] (d : Derivation ℚ aux_sym_9700 aux_sym_9700) {n : ℕ}
    (η : Fin n → aux_sym_9700) (P : MvPolynomial (Fin n) ℤ) :
    d (aeval η P) = ∑ j, aeval η (pderiv j P) * d (η j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

end DerivationMvpolyNs31

end aux_sym_8266.M

namespace aux_sym_8266.M

namespace DerivationMvpolyNs31

open MvPolynomial aux_sym_8266 aux_sym_8266.E

theorem matrix_aeval_iff_of_derivation_lem {K : Type*} [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K) (n : Fin 3 → K) :
    aux_decl_582 d y n ↔ Matrix.vecMul n ((matrixDef_156 ℤ).map (aeval y)) =
      fun i => d (y (auxDef_9338 i)) - d (y 0) * aeval y (D ℤ (X (auxDef_9338 i))) := by
  simp only [aux_decl_582, funext_iff, Matrix.vecMul, dotProduct, Matrix.map_apply, matrixDef_156, Matrix.of_apply]
  constructor
  · intro h i
    rw [h i]
    ring
  · intro h i
    linear_combination -(h i)

theorem det_eq_lem_6 (K : Type*) [Field K] (y : Fin 5 → K) :
    ((matrixDef_156 ℤ).map (aeval y)).det = 24 * aeval y (AuxNs261 ℤ) := by
  have h := RingHom.map_det (aeval y).toRingHom (matrixDef_156 ℤ)
  rw [aux_lem_16234 ℤ] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_ofNat] at h
  rw [h]
  rfl

end DerivationMvpolyNs31

open MvPolynomial aux_sym_8266 aux_sym_8266.E

theorem aux_lem_15849 : derivationAevalDef_4 := by
  intro K _ _ d y hy
  classical
  set A := (matrixDef_156 ℤ).map (aeval y) with hA
  have aux_sym_6395 : IsUnit A.det := by
    rw [hA, DerivationMvpolyNs31.det_eq_lem_6]
    exact (mul_ne_zero (by norm_num) hy).isUnit
  set r : Fin 3 → K := fun i => d (y (auxDef_9338 i)) - d (y 0) * aeval y (D ℤ (X (auxDef_9338 i))) with hr
  refine ⟨Matrix.vecMul r A⁻¹, ?_, ?_⟩
  · show aux_decl_582 d y (Matrix.vecMul r A⁻¹)
    rw [DerivationMvpolyNs31.matrix_aeval_iff_of_derivation_lem, ← hA, ← hr, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ aux_sym_6395,
      Matrix.vecMul_one]
  · intro n hn
    change aux_decl_582 d y n at hn
    rw [DerivationMvpolyNs31.matrix_aeval_iff_of_derivation_lem, ← hA, ← hr] at hn
    rw [← hn, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ aux_sym_6395, Matrix.vecMul_one]

namespace DerivationMvpolyNs31

theorem aux_sym_216 {aux_sym_9700 : Type*} [Field aux_sym_9700] [CharZero aux_sym_9700] (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (η : Fin 10 → aux_sym_9700)
    (Δ : aux_sym_9700) (hΔ : Δ ≠ 0) (G : Fin 10 → MvPolynomial (Fin 10) ℚ) (c : ℕ)
    (hG : ∀ j, (G j).totalDegree ≤ c) (h_step_21523 : ∀ j, Δ * d (η j) = aeval η (G j))
    (L : Fin 5 → MvPolynomial (Fin 10) ℤ) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (aux_sym_8433 : aeval (fun i => aeval η (L i)) (AuxNs261 ℤ) ≠ 0) (n : Fin 3 → aux_sym_9700)
    (hn : aux_decl_582 d (fun i => aeval η (L i)) n) (k : Fin 3) :
    ∃ N : MvPolynomial (Fin 10) ℚ, N.totalDegree ≤ c + 8 ∧
      n k = aeval η N / (Δ * aeval (fun i => aeval η (L i)) (AuxNs261 ℤ)) := by
  classical
  set y : Fin 5 → aux_sym_9700 := fun i => aeval η (L i) with hy
  let HP : MvPolynomial (Fin 10) ℤ → MvPolynomial (Fin 10) ℚ :=
    fun P => ∑ j, map (algebraMap ℤ ℚ) (pderiv j P) * G j
  have h_step_43303 : ∀ P, aeval η (HP P) = Δ * d (aeval η P) := by
    intro P
    simp only [HP, map_sum, map_mul, aeval_map_algebraMap, aux_decl_49, Finset.mul_sum, ← h_step_21523]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h_step_37458 : ∀ P, (HP P).totalDegree ≤ P.totalDegree + c := by
    intro P
    refine totalDegree_finsetSum_le fun j _ => (aux_lem_23233 ((aux_le_lem_4379 _ _).trans ?_) (hG j))
    exact (aux_sym_8266.E.AuxNs939.aux_sym_6705 j P).trans (Nat.sub_le _ _)
  have aux_sym_398 : ∀ Q : auxDef_8039 ℤ, aeval y Q = aeval η (map (algebraMap ℤ ℚ) (bind₁ L Q)) := by
    intro Q
    rw [aeval_map_algebraMap, aeval_bind₁]
  set A := (matrixDef_156 ℤ).map (aeval y) with hA
  have aux_sym_7047 := (matrix_aeval_iff_of_derivation_lem d y n).1 hn
  rw [← hA] at aux_sym_7047
  have key : Matrix.vecMul (Matrix.vecMul n A) A.adjugate = A.det • n := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [aux_sym_7047, hA, det_eq_lem_6] at key
  have hadj : ((matrixDef_156 ℤ).map (aeval y)).adjugate = (matrixDef_156 ℤ).adjugate.map (aeval y) := by
    have := RingHom.map_adjugate (aeval y).toRingHom (matrixDef_156 ℤ)
    exact this.symm
  rw [hadj] at key
  have hk := congrFun key k
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hk
  refine ⟨C (1 / 24 : ℚ) * ∑ i : Fin 3, (HP (L (auxDef_9338 i)) - HP (L 0) *
      map (algebraMap ℤ ℚ) (bind₁ L (D ℤ (X (auxDef_9338 i))))) * map (algebraMap ℤ ℚ) (bind₁ L ((matrixDef_156 ℤ).adjugate i k)), ?_, ?_⟩
  · refine (aux_lem_23233 (totalDegree_C _).le (?_ : _ ≤ c + 8)).trans (by omega)
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (aux_lem_23233 (aux_lem_7426 (h_step_37458 _) (aux_lem_23233 (h_step_37458 _) ((aux_le_lem_4379 _ _).trans
      ((mvpoly_le_lem_20 L hL _).trans (mvpoly_le_lem_130 _))))) ((aux_le_lem_4379 _ _).trans
      ((mvpoly_le_lem_20 L hL _).trans (aux_le_lem_9591 _ _)))).trans ?_
    have h1 := hL (auxDef_9338 i)
    have h0 := hL 0
    omega
  · rw [eq_div_iff (mul_ne_zero hΔ aux_sym_8433)]
    simp only [map_mul, map_sum, map_sub, aeval_C, h_step_43303, ← aux_sym_398]
    have hsum : ∑ x : Fin 3, (Δ * d (aeval η (L (auxDef_9338 x))) - Δ * d (aeval η (L 0)) *
        aeval y (D ℤ (X (auxDef_9338 x)))) * aeval y ((matrixDef_156 ℤ).adjugate x k) =
        Δ * (24 * aeval y (AuxNs261 ℤ) * n k) := by
      rw [← hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    simp only [map_div₀, map_one, map_ofNat]
    field_simp

end DerivationMvpolyNs31

theorem aux_lem_32129 (aux_sym_10106 : aux_sym_8266.E.derivationMvpolyAevalDef_10) : derivationMvpolyDef_10 := by
  intro F _ _ x z δ ξ lam mu m aux_sym_9700 _ _ η d i hδ hS hG hu hi hD
  have h_step_4223 := hS.2.2.2.1
  have hLP := hS.2.1
  have hu' := hu
  simp only [aux_sym_10153] at hu'
  have hq := right_ne_zero_of_mul hu'
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hΔ := left_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hE := aux_sym_10106 F aux_sym_9700 z δ ξ m η d i (by omega) h_step_4223 hG hΔ hi hD
  choose G h_step_43943 h_step_23409 using hE
  have h_step_38381 : ∀ L : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, (L i).totalDegree ≤ 1) →
      (map (algebraMap ℤ ℚ) (bind₁ L (AuxNs261 ℤ))).totalDegree ≤ 3 := fun L hL =>
    (DerivationMvpolyNs31.aux_le_lem_4379 _ _).trans ((DerivationMvpolyNs31.mvpoly_le_lem_20 L hL _).trans DerivationMvpolyNs31.mvpoly_le_lem_306)
  have h_step_53271 : ∀ i : Fin 5, (lam (Fin.castAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  have h_step_30974 : ∀ i : Fin 5, (lam (Fin.natAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  refine ⟨fun n hn k => ?_, fun n hn k => ?_⟩
  · obtain ⟨N, hN, h_step_35146⟩ := DerivationMvpolyNs31.aux_sym_216 d η _ hΔ G (10 * δ) h_step_43943 h_step_23409 _ h_step_53271 hy n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.natAdd 5 i)) (AuxNs261 ℤ)), ?_, ?_⟩
    · exact (DerivationMvpolyNs31.aux_lem_23233 hN (h_step_38381 _ h_step_30974)).trans (by omega)
    · have e1 : auxDef_2285 lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : mvpolyAevalDef_71 lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [h_step_35146, pow_one, aux_sym_10153, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp
  · obtain ⟨N, hN, h_step_35146⟩ := DerivationMvpolyNs31.aux_sym_216 d η _ hΔ G (10 * δ) h_step_43943 h_step_23409 _ h_step_30974 hq n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.castAdd 5 i)) (AuxNs261 ℤ)), ?_, ?_⟩
    · exact (DerivationMvpolyNs31.aux_lem_23233 hN (h_step_38381 _ h_step_53271)).trans (by omega)
    · have e1 : auxDef_2285 lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : mvpolyAevalDef_71 lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [h_step_35146, pow_one, aux_sym_10153, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp

end aux_sym_8266.M
