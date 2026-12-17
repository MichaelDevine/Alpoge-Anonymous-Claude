import Proofs.WittVector.WittNumberFieldPlace27
import Proofs.MvPolynomial.MvpolyAlgHomPrime9
import Proofs.WittVector.WittMvpolyLocalization3

noncomputable section

namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open Fintype (card)

private lemma eq_of_witt_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    wittMvpolyRingHomDef p K x (rename f P) = wittMvpolyRingHomDef p K (x ∘ f) P := by
  simp only [wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_rename]

private lemma witt_coeff_of_mvpoly_lem_6 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (wittMvpolyRingHomDef p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [wittMvpolyRingHomDef, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X]

private lemma mvpoly_matrix_eq_of_witt_lem {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).det = rename e (aux_sym_343 ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [wittMvpolyPrimeDef_52, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, aux_sym_343, AlgHom.map_det]
  rfl

private lemma coeff_eq_lem_184 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K a).coeff 0 = X (auxDef_8925 m a) := by
  simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma coeff_eq_lem_32 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (auxDef_3207 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl

private lemma coeff_finsupp_eq_of_mvpoly_lem_19 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → aux_sym_7179 (MvPolynomial (Fin n) K) n M) (q : aux_sym_7179 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * aux_sym_10461 p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : aux_sym_6310.AuxNs5760 (aux_sym_10461 p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvpolyCoeffFinsuppDef_6 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (aux_sym_1715 p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold mvpolyCoeffFinsuppDef_6
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have aux_sym_600 : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * aux_sym_10461 p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, aux_sym_600]
  have aux_sym_8200 : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * aux_sym_10461 p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (aux_sym_10461 p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have aux_sym_5406 : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (aux_sym_10461 p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (aux_sym_10461 p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [aux_sym_8200, ← aux_sym_5406]
  ring

section Degrees
variable {σ τ K : Type} [Field K]

private lemma mvpoly_coeff_le_lem_30 {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))

private lemma mvpoly_coeff_le_lem_37 {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mvpoly_coeff_le_lem_30 ih hP c

private lemma mvpoly_coeff_le_of_finset_lem {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mvpoly_coeff_le_lem_30 (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c

end Degrees

private lemma aux_sym_6705 {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma mvpoly_le_of_ring_hom_lem_2 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma mvpoly_det_le_of_matrix_lem_9 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have aux_sym_8200 : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma of_mvpoly_lem_210 {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : AuxNs5760 w N P) (k : ℕ) : AuxNs5760 w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using AuxNs5760.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

private lemma finsupp_sum_eq_lem_13 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (aux_sym_10461 p) b = ∑ v ∈ b.support, b v * aux_sym_10461 p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

private def mvpolyFinsuppProdDef (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → aux_sym_7179 (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    aux_sym_7179 (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (aux_sym_1715 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (aux_sym_10461 p) b)) * ∏ v ∈ b.support, η v ^ b v

private lemma coeff_sum_eq_of_mvpoly_lem_21 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → aux_sym_7179 (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : aux_sym_7179 (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    mvpolyCoeffFinsuppDef_6 p K D w Δ η q = ∑ b ∈ T, q.coeff b • mvpolyFinsuppProdDef p K D w Δ η b := by
  unfold mvpolyCoeffFinsuppDef_6
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mvpolyFinsuppProdDef, smul_eq_C_mul, map_mul, mul_assoc]

private lemma mvpoly_coeff_le_of_finsupp_lem (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → aux_sym_7179 (MvPolynomial (Fin n) K) n m)
    (q : aux_sym_7179 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤ d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * aux_sym_10461 p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (aux_sym_10461 p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((mvpolyCoeffFinsuppDef_6 p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_21 p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [mvpolyFinsuppProdDef, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (mvpoly_coeff_le_of_finset_lem _ _ (fun v => b v * (B * aux_sym_10461 p v))
      (fun v _ c' => mvpoly_coeff_le_lem_37 (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * aux_sym_10461 p v) = B * Finsupp.weight (aux_sym_10461 p) b := by
          rw [finsupp_sum_eq_lem_13, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)

private lemma of_mvpoly_finsupp_lem (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → aux_sym_7179 (MvPolynomial (Fin n) K) n m)
    (q : aux_sym_7179 (MvPolynomial (Fin n) K) n m) (hη : ∀ v, AuxNs5760 (aux_sym_10461 p) (aux_sym_10461 p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (aux_sym_10461 p) b ≤ N) :
    AuxNs5760 (aux_sym_10461 p) N (mvpolyCoeffFinsuppDef_6 p K D w Δ η q) := by
  unfold mvpolyCoeffFinsuppDef_6
  refine AuxNs5760.aux_sym_39 fun b hb => ?_
  refine ((AuxNs5760.C 0 _).mul (AuxNs5760.aux_decl_100 fun v _ => of_mvpoly_lem_210 (hη v) (b v))).mono ?_
  rw [zero_add, ← finsupp_sum_eq_lem_13]
  exact hwt b hb

private lemma finsupp_sum_eq_lem_26 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (aux_sym_1715 p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [aux_sym_1715, hi']]
  simp [aux_sym_1715]

private lemma finsupp_sum_le_lem_6 {p n M : ℕ} (b : Fin n × Fin M →₀ ℕ) :
    ∑ i, Finsupp.weight (aux_sym_1715 p i) b ≤ Finsupp.weight (aux_sym_10461 p) b := by
  classical
  simp only [finsupp_sum_eq_lem_26]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [aux_sym_10461, smul_eq_mul]
  calc b (i, j) * p ^ ((j : ℕ) + 1) = b (i, j) * (1 * p ^ ((j : ℕ) + 1)) := by ring
    _ ≤ b (i, j) * (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

section h_step_3334

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma aux_mem_lem_966 {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private lemma aux_mem_lem_886 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_52 p dep K ω γ) :
    Q ∈ submoduleDef_52 p dep K ω γ' :=
  aux_iff_lem_1923.2 fun a ha => h.trans (aux_iff_lem_1923.1 hQ a ha)

private lemma aux_eq_zero_lem_345 {r : K} {a : aux_sym_87 dep} (ha : a ∈ (C r : AuxStruct4 K dep).support) :
    a = 0 := by
  classical
  rw [support_C] at ha
  split_ifs at ha <;> simp_all

private lemma aux_mem_lem_2473 (r : K) : (C r : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 :=
  aux_sym_6919.2 fun _ ha => by rw [aux_eq_zero_lem_345 ha, aux_sym_377, map_zero]

private lemma prod_mem_lem {α : Type} (s : Finset α) (f : α → AuxStruct4 K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDef_45 p dep K ω (γ i) ∧ f i ∈ submoduleDef_52 p dep K ω (γ i)) :
    ∏ i ∈ s, f i ∈ submoduleDef_45 p dep K ω (∑ i ∈ s, γ i) ∧ ∏ i ∈ s, f i ∈ submoduleDef_52 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact ⟨aux_mem_lem_2473 1, aux_iff_lem_1923.2 fun _ ha => by rw [aux_eq_zero_lem_345 ha, aux_sym_377, map_zero]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨aux_sym_3570 (h i (by simp)).1 h1, aux_mem_lem_766 (h i (by simp)).2 h2⟩

private lemma aux_mem_lem_1106 (v : aux_sym_384 dep) (c : ℕ) :
    (X v ^ c : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω (c * (ω v.1.1 * aux_sym_3308 p v)) ∧
      (X v ^ c : AuxStruct4 K dep) ∈ submoduleDef_52 p dep K ω (c * (ω v.1.1 * aux_sym_3308 p v)) := by
  classical
  have h : ∀ a ∈ (X v ^ c : AuxStruct4 K dep).support, aux_sym_377 p ω a = c * (ω v.1.1 * aux_sym_3308 p v) := by
    intro a ha
    rw [X_pow_eq_monomial, support_monomial] at ha
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
    subst ha
    simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index]
  exact ⟨aux_sym_6919.2 fun a ha => (h a ha).le, aux_iff_lem_1923.2 fun a ha => (h a ha).ge⟩

end h_step_3334

private lemma eq_of_prime_lem_119 {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) (j : Fin M) :
    aux_sym_3308 p (auxDef_3207 M (a, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / (p : ℝ) ^ M := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']

private lemma aux_eq_lem_15216 {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) :
    aux_sym_3308 p (auxDef_8925 M a) = 1 / (p : ℝ) ^ M := by
  change (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [zero_add, pow_one, pow_succ, div_mul_cancel_right₀ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero), one_div]

private lemma sum_prod_mem_of_prime_lem {p : ℕ} [Fact p.Prime] {K τ α : Type} [Field K] [Fintype α]
    (M : ℕ) (t : α → τ) (c : α → Fin M → ℕ) :
    (∏ a, ∏ j : Fin M, X (auxDef_3207 M (t a, j)) ^ c a j : AuxStruct4 K (fun _ : τ => M + 1)) ∈
        submoduleDef_45 p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) ∧
      (∏ a, ∏ j : Fin M, X (auxDef_3207 M (t a, j)) ^ c a j : AuxStruct4 K (fun _ : τ => M + 1)) ∈
        submoduleDef_52 p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) := by
  have hγ : (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) =
      ∑ a, ∑ j : Fin M, (c a j : ℝ) * ((1 : τ → ℝ) (auxDef_3207 M (t a, j)).1.1 *
      aux_sym_3308 p (auxDef_3207 M (t a, j))) := by
    simp only [Pi.one_apply, one_mul, eq_of_prime_lem_119]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hγ]
  exact prod_mem_lem _ _ _ fun a _ => prod_mem_lem _ _ _ fun j _ => aux_mem_lem_1106 _ _

private lemma mvpoly_mem_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {K τ : Type} [Field K] {n : ℕ}
    (M : ℕ) (φ : Fin n → τ) (c : MvPolynomial (Fin n) K) :
    rename (fun i => auxDef_8925 M (φ i)) c ∈
      submoduleDef_45 p (fun _ : τ => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  rw [show rename (fun i => auxDef_8925 M (φ i)) c = ∑ a ∈ c.support,
      rename (fun i => auxDef_8925 M (φ i)) (monomial a (c.coeff a)) by
    rw [← map_sum, ← c.as_sum]]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [rename_monomial, monomial_eq]
  refine aux_mem_lem_966 ?_ (aux_sym_3570 (aux_mem_lem_2473 _) (prod_mem_lem
    (a.mapDomain fun i => auxDef_8925 M (φ i)).support _ _ fun v _ => aux_mem_lem_1106 v _).1)
  rw [zero_add]
  change ∑ v ∈ (a.mapDomain fun i => auxDef_8925 M (φ i)).support,
      ((a.mapDomain fun i => auxDef_8925 M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * aux_sym_3308 p v) ≤ _
  have hsum : ∑ v ∈ (a.mapDomain fun i => auxDef_8925 M (φ i)).support,
      ((a.mapDomain fun i => auxDef_8925 M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * aux_sym_3308 p v) =
      (a.mapDomain fun i => auxDef_8925 M (φ i)).sum
        (fun v e => (e : ℝ) * ((1 : τ → ℝ) v.1.1 * aux_sym_3308 p v)) := rfl
  rw [hsum, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  simp only [Pi.one_apply, one_mul, aux_eq_lem_15216]
  rw [Finsupp.sum, ← Finset.sum_mul, ← div_eq_mul_one_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have h2 := le_totalDegree ha
  rw [Finsupp.sum] at h2
  exact_mod_cast h2

private lemma aux_le_lem_1775 {n g l δ : ℕ} (hg : n ≤ g) (P : ℕ) :
    n * P + (n * ((l + 10 * g + 10) * P) + 2 * (g * 2 ^ l * (l + 10 * g + 10) * P) * (n * 2 ^ δ) +
      4 * (n + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10) * P)) +
      g * 2 ^ l * (l + 10 * g + 10) * P ≤
    10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) * P := by
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set A := 2 ^ δ with hA
  have hm : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hD1 : 1 ≤ D := by omega
  have a1 : n + n * D ≤ 2 * W := by
    calc n + n * D = n * (1 + D) := by ring
      _ ≤ g * (2 * D) := Nat.mul_le_mul hg (by omega)
      _ = 2 * (g * 1 * D) := by ring
      _ ≤ 2 * W := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : 2 * W * (n * A) ≤ 2 * W * ((g + 1) * (A + 1)) := Nat.mul_le_mul_left _ hB
  have a3 : 4 * (n + 1) * (A + 1) * W ≤ 4 * (g + 1) * (A + 1) * W := by gcongr
  have hB1 : 1 ≤ (g + 1) * (A + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_6438 : W ≤ (g + 1) * (A + 1) * W := Nat.le_mul_of_pos_left _ hB1
  have inner : n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W ≤
      10 * (g + 1) * (A + 1) * W := by nlinarith
  calc n * P + (n * (D * P) + 2 * (W * P) * (n * A) + 4 * (n + 1) * (A + 1) * (W * P)) + W * P
        = (n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W) * P := by ring
    _ ≤ 10 * (g + 1) * (A + 1) * W * P := Nat.mul_le_mul_right _ inner

private lemma card_eval_mem_of_mvpoly_lem {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K]
    [Finite σ] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : aux_sym_3628 p ν (AuxNs536 K (M + 1) (σ ⊕ ν)))
    (f : MvPolynomial (Fin n) K →+* AuxNs536 K (M + 1) (σ ⊕ ν))
    (hf : ∀ c, f c ∈ submoduleDef_45 p (fun _ : σ ⊕ ν => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M))
    (g : Fin n × Fin M → AuxNs536 K (M + 1) (σ ⊕ ν))
    (hgν : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1))
    (h_step_27942 : ∀ s (j : Fin M), g (e (.inl s), j) = X (auxDef_3207 M (.inl s, j)))
    (L V k : ℕ) (b : Fin n × Fin M →₀ ℕ) (c : MvPolynomial (Fin n) K)
    (hL : ∀ i, L * p ^ M ≤ Finsupp.weight (aux_sym_1715 p i) b)
    (hV : ∑ i, Finsupp.weight (aux_sym_1715 p i) b ≤ V * p ^ M) (h_step_43665 : V ≤ k)
    (h_step_54076 : c.totalDegree + V * p ^ M ≤ k * p ^ M) :
    eval₂ f g (monomial b c) ∈ aux_sym_8070 p K (M + 1) ((card ν * L : ℕ) : ℝ) k R *
      submoduleDef_45 p (fun _ : σ ⊕ ν => M + 1) K 1 k := by
  classical
  have := Fintype.ofFinite σ
  have hP : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  have hsplit : ∑ i, Finsupp.weight (aux_sym_1715 p i) b =
      ∑ s : σ, Finsupp.weight (aux_sym_1715 p (e (.inl s))) b +
        ∑ k' : ν, Finsupp.weight (aux_sym_1715 p (e (.inr k'))) b := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have h_step_39072 : ∑ s : σ, ∑ j : Fin M, b (e (.inl s), j) * p ^ ((j : ℕ) + 1) =
      ∑ s : σ, Finsupp.weight (aux_sym_1715 p (e (.inl s))) b := by simp only [finsupp_sum_eq_lem_26]
  have h_step_44530 : ∑ k' : ν, ∑ j : Fin M, b (e (.inr k'), j) * p ^ ((j : ℕ) + 1) =
      ∑ k' : ν, Finsupp.weight (aux_sym_1715 p (e (.inr k'))) b := by simp only [finsupp_sum_eq_lem_26]
  have h_step_50612 : card ν * L * p ^ M ≤ ∑ k' : ν, Finsupp.weight (aux_sym_1715 p (e (.inr k'))) b := by
    calc card ν * L * p ^ M = ∑ h_step_42205 : ν, L * p ^ M := by simp [Finset.card_univ]; ring
      _ ≤ _ := Finset.sum_le_sum fun k' _ => hL _
  obtain ⟨h_step_54919, h_step_39407⟩ := sum_prod_mem_of_prime_lem (p := p) (K := K) (τ := ν) M (fun k' => k')
    (fun k' j => b (e (.inr k'), j))
  obtain ⟨h_step_2280, -⟩ := sum_prod_mem_of_prime_lem (p := p) (K := K) (τ := σ ⊕ ν) M Sum.inl
    (fun s j => b (e (.inl s), j))
  rw [h_step_44530] at h_step_54919 h_step_39407
  rw [h_step_39072] at h_step_2280
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
    ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)), Fintype.prod_sum_type]
  simp only [hgν, h_step_27942]
  have aux_sym_398 : ∏ k' : ν, ∏ j : Fin M, ((R k').coeff ((j : ℕ) + 1)) ^ b (e (.inr k'), j) =
      ev K (fun _ : ν => M + 1) R
        (∏ k' : ν, ∏ j : Fin M, X (auxDef_3207 M (k', j)) ^ b (e (.inr k'), j)) := by
    simp only [map_prod, map_pow, aux_sym_4249.AuxNs4096.aux_sym_9450.aux_lem_23598]
    rfl
  rw [aux_sym_398, show ∀ x y z : AuxNs536 K (M + 1) (σ ⊕ ν), x * (y * z) = z * (x * y) from
    fun x y z => by ring]
  refine Submodule.mul_mem_mul ⟨_, Submodule.mem_inf.2 ⟨aux_mem_lem_886 ?_ h_step_39407, aux_mem_lem_966 ?_ h_step_54919⟩,
    rfl⟩ (aux_mem_lem_966 ?_ (aux_sym_3570 (hf c) h_step_2280))
  · rw [le_div_iff₀ hP]
    exact_mod_cast h_step_50612
  · rw [div_le_iff₀ hP]
    exact_mod_cast (show _ ≤ k * p ^ M by
      have := Nat.mul_le_mul_right (p ^ M) h_step_43665
      omega)
  · rw [← add_div, div_le_iff₀ hP]
    exact_mod_cast (show c.totalDegree + _ ≤ k * p ^ M by omega)

theorem card_of_witt_mvpoly_lem (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K]
    [Fintype σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ)
    (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
    (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      aux_sym_7179 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : aux_sym_3628 p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
      (wittMvpolyRingHomDef p K x (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).det).coeff 0 ^
          (2 * aux_sym_10461 p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (wittMvpolyRingHomDef p K x (wittMvpolyPrimeDef_52 e ρ v'.1)).coeff (v'.2 + 1)) (η v))
    (h_step_20871 : ∀ v, AuxNs5760 (aux_sym_10461 p) (aux_sym_10461 p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * aux_sym_10461 p v)
    (hg : card (σ ⊕ ν) ≤ g) (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ)
    (q : aux_sym_7179 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hq : ∀ b, q.coeff b ∈ mvpolySubmoduleDef_2 p K (card (σ ⊕ ν)) (2 ^ l))
    (hw : AuxNs5760 (aux_sym_10461 p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q)
    (h_step_17180 : ∀ b, (∃ i, Finsupp.weight (aux_sym_1715 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
      (mvpolyCoeffFinsuppDef_6 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
        (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)) η q).coeff b = 0) :
    wittMvpolyCoeffDef_2 p (2 ^ l) ρ (card ν * (l - y - 4))
      (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)))
      (mvpolyCoeffFinsuppDef_2 p K e (2 ^ l) (l + 10 * g + 10) q) := by
  classical
  set U := aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790 p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : aux_sym_3628 p (Fin (card (σ ⊕ ν))) (AuxNs536 K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (wittMvpolyRingHomDef p K x (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).det).coeff 0 =
      (wittMvpolyRingHomDef p K U (aux_sym_343 ρ)).coeff 0 := by
    rw [mvpoly_matrix_eq_of_witt_lem, eq_of_witt_mvpoly_lem_2, hxe]
  have h_step_46560 : aeval (fun l => (x l).coeff 0) (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)) =
      (wittMvpolyRingHomDef p K x (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef_52 e ρ i)).det).coeff 0 :=
    witt_coeff_of_mvpoly_lem_6 x _
  have hlift : (wittMvpolyRingHomDef p K U (aux_sym_343 ρ)).coeff 0 ^
        (2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)) *
        mvpolyCoeffFinsuppDef_2 p K e (2 ^ l) (l + 10 * g + 10) q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (wittMvpolyRingHomDef p K x (wittMvpolyPrimeDef_52 e ρ v'.1)).coeff (v'.2 + 1))
        (mvpolyCoeffFinsuppDef_6 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
          (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)) η q) := by
    generalize g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l = w at hw ⊢
    generalize l + 10 * g + 10 = D
    rw [coeff_finsupp_eq_of_mvpoly_lem_19 _ _ _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [h_step_46560]; exact hη _ x v) hw, h_step_46560, hΔ]
    refine congrArg (fun t => _ * t) ?_
    unfold mvpolyCoeffFinsuppDef_2
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_step_55918 : (aeval fun i => (X (auxDef_8925 (2 ^ l) (e.symm i)) :
        AuxNs536 K (2 ^ l + 1) (σ ⊕ ν))) = rename fun i => auxDef_8925 (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp
    simp only [hx, hU, coeff_eq_lem_184, coeff_eq_lem_32, h_step_55918]
  set R := mvpolyCoeffFinsuppDef_6 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
    (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)) η q with hR
  have hf : ∀ i, (wittMvpolyPrimeDef_52 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold wittMvpolyPrimeDef_52
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have aux_sym_5952 : (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef_52 e ρ)).totalDegree ≤
      card (σ ⊕ ν) * 2 ^ δ := by
    unfold wittMvpolyMatrixDef_5
    refine (mvpoly_le_of_ring_hom_lem_2 _ _).trans (mvpoly_det_le_of_matrix_lem_9 _ _ fun i j => ?_)
    exact (aux_sym_6705 _ _).trans (hf i)
  have h_step_32603 : ∀ b, (q.coeff b).totalDegree ≤ card (σ ⊕ ν) * p ^ 2 ^ l := by
    intro b
    have hmem := (mem_restrictSupport_iff K).1 (hq b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => p ^ 2 ^ l) fun i _ => hmem ha i).trans (by simp)
  have h_step_38055 : AuxNs5760 (aux_sym_10461 p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) R :=
    of_mvpoly_finsupp_lem p K _ _ _ _ η q (fun v => (h_step_20871 v).1) (fun b hb => hw b hb)
  have hfl : ∀ c : MvPolynomial (Fin (card (σ ⊕ ν))) K,
      (aeval fun l => (x l).coeff 0).toRingHom c ∈
        submoduleDef_45 p (fun _ : σ ⊕ ν => 2 ^ l + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ 2 ^ l) := by
    intro c
    have h_step_55918 : (aeval fun i => (x i).coeff 0 :
        MvPolynomial (Fin (card (σ ⊕ ν))) K →ₐ[K] AuxNs536 K (2 ^ l + 1) (σ ⊕ ν)) =
        rename fun i => auxDef_8925 (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp [hx, hU, coeff_eq_lem_184]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h_step_55918]
    exact mvpoly_mem_of_prime_lem_2 (2 ^ l) e.symm c
  have hk : 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) := by
    have h1 : 1 ≤ (g + 1) * (2 ^ δ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        10 * ((g + 1) * (2 ^ δ + 1)) * (g * 2 ^ l * (l + 10 * g + 10)) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = _ := by ring
  refine ⟨2 * (g * 2 ^ l * (l + 10 * g + 10)), hk, ?_⟩
  rw [show 2 * (g * 2 ^ l * (l + 10 * g + 10)) * p ^ 2 ^ l =
    2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) by ring, hlift]
  rw [show R = ∑ b ∈ R.support, monomial b (R.coeff b) from R.as_sum, eval₂_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  have aux_sym_3246 : ¬ ∃ i, Finsupp.weight (aux_sym_1715 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
    fun h => (mem_support_iff.1 hb) (h_step_17180 b h)
  simp only [not_exists, not_lt] at aux_sym_3246
  have h1 := mvpoly_coeff_le_of_finsupp_lem p K (l + 10 * g + 10)
    (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) (card (σ ⊕ ν) * p ^ 2 ^ l)
    (card (σ ⊕ ν) * 2 ^ δ) (4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1)) _ η q h_step_32603 aux_sym_5952
    (fun v c => (h_step_20871 v).2 c) (fun b hb => hw b hb) b
  have h2 := aux_le_lem_1775 (n := card (σ ⊕ ν)) (g := g) (l := l) (δ := δ) hg (p ^ 2 ^ l)
  refine card_eval_mem_of_mvpoly_lem e (fun i => wittMvpolyRingHomDef p K U (ρ i)) _ hfl _ (fun k j => ?_)
    (fun s j => ?_) (l - y - 4) (g * 2 ^ l * (l + 10 * g + 10)) _ b (R.coeff b) (fun i => ?_)
    ((finsupp_sum_le_lem_6 b).trans (h_step_38055 b hb)) (Nat.le_mul_of_pos_left _ ?_)
    ((Nat.add_le_add_right h1 _).trans h2)
  · simp only [hx]
    rw [show wittMvpolyPrimeDef_52 e ρ (e (.inr k)) = rename e (ρ k) by simp [wittMvpolyPrimeDef_52],
      eq_of_witt_mvpoly_lem_2, hxe]
  · simp only [hx]
    rw [show wittMvpolyPrimeDef_52 e ρ (e (.inl s)) = X (e (.inl s)) by simp [wittMvpolyPrimeDef_52]]
    simp only [wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X, Equiv.symm_apply_apply]
    exact coeff_eq_lem_32 (2 ^ l) (Sum.inl s) j
  · rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (aux_sym_3246 i)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)

end aux_sym_5167.AuxNs1036
