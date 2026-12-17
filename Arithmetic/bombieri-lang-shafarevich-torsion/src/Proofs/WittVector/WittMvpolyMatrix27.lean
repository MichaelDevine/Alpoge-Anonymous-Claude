import Proofs.WittVector.WittMvpolyMatrix22
import Proofs.General.AuxLemmas364
import Proofs.WittVector.WittPrimeFinset2
import Proofs.WittVector.WittMvpolySubmodule

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)

def wittMvpolyPrimeDef {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  if i = ⟨0, hn⟩ then X i
  else C (a ⟨0, hn⟩ : WittVector p K) * X i - C (a i : WittVector p K) * X ⟨0, hn⟩

private lemma witt_mvpoly_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) :
    (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef (p := p) (K := K) hn a i)).det =
      C (a ⟨0, hn⟩ : WittVector p K) ^ (n - 1) := by
  classical
  set z : Fin n := ⟨0, hn⟩ with hz
  have hM : ∀ i j, (Matrix.of fun i j => pderiv j (wittMvpolyPrimeDef (p := p) (K := K) hn a i)) i j =
      if i = z then (if j = z then 1 else 0) else
        C (a z : WittVector p K) * (if j = i then 1 else 0) -
          C (a i : WittVector p K) * (if j = z then 1 else 0) := by
    intro i j
    simp only [Matrix.of_apply, wittMvpolyPrimeDef, ← hz]
    split_ifs <;> simp_all [pderiv_X, eq_comm]
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_congr rfl fun i _ => hM i i]
    have : ∀ i : Fin n, (if i = z then
        (if i = z then (1 : MvPolynomial (Fin n) (WittVector p K)) else 0)
        else C (a z : WittVector p K) * (if i = i then 1 else 0) -
          C (a i : WittVector p K) * (if i = z then 1 else 0)) =
        if i = z then 1 else C (a z : WittVector p K) := by
      intro i; split_ifs <;> simp_all
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    rw [Finset.filter_ne' Finset.univ z, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    rw [hM]
    have hj : j ≠ z := by
      intro h; subst h; exact absurd hij (Nat.not_lt_zero _)
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
    simp [hj, hji]

theorem eq_of_prime_lem_134 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) :
    wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef (K := K) hn a) = C ((a ⟨0, hn⟩ : K) ^ (n - 1)) := by
  unfold wittMvpolyMatrixDef_5
  rw [witt_mvpoly_of_prime_lem_2, map_pow, map_C]
  simp


section h_step_15172
variable {σ R : Type} [CommRing R] (w : σ → ℕ)

private def mvpolyFinsetFinsuppDef_4 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, -x ≤ (Finsupp.weight w b : ℤ)}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := fun b hb => by simp at hb
  neg_mem' := fun {P} hP b hb => hP b (by rwa [support_neg] at hb)

private def mvpolyFinsetDef_10 : aux_sym_6440 (MvPolynomial σ R) where
  F := mvpolyFinsetFinsuppDef_4 w
  one := by
    intro b hb
    rw [← C_1, C_apply] at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    have h1 := hP c hc
    have h2 := hQ d hd
    rw [map_add, Nat.cast_add]
    linarith

private lemma aux_mono_lem_157 : Monotone (mvpolyFinsetDef_10 (R := R) w).F := fun x y hxy P hP b hb =>
  le_trans (by linarith) (hP b hb)

private lemma eq_zero_of_mvpoly_lem_13 {N : ℤ} {P : MvPolynomial σ R} (h1 : P ∈ AuxNs542.aux_sym_4555 w N)
    (h2 : P ∈ mvpolyFinsetFinsuppDef_4 w (-(N + 1))) : P = 0 := by
  by_contra hP
  obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hP)
  have a1 := h1 b hb
  have a2 := h2 b hb
  linarith

end h_step_15172

private lemma sum_prod_mem_lem_4 {A α : Type} [CommRing A] (Ψ : aux_sym_6440 A) (f : α → A) (ω : α → ℤ)
    (hf : ∀ i, f i ∈ Ψ.F (ω i)) (c : α →₀ ℕ) :
    (c.prod fun i e => f i ^ e) ∈ Ψ.F (c.sum fun i e => (e : ℤ) * ω i) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction c.support using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (AuxNs542.aux_mem_lem_2247 Ψ (hf i) (c i)) ih

private lemma aeval_eval_mem_of_alg_hom_lem {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : aux_sym_6440 A) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (b : Fin n × Fin m →₀ ℕ) (c : Fin n →₀ ℕ) (k : K) :
    eval₂ (aeval u).toRingHom g (monomial b (monomial c k)) ∈
      Ψ.F ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) := by
  rw [eval₂_monomial]
  refine Ψ.mul ?_ (sum_prod_mem_lem_4 Ψ g ω hg b)
  change aeval u (monomial c k) ∈ _
  rw [aeval_monomial]
  simpa using Ψ.mul (hK k) (sum_prod_mem_lem_4 Ψ u (fun _ => s) hu c)

private def mvpolyCoeffSumDef_25 {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : aux_sym_7179 (MvPolynomial (Fin n) K) n m) : aux_sym_7179 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ R.support, monomial b (∑ c ∈ (R.coeff b).support with keep b c,
    monomial c ((R.coeff b).coeff c))

private lemma eq_of_mvpoly_lem_71 {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : aux_sym_7179 (MvPolynomial (Fin n) K) n m) :
    R = mvpolyCoeffSumDef_25 keep R + mvpolyCoeffSumDef_25 (fun b c => ¬ keep b c) R := by
  unfold mvpolyCoeffSumDef_25
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [R.as_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_add, Finset.sum_filter_add_sum_filter_not, ← (R.coeff b).as_sum]

private lemma aeval_eval_mem_of_mvpoly_lem {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : aux_sym_6440 A) (hΨ : Monotone Ψ.F) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : aux_sym_7179 (MvPolynomial (Fin n) K) n m) (X : ℤ)
    (hX : ∀ b ∈ R.support, ∀ c ∈ (R.coeff b).support, keep b c →
      ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) ≤ X) :
    eval₂ (aeval u).toRingHom g (mvpolyCoeffSumDef_25 keep R) ∈ Ψ.F X := by
  unfold mvpolyCoeffSumDef_25
  rw [eval₂_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [map_sum, eval₂_sum]
  refine AddSubgroup.sum_mem _ fun c hc => ?_
  obtain ⟨hc, hk⟩ := Finset.mem_filter.1 hc
  exact hΨ (hX b hb c hc hk) (aeval_eval_mem_of_alg_hom_lem Ψ hK u g s ω hu hg b c _)

private lemma witt_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (Ψ : aux_sym_6440 A)
    (hΨ : Monotone Ψ.F) (m k : ℕ) : AuxNs3116 p Ψ 0 0 m (k : WittVector p A) := by
  induction k with
  | zero => simpa using (AuxNs3116.aux_sym_256 : AuxNs3116 p Ψ 0 0 m (0 : WittVector p A))
  | succ k ih =>
    rw [Nat.cast_succ]
    refine ih.add hΨ fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using Ψ.one
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
      exact zero_mem _

private lemma of_witt_prime_lem_4 {p : ℕ} [Fact p.Prime] {K A : Type} [Field K] [CommRing A]
    [CharP A p] [Algebra K A] (Ψ : aux_sym_6440 A) (hΨ : Monotone Ψ.F) {n m : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (γ : ℤ) (y : Fin n → WittVector p A) (hy : ∀ i, AuxNs3116 p Ψ 0 γ m (y i))
    (i : Fin n) : AuxNs3116 p Ψ 0 γ m (wittMvpolyRingHomDef p K y (wittMvpolyPrimeDef hn a i)) := by
  unfold wittMvpolyPrimeDef
  split_ifs
  · simpa [wittMvpolyRingHomDef] using hy i
  · have h1 := (witt_of_prime_lem_2 Ψ hΨ m (a ⟨0, hn⟩)).mul hΨ (hy i)
    have h2 := (witt_of_prime_lem_2 Ψ hΨ m (a i)).mul hΨ (hy ⟨0, hn⟩)
    rw [zero_add] at h1 h2
    simpa [wittMvpolyRingHomDef, sub_eq_add_neg] using h1.add hΨ (h2.aux_sym_191 hΨ)

private lemma aux_sym_9336 {p : ℕ} {K ι : Type} [CommRing K] (m : ℕ) (l : ι) {j : ℕ}
    (hj : j < m + 1) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj⟩ : aux_sym_384 fun _ : ι => m + 1) := by
  simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

private lemma aux_eq_lem_5603 {p : ℕ} {K ι : Type} [Field K] (m : ℕ)
    (Q : AuxNs536 K (m + 1) ι) :
    aux_sym_4249.AuxNs4096.aux_sym_9450.ev (p := p) K (fun _ : ι => m + 1)
      (aux_sym_3790 p (fun _ : ι => m + 1) K) Q = Q := by
  have h : (fun v : aux_sym_384 (fun _ : ι => m + 1) => (aux_sym_3790 p (fun _ : ι => m + 1) K v.1.1).coeff v.1.2) =
      X := funext fun v => aux_sym_9336 m v.1.1 v.2
  simp only [aux_sym_4249.AuxNs4096.aux_sym_9450.ev, h, aeval_X_left, AlgHom.coe_id, id_eq]

private lemma witt_of_mvpoly_alg_hom_lem_2 {p : ℕ} [Fact p.Prime] {K A B σ : Type} [Field K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (y : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ.toRingHom (wittMvpolyRingHomDef p K y P) =
      wittMvpolyRingHomDef p K (fun i => WittVector.map φ.toRingHom (y i)) P := by
  have h : (WittVector.map (p := p) φ.toRingHom).comp (WittVector.map (algebraMap K A)) =
      WittVector.map (p := p) (algebraMap K B) := by
    ext x j
    simp [WittVector.map_coeff]
  change ((WittVector.map (p := p) φ.toRingHom).comp (eval₂Hom _ y)) P = _
  rw [comp_eval₂Hom, h]
  rfl

private lemma coeff_eq_of_witt_mvpoly_lem_3 {p : ℕ} [Fact p.Prime] {K A σ : Type} [Field K] [CommRing A]
    [Algebra K A] (m : ℕ) (y y' : σ → WittVector p A)
    (h : ∀ i, ∀ j ≤ m, (y i).coeff j = (y' i).coeff j) (P : MvPolynomial σ (WittVector p K))
    (j : ℕ) (hj : j ≤ m) : (wittMvpolyRingHomDef p K y P).coeff j = (wittMvpolyRingHomDef p K y' P).coeff j := by
  have ht : ∀ z : σ → WittVector p A, WittVector.truncate (m + 1) (wittMvpolyRingHomDef p K z P) =
      eval₂Hom ((WittVector.truncate (m + 1)).comp (WittVector.map (algebraMap K A)))
        (fun i => WittVector.truncate (m + 1) (z i)) P := by
    intro z
    change ((WittVector.truncate (m + 1)).comp (eval₂Hom _ z)) P = _
    rw [comp_eval₂Hom]
  have h_step_17688 : (fun i => WittVector.truncate (m + 1) (y i)) =
      fun i => WittVector.truncate (m + 1) (y' i) := by
    funext i
    ext k
    simp only [WittVector.coeff_truncate]
    exact h i k (by omega)
  have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) ((ht y).trans (h_step_17688 ▸ (ht y').symm))
  simpa [WittVector.coeff_truncate] using this

private lemma witt_coeff_of_mvpoly_lem_3 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (wittMvpolyRingHomDef p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [wittMvpolyRingHomDef, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X]

private lemma coeff_finsupp_eq_of_mvpoly_lem_3 {p : ℕ} {K A : Type} [Field K] [CommRing A]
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

private lemma sum_eq_lem_169 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (a : aux_sym_87 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => p ^ v.1.2) a = ∑ l, aux_sym_8248 p a l := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

private lemma mvpoly_mem_lem_27 {σ R : Type} [CommRing R] (w : σ → ℕ) (v : σ) :
    (X v : MvPolynomial σ R) ∈ mvpolyFinsetFinsuppDef_4 w (-(w v : ℤ)) := by
  intro b hb
  change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private lemma mvpoly_mem_lem_29 {σ R : Type} [CommRing R] (w : σ → ℕ) (k : R) :
    (C k : MvPolynomial σ R) ∈ mvpolyFinsetFinsuppDef_4 w 0 := by
  intro b hb
  simp

private lemma finsupp_sum_lem_5 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    (∑ i, (Finsupp.weight (aux_sym_1715 p i) b : ℤ)) =
      b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp [aux_sym_1715]

private lemma finsupp_sum_eq_lem_15 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) (z : Fin n) :
    (Finsupp.weight (aux_sym_1715 p z) b : ℤ) =
      b.sum fun v e => (e : ℤ) * (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_1715]
  split_ifs <;> simp

theorem witt_matrix_le_of_mvpoly_lem (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p]
    {n : ℕ} (hn : 0 < n) (e : ι ≃ Fin n) (m D w L : ℕ) (a : ι → ℕ)
    (ha : (a (e.symm ⟨0, hn⟩) : K) ≠ 0) (η : Fin n × Fin m → aux_sym_7179 (MvPolynomial (Fin n) K) n m)
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : aux_sym_3628 p (Fin n) A) (v : Fin n × Fin m),
      (wittMvpolyRingHomDef p K x (Matrix.of fun i j =>
          pderiv j (wittMvpolyPrimeDef hn (a ∘ e.symm) i)).det).coeff 0 ^ (2 * aux_sym_10461 p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
          (fun v' => (wittMvpolyRingHomDef p K x (wittMvpolyPrimeDef hn (a ∘ e.symm) v'.1)).coeff (v'.2 + 1))
          (η v))
    (q : aux_sym_7179 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, q.coeff b ∈ mvpolySubmoduleDef_2 p K n m)
    (h_step_50472 : ∀ b ∈ q.support, ∀ i, Finsupp.weight (aux_sym_1715 p i) b ≤ D * p ^ m) (hw : AuxNs5760 (aux_sym_10461 p) w q)
    (h_step_17180 : ∀ b, (∃ i, Finsupp.weight (aux_sym_1715 p i) b < L * p ^ m) →
      (mvpolyCoeffFinsuppDef_6 p K D w (wittMvpolyMatrixDef_5 (p := p) (wittMvpolyPrimeDef hn (a ∘ e.symm))) η
        q).coeff b = 0) :
    ∀ I ∈ (aux_sym_6637 p m (aux_sym_3790 p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) (mvpolyCoeffFinsuppDef_2 p K e m D q)).support,
      aux_sym_8248 p I () + (n - 1) * (L * p ^ m) ≤ n * ((D + 1) * p ^ m) := by
  classical
  have : Fintype ι := Fintype.ofEquiv _ e.symm
  set z : Fin n := ⟨0, hn⟩ with hz
  set f := wittMvpolyPrimeDef (p := p) (K := K) hn (a ∘ e.symm) with hf
  set R := mvpolyCoeffFinsuppDef_6 p K D w (wittMvpolyMatrixDef_5 (p := p) f) η q with hR
  set c : K := (a (e.symm z) : K) ^ (n - 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ ha
  set Q := mvpolyCoeffFinsuppDef_2 p K e m D q with hQ
  have key : ∀ (A : Type) [CommRing A] [Algebra K A] (y : aux_sym_3628 p ι A),
      algebraMap K A c ^ (2 * w) * aux_sym_4249.AuxNs4096.aux_sym_9450.ev (p := p) K _ y Q =
        eval₂ (aeval fun i => (y (e.symm i)).coeff 0).toRingHom
          (fun v => (wittMvpolyRingHomDef p K (fun i => y (e.symm i)) (f v.1)).coeff (v.2 + 1)) R := by
    intro A _ _ y
    have hΔ : aeval (fun i => (y (e.symm i)).coeff 0) (wittMvpolyMatrixDef_5 (p := p) f) =
        algebraMap K A c := by
      rw [hf, eq_of_prime_lem_134, aeval_C]
      rfl
    have aux_sym_6395 : (wittMvpolyRingHomDef p K (fun i => y (e.symm i))
        (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 = algebraMap K A c := by
      rw [← witt_coeff_of_mvpoly_lem_3]
      exact hΔ
    rw [hR, coeff_finsupp_eq_of_mvpoly_lem_3 D w _ η q _ _ (fun v => (y (e.symm v.1)).coeff (v.2 + 1))
      (fun v => by rw [hΔ, ← aux_sym_6395]; exact hη A _ v) hw, hΔ]
    congr 1
    rw [hQ]
    unfold mvpolyCoeffFinsuppDef_2
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_step_55918 : ∀ P : MvPolynomial (Fin n) K,
        aux_sym_4249.AuxNs4096.aux_sym_9450.ev (p := p) K (fun _ : ι => m + 1) y
          (rename (fun i => auxDef_8925 m (e.symm i)) P) =
          aeval (fun i => (y (e.symm i)).coeff 0) P := by
      intro P
      rw [aux_sym_4249.AuxNs4096.aux_sym_9450.ev, aeval_rename]
      rfl
    have h0 : ∀ i, aux_sym_4249.AuxNs4096.aux_sym_9450.ev (p := p) K (fun _ : ι => m + 1) y
        (X (auxDef_8925 m i)) = (y i).coeff 0 := fun i => by
      rw [aux_sym_4249.AuxNs4096.aux_sym_9450.ev, aeval_X]
      rfl
    have h1 : ∀ v : ι × Fin m, aux_sym_4249.AuxNs4096.aux_sym_9450.ev (p := p) K (fun _ : ι => m + 1) y
        (X (auxDef_3207 m v)) = (y v.1).coeff (v.2 + 1) := fun v => by
      rw [aux_sym_4249.AuxNs4096.aux_sym_9450.ev, aeval_X]
      rfl
    rw [map_mul, map_mul, map_prod, map_prod, h_step_55918]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, h0]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_pow, h1]
  set N : ℤ := ((n * ((D + 1) * p ^ m) : ℕ) : ℤ) with hN
  set μ : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → ℤ := fun b c' =>
    (c'.sum fun _ e => (e : ℤ) * 1) + b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
    with hμ
  set h_step_41504 := mvpolyCoeffSumDef_25 (fun b c' => μ b c' ≤ N) R with h_step_31068
  set h_step_40870 := mvpolyCoeffSumDef_25 (fun b c' => ¬ μ b c' ≤ N) R with h_step_20332
  have hsplit : R = h_step_41504 + h_step_40870 := eq_of_mvpoly_lem_71 _ R
  set U := aux_sym_3790 p (fun _ : ι => m + 1) K with hU
  set ω : aux_sym_384 (fun _ : ι => m + 1) → ℕ := fun v => p ^ v.1.2 with hω
  set u : Fin n → AuxNs536 K (m + 1) ι := fun i => (U (e.symm i)).coeff 0 with hu
  set g : Fin n × Fin m → AuxNs536 K (m + 1) ι :=
    fun v => (wittMvpolyRingHomDef p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1) with hg
  have h_step_35108 : ∀ i, AuxNs3116 p (AuxNs542.auxDef_12672 ω) 0 1 m (U (e.symm i)) ∧
      AuxNs3116 p (mvpolyFinsetDef_10 ω) 0 (-1) m (U (e.symm i)) := by
    intro i
    constructor <;> intro j hj <;> rw [hU, aux_sym_9336 m _ (by omega)]
    · exact AuxNs542.aux_mono_lem_131 ω (le_of_eq (by simp [hω]))
        (AuxNs542.mvpoly_mem_lem_32 (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
    · exact aux_mono_lem_157 ω (le_of_eq (by simp [hω]))
        (mvpoly_mem_lem_27 (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
  have h_step_50874 : ∀ i, AuxNs3116 p (AuxNs542.auxDef_12672 ω) 0 1 m
      (wittMvpolyRingHomDef p K (fun i => U (e.symm i)) (f i)) := fun i =>
    of_witt_prime_lem_4 _ (AuxNs542.aux_mono_lem_131 ω) hn _ 1 _ (fun i => (h_step_35108 i).1) i
  have h_step_53538 : ∀ i, AuxNs3116 p (mvpolyFinsetDef_10 ω) 0 (-1) m
      (wittMvpolyRingHomDef p K (fun i => U (e.symm i)) (f i)) := fun i =>
    of_witt_prime_lem_4 _ (aux_mono_lem_157 ω) hn _ (-1) _ (fun i => (h_step_35108 i).2) i
  have hg1 : ∀ v, g v ∈ (AuxNs542.auxDef_12672 (R := K) ω).F ((p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using h_step_50874 v.1 ((v.2 : ℕ) + 1) (by omega)
  have hg2 : ∀ v, g v ∈ (mvpolyFinsetDef_10 (R := K) ω).F (-(p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using h_step_53538 v.1 ((v.2 : ℕ) + 1) (by omega)
  have hu1 : ∀ i, u i ∈ (AuxNs542.auxDef_12672 (R := K) ω).F 1 := fun i => by
    simpa using (h_step_35108 i).1 0 (Nat.zero_le _)
  have hu2 : ∀ i, u i ∈ (mvpolyFinsetDef_10 (R := K) ω).F (-1) := fun i => by
    simpa using (h_step_35108 i).2 0 (Nat.zero_le _)
  have hK1 : ∀ k : K, algebraMap K (AuxNs536 K (m + 1) ι) k ∈ (AuxNs542.auxDef_12672 (R := K) ω).F 0 :=
    fun k => AuxNs542.aux_mem_lem_2065 ω k
  have hK2 : ∀ k : K, algebraMap K (AuxNs536 K (m + 1) ι) k ∈ (mvpolyFinsetDef_10 (R := K) ω).F 0 :=
    fun k => mvpoly_mem_lem_29 ω k
  have h_step_17581 : Q ∈ AuxNs542.aux_sym_4555 (R := K) ω N := by
    intro b hb
    have h1 := aux_lem_19486 p K ι n e m D q hq h_step_50472 b hb
    have h2 : Finsupp.weight ω b ≤ n * ((D + 1) * p ^ m) := by
      rw [hω, sum_eq_lem_169]
      calc ∑ l, aux_sym_8248 p b l ≤ ∑ _l : ι, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => h1 l
        _ = n * ((D + 1) * p ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin,
            smul_eq_mul]
    rw [hN]
    exact_mod_cast h2
  have h_step_12408 : eval₂ (aeval u).toRingHom g R = algebraMap K _ c ^ (2 * w) * Q := by
    rw [← key _ U, hU, aux_eq_lem_5603]
  have hle : eval₂ (aeval u).toRingHom g h_step_41504 ∈ (AuxNs542.auxDef_12672 (R := K) ω).F N :=
    aeval_eval_mem_of_mvpoly_lem _ (AuxNs542.aux_mono_lem_131 ω) hK1 u g 1 _ hu1 hg1 _ R N
      fun b _ c' _ hk => hk
  have h_step_31638 : eval₂ (aeval u).toRingHom g h_step_40870 ∈ (AuxNs542.auxDef_12672 (R := K) ω).F N := by
    have h : eval₂ (aeval u).toRingHom g h_step_40870 =
        algebraMap K _ c ^ (2 * w) * Q - eval₂ (aeval u).toRingHom g h_step_41504 := by
      rw [← h_step_12408, hsplit, eval₂_add]
      ring
    rw [h]
    refine sub_mem ?_ hle
    have := (AuxNs542.auxDef_12672 (R := K) ω).mul (hK1 (c ^ (2 * w))) h_step_17581
    rw [zero_add, map_pow] at this
    exact this
  have h_step_45327 : eval₂ (aeval u).toRingHom g h_step_40870 ∈ (mvpolyFinsetDef_10 (R := K) ω).F (-(N + 1)) := by
    refine aeval_eval_mem_of_mvpoly_lem _ (aux_mono_lem_157 ω) hK2 u g (-1) _ hu2 hg2 _ R _
      fun b _ c' _ hk => ?_
    have h : ((c'.sum fun _ e => (e : ℤ) * -1) +
        b.sum fun v e => (e : ℤ) * -(p : ℤ) ^ ((v.2 : ℕ) + 1)) = -μ b c' := by
      simp only [hμ, Finsupp.sum, mul_neg, mul_one, Finset.sum_neg_distrib]
      ring
    rw [h]
    rw [not_le] at hk
    linarith
  have h_step_18840 : eval₂ (aeval u).toRingHom g h_step_40870 = 0 := eq_zero_of_mvpoly_lem_13 ω h_step_31638 h_step_45327
  set P : aux_sym_3628 p ι (AuxStruct4 (AuxNs536 K (m + 1) ι) fun _ : Unit => m + 1) := fun l =>
    WittVector.map C (U l) + ∑ k : Unit, WittVector.map C ((Matrix.of fun l (_ : Unit) =>
      (a l : WittVector p (AuxNs536 K (m + 1) ι))) l k) *
        aux_sym_3790 p (fun _ : Unit => m + 1) (AuxNs536 K (m + 1) ι) k with hP
  set τ := aux_sym_4249.AuxNs4096.aux_sym_9450.ev (p := p) K (fun _ : ι => m + 1) P with hτ
  have h_step_14026 : aux_sym_6637 p m U (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q = τ Q := rfl
  set h_step_2014 : Fin n → AuxStruct4 (AuxNs536 K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun i => (P (e.symm i)).coeff 0 with h_step_15590
  set h_step_23398 : Fin n × Fin m → AuxStruct4 (AuxNs536 K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun v => (wittMvpolyRingHomDef p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) with h_step_26777
  have h_step_49954 : ∀ v : aux_sym_384 (fun _ : ι => m + 1), τ (X v) = (P v.1.1).coeff v.1.2 := fun v => by
    rw [hτ, aux_sym_4249.AuxNs4096.aux_sym_9450.ev, aeval_X]
  have hcomp : ∀ X', τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      eval₂ (aeval (R := K) h_step_2014).toRingHom h_step_23398 X' := by
    intro X'
    have h := MvPolynomial.eval₂_comp_left τ.toRingHom (aeval (R := K) u).toRingHom g X'
    rw [show τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      τ.toRingHom (eval₂ (aeval (R := K) u).toRingHom g X') from rfl, h]
    congr 1
    · refine RingHom.ext fun P' => ?_
      change τ (aeval u P') = aeval h_step_2014 P'
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext i
      change τ ((aux_sym_3790 p (fun _ : ι => m + 1) K (e.symm i)).coeff 0) = (P (e.symm i)).coeff 0
      rw [aux_sym_9336 m _ (Nat.succ_pos m)]
      exact h_step_49954 ⟨(e.symm i, 0), Nat.succ_pos m⟩
    · funext v
      change τ.toRingHom ((wittMvpolyRingHomDef p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1)) = _
      rw [← WittVector.map_coeff, witt_of_mvpoly_alg_hom_lem_2 τ]
      refine coeff_eq_of_witt_mvpoly_lem_3 m _ _ (fun i j hj => ?_) _ _ (by omega)
      rw [WittVector.map_coeff, hU, aux_sym_9336 m _ (by omega)]
      exact h_step_49954 _
  have h_step_46519 : eval₂ (aeval (R := K) h_step_2014).toRingHom h_step_23398 h_step_40870 = 0 := by rw [← hcomp, h_step_18840, map_zero]
  have hε : algebraMap K _ c ^ (2 * w) * τ Q = eval₂ (aeval (R := K) h_step_2014).toRingHom h_step_23398 h_step_41504 := by
    rw [key _ P, hsplit, eval₂_add, h_step_46519, add_zero]
  set h_step_16999 : aux_sym_384 (fun _ : Unit => m + 1) → ℕ := fun v => p ^ v.1.2 with h_step_39686
  set Ψ := AuxNs542.auxDef_12672 (R := AuxNs536 K (m + 1) ι) h_step_16999 with hΨ
  have h_step_24514 : Monotone Ψ.F := AuxNs542.aux_mono_lem_131 h_step_16999
  have hPb : ∀ l, AuxNs3116 p Ψ 0 1 m (P l) := by
    intro l
    refine AuxNs3116.add h_step_24514 (fun j _ => ?_) (AuxNs3116.aux_sym_39 h_step_24514 fun k _ => ?_)
    · rw [WittVector.map_coeff]
      exact h_step_24514 (by positivity) (AuxNs542.aux_mem_lem_2065 h_step_16999 _)
    · have h1 : AuxNs3116 p Ψ 0 1 m (aux_sym_3790 p (fun _ : Unit => m + 1) (AuxNs536 K (m + 1) ι) k) := by
        intro j hj
        rw [aux_sym_9336 m _ (show j < m + 1 by omega)]
        exact h_step_24514 (le_of_eq (by simp [h_step_39686]))
          (AuxNs542.mvpoly_mem_lem_32 h_step_16999 ⟨(k, j), (show j < m + 1 by omega)⟩)
      have h0 := (witt_of_prime_lem_2 Ψ h_step_24514 m (a l)).mul h_step_24514 h1
      rw [zero_add] at h0
      simpa [Matrix.of_apply, map_natCast] using h0
  have h_step_40721 : ∀ i, h_step_2014 i ∈ Ψ.F 1 := fun i => by simpa using hPb (e.symm i) 0 (Nat.zero_le _)
  have h_step_43112 : ∀ k : K, algebraMap K (AuxStruct4 (AuxNs536 K (m + 1) ι) fun _ : Unit => m + 1) k ∈ Ψ.F 0 :=
    fun k => by rw [MvPolynomial.algebraMap_apply]; exact AuxNs542.aux_mem_lem_2065 h_step_16999 _
  have h_step_17244 : ∀ v, h_step_23398 v ∈ Ψ.F (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
    intro v
    split_ifs with aux_sym_6589
    · have h : wittMvpolyRingHomDef p K (fun i => P (e.symm i)) (f v.1) = P (e.symm z) := by
        rw [aux_sym_6589, hf]
        simp [wittMvpolyPrimeDef, wittMvpolyRingHomDef, hz]
      change (wittMvpolyRingHomDef p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h]
      simpa using hPb (e.symm z) ((v.2 : ℕ) + 1) (by omega)
    · have h : wittMvpolyRingHomDef p K (fun i => P (e.symm i)) (f v.1) = WittVector.map C
          ((a (e.symm z) : WittVector p (AuxNs536 K (m + 1) ι)) * U (e.symm v.1) -
            (a (e.symm v.1) : WittVector p (AuxNs536 K (m + 1) ι)) * U (e.symm z)) := by
        rw [hf]
        simp only [wittMvpolyPrimeDef, ← hz, aux_sym_6589, ite_false, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X,
          map_natCast, hP, map_sub, map_mul, Function.comp_apply, Finset.univ_unique,
          Finset.sum_singleton, Matrix.of_apply]
        ring
      change (wittMvpolyRingHomDef p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h, WittVector.map_coeff]
      exact AuxNs542.aux_mem_lem_2065 h_step_16999 _
  have hbound : eval₂ (aeval (R := K) h_step_2014).toRingHom h_step_23398 h_step_41504 ∈
      Ψ.F (N - ((n - 1) * (L * p ^ m) : ℕ)) := by
    refine aeval_eval_mem_of_mvpoly_lem Ψ h_step_24514 h_step_43112 h_step_2014 h_step_23398 1 _ h_step_40721 h_step_17244 _ R _ fun b hb c' _ hk => ?_
    have aux_sym_3246 : ∀ i, L * p ^ m ≤ Finsupp.weight (aux_sym_1715 p i) b := by
      intro i
      by_contra hlt
      exact (mem_support_iff.1 hb) (h_step_17180 b ⟨i, not_le.1 hlt⟩)
    have hsum : Finsupp.weight (aux_sym_1715 p z) b + (n - 1) * (L * p ^ m) ≤
        ∑ i, Finsupp.weight (aux_sym_1715 p i) b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      refine Nat.add_le_add_left ?_ _
      calc (n - 1) * (L * p ^ m) = ∑ _i ∈ Finset.univ.erase z, L * p ^ m := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => aux_sym_3246 i
    have hsum' : (Finsupp.weight (aux_sym_1715 p z) b : ℤ) + ((n - 1) * (L * p ^ m) : ℕ) ≤
        ∑ i, (Finsupp.weight (aux_sym_1715 p i) b : ℤ) := by exact_mod_cast hsum
    rw [← finsupp_sum_eq_lem_15]
    rw [hμ] at hk
    simp only at hk
    rw [← finsupp_sum_lem_5] at hk
    linarith
  intro I hI
  rw [h_step_14026] at hI
  have aux_sym_8036 : (eval₂ (aeval (R := K) h_step_2014).toRingHom h_step_23398 h_step_41504).coeff I ≠ 0 := by
    rw [← hε, MvPolynomial.algebraMap_apply, ← map_pow, coeff_C_mul]
    refine mul_ne_zero (pow_ne_zero _ ?_) (mem_support_iff.1 hI)
    exact (map_ne_zero_iff _ (algebraMap K (AuxNs536 K (m + 1) ι)).injective).2 hc0
  have hmem := hbound I (mem_support_iff.2 aux_sym_8036)
  have h_step_53149 : Finsupp.weight h_step_16999 I = aux_sym_8248 p I () := by
    rw [h_step_39686, sum_eq_lem_169]
    simp
  rw [h_step_53149, hN] at hmem
  push_cast at hmem ⊢
  linarith

end aux_sym_5167.AuxNs1036
