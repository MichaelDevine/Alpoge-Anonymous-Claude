import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.MvPolynomial.MvpolyPolyMatrix142
import Proofs.MvPolynomial.MvpolyPolyFinsetEq7

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

section aux_sym_8613
variable {γ ι φ : Type}

private def mvpolyCoeffSumDef_22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_finset_lem_3 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyCoeffSumDef_22 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem le_of_mvpoly_lem_175 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem aux_lem_17249 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    mvpolyCoeffSumDef_22 (monomial m c) = c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem sum_le_of_mvpoly_finset_lem_10 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyCoeffSumDef_22]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

private def aux_sym_2977 : γ ⊕ ι → Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def sumDef_15 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def aux_sym_7595 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem sum_eq_lem_636 (s : γ ⊕ ι →₀ ℕ) :
    sumDef_15 s + aux_sym_7595 s = s.sum fun _ e => e := by
  unfold sumDef_15 aux_sym_7595
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def finsuppOptionDef_3 (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ →₀ ℕ :=
  s.mapDomain aux_sym_2977 + Finsupp.single (.inl none) (K - sumDef_15 s) +
    Finsupp.single (.inr (.inl none)) (K - aux_sym_7595 s)

private def aux_sym_5556 (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (finsuppOptionDef_3 K s) (P.coeff s)

private theorem prod_eq_lem_37 {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    aux_sym_416 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [aux_sym_416, eval₂_monomial]

private theorem prod_lem_57 {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ sumDef_15 s * M ^ aux_sym_7595 s := by
  unfold sumDef_15 aux_sym_7595 Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem eq_of_mvpoly_option_lem_11 (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : aux_sym_5681.aux_sym_309.aux_sym_758 ι φ → R) (c : γ → R) (t
        : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    aux_sym_416 c' x (aux_sym_5556 φ K P) = (c' none * x (.inl none)) ^ K * aux_sym_416 c t P := by
  have aux_sym_6589 : ∀ v, Sum.elim c' x (aux_sym_2977 (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [aux_sym_2977, hc, hx]
  have h_step_16576 : ∀ s ∈ P.support, aux_sym_416 c' x (monomial (finsuppOptionDef_3 K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * aux_sym_416 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := sum_eq_lem_636 s
    have e1 : c' none ^ sumDef_15 s * c' none ^ (K - sumDef_15 s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ aux_sym_7595 s * x (.inl none) ^ (K - aux_sym_7595 s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [prod_eq_lem_37, prod_eq_lem_37, finsuppOptionDef_3,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [aux_sym_6589, mul_pow, Finsupp.prod_mul, prod_lem_57, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [aux_sym_5556, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h_step_16576

private theorem of_mvpoly_lem_50 (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : aux_sym_388 K P) :
    aux_sym_388 (2 * K) (aux_sym_5556 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := sum_eq_lem_636 s
    rw [finsuppOptionDef_3, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : mvpolyCoeffSumDef_22 (aux_sym_5556 φ K P) ≤ mvpolyCoeffSumDef_22 P :=
      (sum_le_of_mvpoly_finset_lem_10 _ _).trans_eq (by simp only [aux_lem_17249]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end aux_sym_8613

section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem aux_lem_3571 (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (AuxNs508.aux_lem_3500 σ σ g g' P 0).1 h hP

private theorem mvpoly_lem_84 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (AuxNs508.aux_lem_3500 σ σ 0 0 0 0).2.2.1 i

private theorem aux_sym_8390 (hP : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (AuxNs508.aux_lem_3500 σ σ g 0 P 0).2.2.2.2.1 hP

private theorem aux_sym_7953 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) :=
  (AuxNs508.aux_lem_3500 σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem aux_sym_9371 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (AuxNs508.aux_lem_3500 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_lem_473 (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) :=
  (AuxNs508.aux_lem_3500 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem aux_lem_18012 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) :=
  ((AuxNs508.aux_lem_3500 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem prod_of_finset_lem_2 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (s.card * g) (∏ i ∈ s, f i) :=
  ((AuxNs508.aux_lem_3500 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem eval_of_mvpoly_poly_lem_3 {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : AuxNs4315 g q) (hr : aux_sym_388 g r) : aux_sym_388 ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have h_step_12338 : ∀ i ∈ Finset.range (q.natDegree + 1), aux_sym_388 (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => aux_lem_3571 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (aux_sym_9371 (hq.2 i) (aux_lem_473 hr i))
  refine aux_lem_3571 ?_ (aux_lem_18012 _ _ h_step_12338)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def mvpolyDef_332 (K A : ℕ) (aux_sym_5554 : MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ)
    (h_step_14586 h_step_41180 : φ → MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ) : MvPolynomial (Option γ ⊕
             aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * aux_sym_5554 * (∏ f, h_step_14586 f) *
      (∏ f, (X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true)) * X (.inr
          (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true)) ^ A
          * h_step_41180 f)

private def mvpolyOptionProdDef_2 (K e : ℕ) (aux_sym_5554 aux_sym_3475 : MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ)
    (h_step_14586 : φ → MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ) : MvPolynomial (Option γ ⊕
             aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * aux_sym_3475 * aux_sym_5554 * (∏ f, h_step_14586 f) *
    (∏ f, (X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true)) * X (.inr
        (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def auxDef_11515 (K A : ℕ) (aux_sym_5554 : MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ)
    (h_step_14586 h_step_41180 : φ → MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ)
    (aux_sym_6885 : φ × ζ → MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ) :
    aux_sym_5681.aux_sym_309.optionDef_102 ζ φ → MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * aux_sym_5554 * (∏ f, h_step_14586 f) *
        (∏ f, (X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true)) * X (.inr
            (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true))
              ^ A * h_step_41180 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f false))
              ^ A * h_step_41180 f))
    fun h_step_1768 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, h_step_14586 f) *
        (∏ f, (X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true)) * X (.inr
            (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true)) ^
            A * h_step_41180 f) *
      (X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 h_step_1768.1 h_step_1768.2.1)) * aux_sym_6885 (h_step_1768.1, h_step_1768.2.2))

open Classical in
private theorem of_mvpoly_poly_lem_15 (𝒜 : AuxNs3197 γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (aux_sym_5554 aux_sym_3475 : MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ)
    (h_step_14586 h_step_41180 : φ → MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ)
    (aux_sym_6885 : φ × ζ → MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_5681.aux_sym_309.aux_sym_758 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        aux_sym_416 c' x aux_sym_5554 = (c' none * x (.inl none)) ^ K * aux_sym_416 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_5681.aux_sym_309.aux_sym_758 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        aux_sym_416 c' x aux_sym_3475 =
          (c' none * x (.inl none)) ^ K * aux_sym_416 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_5681.aux_sym_309.aux_sym_758 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, aux_sym_416 c' x (h_step_14586 f) =
          (c' none * x (.inl none)) ^ K * aux_sym_416 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (aux_sym_5944 : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_5681.aux_sym_309.aux_sym_758 ι φ → R) (c : γ
             → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ aux_sym_4494 : φ × ζ, aux_sym_416 c' x (aux_sym_6885 aux_sym_4494) =
          (c' none * x (.inl none)) ^ K * aux_sym_416 c t ((𝒜.z aux_sym_4494.1 aux_sym_4494.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_5681.aux_sym_309.aux_sym_758 ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, aux_sym_416 c' x (h_step_41180 f) = (c' none * x (.inl none)) ^ K *
          aux_sym_416 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    aux_sym_5681.aux_sym_309.AuxNs5676 𝒜 A e (mvpolyDef_332 K A aux_sym_5554 h_step_14586 h_step_41180) (mvpolyOptionProdDef_2 K e aux_sym_5554 aux_sym_3475 h_step_14586) (auxDef_11515 K A aux_sym_5554 h_step_14586 h_step_41180
        aux_sym_6885) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [mvpolyDef_332, map_mul, map_pow, aux_sym_5681.aux_sym_309.aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have aux_sym_5102 := aux_sym_5681.aux_sym_309.coeff_eval_eq_of_mvpoly_lem_10 𝒜 hW c t Θ hΘ
    have h_step_18403 : ∀ j s, aux_sym_416 c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f s)) ^
              A * h_step_41180 f) =
        (c' none * x (.inl none)) ^ K *
          aux_sym_5681.aux_sym_309.auxDef_8776 A x (aux_sym_416 c t 𝒜.D)
            (fun f => aux_sym_416 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, aux_sym_5681.aux_sym_309.aux_eq_lem_8506, Sum.elim_inr, hE R c' x c t hc
          hx, map_prod,
        aux_sym_5681.aux_sym_309.auxDef_8776, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [mvpolyDef_332, mvpolyOptionProdDef_2, aux_sym_5102, map_mul, map_pow, map_prod, aux_sym_5681.aux_sym_309.aux_eq_lem_8506,
        Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_step_18403]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [auxDef_11515, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, aux_sym_5681.aux_sym_309.aux_eq_lem_8506, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            aux_sym_5944 R c' x c t hc hx, h_step_18403] at h'
          exact (aux_sym_5681.aux_sym_309.aux_iff_lem_1226 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [auxDef_11515, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, aux_sym_5681.aux_sym_309.aux_eq_lem_8506, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_step_18403] at h'
          exact (aux_sym_5681.aux_sym_309.aux_iff_lem_1916 hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [auxDef_11515, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, aux_sym_5681.aux_sym_309.aux_eq_lem_8506, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_step_18403]
          exact (aux_sym_5681.aux_sym_309.aux_iff_lem_1916 hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [auxDef_11515, Option.elim]
          simp only [map_mul, map_pow, map_prod, aux_sym_5681.aux_sym_309.aux_eq_lem_8506, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            aux_sym_5944 R c' x c t hc hx, h_step_18403]
          exact (aux_sym_5681.aux_sym_309.aux_iff_lem_1226 hu hD' (by ring)).mpr (hs f s i)

end System

section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem of_mvpoly_card_lem_17 {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {aux_sym_5554 aux_sym_3475 : MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ}
    {h_step_14586 h_step_41180 : φ → MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ}
    {aux_sym_6885 : φ × ζ → MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ} (hD : aux_sym_388 H aux_sym_5554) (hP :
             aux_sym_388 H aux_sym_3475)
    (hB : ∀ f, aux_sym_388 H (h_step_14586 f)) (hE : ∀ f, aux_sym_388 H (h_step_41180 f)) (aux_sym_5944 : ∀ aux_sym_4494, aux_sym_388 H (aux_sym_6885 aux_sym_4494)) :
    aux_sym_388 (4 * (g + 2) * (H + 2)) (mvpolyDef_332 K A aux_sym_5554 h_step_14586 h_step_41180) ∧
      aux_sym_388 (4 * (g + 2) * (H + 2)) (mvpolyOptionProdDef_2 K e aux_sym_5554 aux_sym_3475 h_step_14586) ∧
      ∀ l, aux_sym_388 (4 * (g + 2) * (H + 2)) (auxDef_11515 K A aux_sym_5554 h_step_14586 h_step_41180 aux_sym_6885 l) := by
  have h_step_39626 : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have h_step_26865 : ∀ u v : Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ, aux_sym_388 (1 + 1) (X u * X v :
      MvPolynomial _ ℤ) :=
    fun u v => aux_sym_9371 (mvpoly_lem_84 u) (mvpoly_lem_84 v)
  have h_step_11563 : aux_sym_388 (card φ * H) (∏ f, h_step_14586 f) := by
    simpa using prod_of_finset_lem_2 Finset.univ h_step_14586 fun f _ => hB f
  have h_step_46897 : aux_sym_388 (card φ * (1 + 1))
      (∏ f, (X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true)) * X (.inr
          (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f false)) :
        MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ)) := by
    simpa using prod_of_finset_lem_2 Finset.univ _ fun f _ => h_step_26865 _ _
  have h_step_5812 : ∀ (j : Fin 4) (s : Bool), aux_sym_388 (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f s)) ^ A *
          h_step_41180 f :
        MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 ι φ) ℤ) := by
    intro j s
    simpa using aux_lem_18012 Finset.univ _ fun f _ =>
      aux_sym_9371 (aux_sym_9371 (mvpoly_lem_84 _) (aux_lem_473 (mvpoly_lem_84 _) A)) (hE f)
  have h_step_292 : aux_sym_388 (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * aux_sym_5554 * (∏ f, h_step_14586 f) *
        (∏ f, (X (.inr (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f true)) * X (.inr
            (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    aux_sym_9371 (aux_sym_9371 (aux_sym_9371 (aux_sym_9371 (aux_sym_9371 (aux_lem_473 (mvpoly_lem_84 _) A) hD) h_step_11563) h_step_46897)
      (mvpoly_lem_84 _)) (mvpoly_lem_84 _)
  refine ⟨aux_lem_3571 ?_ (aux_sym_9371 (aux_lem_473 (h_step_26865 _ _) (K + 1)) (aux_sym_9371 h_step_292 (h_step_5812 2 true))),
    aux_lem_3571 ?_ (aux_sym_9371 (aux_sym_9371 (aux_sym_9371 (aux_sym_9371 (aux_sym_9371 (aux_sym_9371 (aux_sym_9371
      (h_step_26865 _ _) hP) hD) h_step_11563) h_step_46897) (mvpoly_lem_84 _)) (aux_lem_473 (h_step_26865 _ _) K))
      (aux_lem_473 (mvpoly_lem_84 _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := aux_sym_7953 (aux_lem_3571 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (aux_sym_9371 (mvpoly_lem_84 (.inr (.inr (.inr 1)))) (h_step_5812 2 true)))
      (aux_lem_3571 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (aux_sym_8390 (aux_sym_9371 (mvpoly_lem_84 (.inr (.inr (.inr 0)))) (h_step_5812 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have h_step_28714 := aux_sym_9371 (aux_sym_9371 (aux_sym_9371 (aux_sym_9371
      (aux_lem_473 (mvpoly_lem_84 (.inr (.inl none))) A) hD) h_step_11563) h_step_46897) (mvpoly_lem_84 (.inr (.inr (.inr 1))))
    refine aux_lem_3571 ?_ (aux_sym_9371 (aux_sym_9371 (aux_lem_473 (h_step_26865 _ _) (K + 1)) h_step_28714) hsub)
    nlinarith
  · have h_step_28714 := aux_sym_9371 (aux_sym_9371 (aux_sym_9371 (aux_sym_9371
      (aux_lem_473 (mvpoly_lem_84 (.inr (.inl none))) A) h_step_11563) h_step_46897)
      (mvpoly_lem_84 (.inr (.inr (.inr 0))))) (mvpoly_lem_84 (.inr (.inr (.inr 1))))
    refine aux_lem_3571 ?_ (aux_sym_9371 (aux_sym_9371 (aux_lem_473 (h_step_26865 _ _) (K + 1))
      (aux_sym_9371 h_step_28714 (h_step_5812 2 true))) (aux_sym_9371 (mvpoly_lem_84 _) (aux_sym_5944 _)))
    nlinarith

private theorem aux_le_lem_1975 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (b : ℕ) :
    aux_sym_6031 a b ≤ G' b := by
  obtain ⟨⟨hmono, h_step_19720⟩, hG'⟩ := h
  have aux_sym_6294 : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (h_step_19720 y)
  have aux_sym_8526 : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (aux_sym_6294 _)
  calc aux_sym_6031 a b ≤ G b := h_step_19720 b
    _ ≤ G (G^[8] b) := hmono (aux_sym_8526 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b

private theorem aux_le_lem_8515 (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ aux_sym_6031 a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

end Bounds

open Classical in
private theorem aux_lem_6710 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : AuxNs3197 γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (h_step_41128 : aux_sym_388 K 𝒜.D) (hPK : aux_sym_388 K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, aux_sym_388 K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (h_step_27326 : ∀ aux_sym_4494 : φ × ζ, aux_sym_388 K ((𝒜.z aux_sym_4494.1 aux_sym_4494.2).eval (-𝒜.W.coeff 0)))
    (h_step_8498 : ∀ f, aux_sym_388 K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, aux_sym_388 (4 * (g + 2) * (2 * K + 2)) den ∧
      aux_sym_388 (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, aux_sym_388 (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ aux_sym_5681.aux_sym_309.AuxNs5676 𝒜 A e den cof
          num := by
  have hb := of_mvpoly_card_lem_17 (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (of_mvpoly_lem_50 (φ := φ) K h_step_41128) (of_mvpoly_lem_50 (φ := φ) K hPK)
    (fun f => of_mvpoly_lem_50 (φ := φ) K (hBK f)) (fun f => of_mvpoly_lem_50 (φ := φ) K (h_step_8498 f))
    (fun aux_sym_4494 => of_mvpoly_lem_50 (φ := φ) K (h_step_27326 aux_sym_4494))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, of_mvpoly_poly_lem_15 𝒜 hW K A e (aux_sym_5556 φ K 𝒜.D)
    (aux_sym_5556 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => aux_sym_5556 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => aux_sym_5556 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun aux_sym_4494 => aux_sym_5556 φ K ((𝒜.z aux_sym_4494.1 aux_sym_4494.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => eq_of_mvpoly_option_lem_11 K _ h_step_41128.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => eq_of_mvpoly_option_lem_11 K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => eq_of_mvpoly_option_lem_11 K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx aux_sym_4494 => eq_of_mvpoly_option_lem_11 K _ (h_step_27326 aux_sym_4494).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => eq_of_mvpoly_option_lem_11 K _ (h_step_8498 f).1 c' x c t hc hx

theorem AuxNs4522.aux_lem_24118 : AuxNs3273 AuxNs508.polyCardDef_2 := by
  intro a G G' aux_sym_5024 γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨h_step_5815, h_step_53399, h_step_52450, h_step_51695⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : aux_sym_388 g (-𝒜.W.coeff 0) := aux_sym_8390 (h_step_53399.2 0)
  have hβ : ∀ f, aux_sym_388 ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => eval_of_mvpoly_poly_lem_3 (h_step_51695 f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have h_step_44602 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : aux_sym_388 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine aux_lem_3571 ?_ (prod_of_finset_lem_2 Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have h_step_8498 : ∀ f, aux_sym_388 ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine aux_lem_3571 ?_ (aux_sym_9371 h_step_5815 (prod_of_finset_lem_2 _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    aux_lem_6710 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (aux_lem_3571 (hgb.trans h_step_44602) h_step_5815) hPK (fun f => aux_lem_3571 h_step_44602 (hβ f))
    (fun aux_sym_4494 => aux_lem_3571 h_step_44602 (eval_of_mvpoly_poly_lem_3 (h_step_52450 aux_sym_4494.1 aux_sym_4494.2) hr)) h_step_8498
  have hT := (aux_le_lem_8515 a g).trans (aux_le_lem_1975 aux_sym_5024 g)
  exact ⟨den, cof, num, aux_lem_3571 hT h1, aux_lem_3571 hT h2,
    fun l => aux_lem_3571 hT (h3 l), hp⟩

end aux_sym_4781.aux_sym_9190.AuxNs896
