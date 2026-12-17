module
public import Proofs.WittVector.WittNumberFieldPlace5
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2
public import Proofs.MvPolynomial.MvpolyPolyFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18 le_of_mvpoly_lem_131 sum_le_of_mvpoly_finset_lem_16 aux_lem_10125 le_of_mvpoly_lem_32 eq_of_mvpoly_lem_133)
open Fintype (card)

namespace AuxNs6702

def aux_sym_313 (γ ι φ : Type) : γ ⊕ ι → Option γ ⊕ aux_sym_311 ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

def sumDef_232 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => n) (fun _ => 0) v

def sumDef_198 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => 0) (fun _ => n) v

theorem sum_eq_lem_823 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) :
    sumDef_232 s + sumDef_198 s = s.sum fun _ n => n := by
  unfold sumDef_232 sumDef_198
  rw [← Finsupp.sum_add]
  congr 1
  funext v n
  cases v <;> simp

theorem prod_lem_24 {γ ι R : Type} [CommRing R] (u w : R) (c : γ → R) (t : ι → R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v n => Sum.elim (fun g => u * c g) (fun l => w * t l) v ^ n) =
      u ^ sumDef_232 s * w ^ sumDef_198 s * s.prod fun v n => Sum.elim c t v ^ n := by
  unfold sumDef_232 sumDef_198 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp [mul_pow]

def aux_sym_45 {γ ι : Type} (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ :=
  ∑ s ∈ P.support, C (P.coeff s) * rename (aux_sym_313 γ ι φ) (monomial s 1) * X (.inl none) ^ (K - sumDef_232 s) *
    X (.inr (.inl none)) ^ (K - sumDef_198 s)

theorem eq_of_mvpoly_option_lem_9 {γ ι φ R : Type} [CommRing R] {K : ℕ} (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hK : P.totalDegree ≤ K) (c' : Option γ → R) (x : aux_sym_311 ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    aux_sym_636 c' x (aux_sym_45 φ K P) = (c' none * x (.inl none)) ^ K * aux_sym_636 c t P := by
  conv_rhs => rw [P.as_sum]
  simp only [aux_sym_45, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := sum_eq_lem_823 s
  have hs' := (le_totalDegree hs).trans hK
  have h_step_55675 : (Sum.elim c' x ∘ aux_sym_313 γ ι φ) = Sum.elim (fun g => c' none * c g) fun l => x (.inl none) * t l := by
    funext v
    cases v <;> simp [aux_sym_313, hc, hx]
  have h1 : c' none ^ K = c' none ^ sumDef_232 s * c' none ^ (K - sumDef_232 s) := by rw [← pow_add]; congr 1; omega
  have h2 : x (.inl none) ^ K = x (.inl none) ^ sumDef_198 s * x (.inl none) ^ (K - sumDef_198 s) := by
    rw [← pow_add]; congr 1; omega
  simp only [aux_sym_636, map_mul, map_pow, coe_eval₂Hom, eval₂_C, eval₂_X, eval₂_rename, h_step_55675, eval₂_monomial,
    prod_lem_24, Sum.elim_inl, Sum.elim_inr, mul_pow, h1, h2, map_one]
  ring

theorem aux_sym_6714 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : aux_sym_388 a P) : aux_sym_388 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem of_mvpoly_lem_76 {γ ι : Type} (φ : Type) {b K : ℕ} {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : aux_sym_388 b P)
    (hK : b ≤ K) : aux_sym_388 (2 * K) (aux_sym_45 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_⟩
  · have hd := sum_eq_lem_823 s
    have hs' := (le_totalDegree hs).trans hP.1
    have h4 := totalDegree_mul (C (P.coeff s) * rename (aux_sym_313 γ ι φ) (monomial s 1) * X (.inl none) ^
      (K - sumDef_232 s)) (X (.inr (.inl none)) ^ (K - sumDef_198 s) : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ)
    have h3 := totalDegree_mul (C (P.coeff s) * rename (aux_sym_313 γ ι φ) (monomial s 1))
      (X (.inl none) ^ (K - sumDef_232 s) : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ)
    have h2 := totalDegree_mul (C (P.coeff s) : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ)
      (rename (aux_sym_313 γ ι φ) (monomial s 1))
    have hr := totalDegree_rename_le (aux_sym_313 γ ι φ) (monomial s (1 : ℤ))
    rw [totalDegree_C] at h2
    rw [totalDegree_X_pow] at h3 h4
    rw [totalDegree_monomial _ one_ne_zero] at hr
    omega
  · calc _ ≤ ∑ s ∈ P.support, (P.coeff s).natAbs := Finset.sum_le_sum fun s _ => by
          have h_step_6856 : ∀ (v : Option γ ⊕ aux_sym_311 ι φ) (k : ℕ), mvpolyCoeffSumDef_18 (X v ^ k : MvPolynomial _ ℤ) = 1 := by
            intro v k
            rw [X_pow_eq_monomial, aux_lem_10125]
            rfl
          refine (le_of_mvpoly_lem_131 _ _).trans ?_
          rw [h_step_6856, mul_one]
          refine (le_of_mvpoly_lem_131 _ _).trans ?_
          rw [h_step_6856, mul_one]
          refine (le_of_mvpoly_lem_131 _ _).trans ?_
          rw [C_apply, aux_lem_10125, rename_monomial, aux_lem_10125]
          simp
      _ ≤ 2 ^ b := hP.2
      _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, by rw [show (∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs)
    = mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) from rfl, X, aux_lem_10125]; norm_num⟩

theorem aux_lem_8754 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_131 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem aux_lem_9332 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (k : ℕ) :
    aux_sym_388 (k * a) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact aux_lem_8754 ih hP

theorem prod_of_mvpoly_lem_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, aux_sym_388 k (f i)) :
    aux_sym_388 (s.card * k) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact aux_lem_8754 (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem sum_of_mvpoly_lem_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, aux_sym_388 k (f i)) :
    aux_sym_388 (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (by omega)),
    (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_⟩
  calc ∑ i ∈ s, mvpolyCoeffSumDef_18 (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ s.card * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := by rw [pow_add, mul_comm]

theorem aux_lem_16499 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) : aux_sym_388 a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (eq_of_mvpoly_lem_133 P).le.trans hP.2⟩

theorem aux_lem_27481 {σ : Type} {a : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) (hQ : aux_sym_388 a Q) :
    aux_sym_388 (a + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (by omega)) (hQ.1.trans (by omega))), ?_⟩
  rw [sub_eq_add_neg]
  refine (le_of_mvpoly_lem_32 _ _).trans ?_
  rw [eq_of_mvpoly_lem_133, pow_succ, mul_two]
  exact Nat.add_le_add hP.2 hQ.2

theorem eval_of_mvpoly_poly_lem_3 {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} {y : MvPolynomial σ ℤ}
    (hq : AuxNs4315 g q) (hy : aux_sym_388 g y) : aux_sym_388 ((g + 1) ^ 2) (q.eval y) := by
  rw [Polynomial.eval_eq_sum_range]
  have h := sum_of_mvpoly_lem_2 (Finset.range (q.natDegree + 1)) (fun i => q.coeff i * y ^ i) (k := g + g * g)
    fun i hi => aux_sym_6714 (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1)) _) (aux_lem_8754 (hq.2 i) (aux_lem_9332 hy i))
  rw [Finset.card_range] at h
  exact aux_sym_6714 (by nlinarith [hq.1]) h

variable {γ ι ζ φ : Type} [Fintype φ]

def mvpolyOptionSumDef_6 (A K : ℕ) (aux_sym_5554 : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ) (h_step_14586 h_step_41180 : φ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * aux_sym_5554 * (∏ f, h_step_14586 f) *
      (∏ f, (X (.inr (aux_sym_311.aux_decl_360 f true)) * X (.inr (aux_sym_311.aux_decl_360 f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (aux_sym_311.aux_decl_360 f true)) ^ A * h_step_41180 f)

def mvpolyOptionProdDef_5 (e K : ℕ) (aux_sym_5554 aux_sym_3475 : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ) (h_step_14586 : φ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * aux_sym_3475 * aux_sym_5554 * (∏ f, h_step_14586 f) *
    (∏ f, (X (.inr (aux_sym_311.aux_decl_360 f true)) * X (.inr (aux_sym_311.aux_decl_360 f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

def mvpolyOptionSumDef_5 (A K : ℕ) (aux_sym_5554 : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ) (h_step_14586 h_step_41180 : φ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ)
    (aux_sym_6885 : φ × ζ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ) : auxDef_230 ζ φ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * aux_sym_5554 * (∏ f, h_step_14586 f) *
        (∏ f, (X (.inr (aux_sym_311.aux_decl_360 f true)) * X (.inr (aux_sym_311.aux_decl_360 f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (aux_sym_311.aux_decl_360 f true)) ^ A * h_step_41180 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (aux_sym_311.aux_decl_360 f false)) ^ A * h_step_41180 f))
    fun h_step_1768 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, h_step_14586 f) *
        (∏ f, (X (.inr (aux_sym_311.aux_decl_360 f true)) * X (.inr (aux_sym_311.aux_decl_360 f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (aux_sym_311.aux_decl_360 f true)) ^ A * h_step_41180 f) *
      (X (.inr (aux_sym_311.aux_decl_360 h_step_1768.1 h_step_1768.2.1)) * aux_sym_6885 (h_step_1768.1, h_step_1768.2.2))

open aux_sym_5167.V.aux_sym_309.AuxNs6693 Classical in
theorem of_mvpoly_poly_lem_56 (𝒜 : aux_sym_280 γ ι ζ φ) (A e K : ℕ) (hW : 𝒜.W.natDegree = 1)
    (aux_sym_5554 aux_sym_3475 : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ) (h_step_14586 h_step_41180 : φ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ)
    (aux_sym_6885 : φ × ζ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_311 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        aux_sym_636 c' x aux_sym_5554 = (c' none * x (.inl none)) ^ K * aux_sym_636 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_311 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        aux_sym_636 c' x aux_sym_3475 = (c' none * x (.inl none)) ^ K * aux_sym_636 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_311 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, aux_sym_636 c' x (h_step_14586 f) = (c' none * x (.inl none)) ^ K * aux_sym_636 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (aux_sym_5944 : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_311 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ aux_sym_4494 : φ × ζ, aux_sym_636 c' x (aux_sym_6885 aux_sym_4494) =
          (c' none * x (.inl none)) ^ K * aux_sym_636 c t ((𝒜.z aux_sym_4494.1 aux_sym_4494.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_311 ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, aux_sym_636 c' x (h_step_41180 f) = (c' none * x (.inl none)) ^ K *
          aux_sym_636 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    AuxNs5676 𝒜 A e (mvpolyOptionSumDef_6 A K aux_sym_5554 h_step_14586 h_step_41180) (mvpolyOptionProdDef_5 e K aux_sym_5554 aux_sym_3475 h_step_14586) (mvpolyOptionSumDef_5 A K aux_sym_5554 h_step_14586 h_step_41180 aux_sym_6885) := by
  unfold mvpolyOptionSumDef_6 mvpolyOptionProdDef_5 mvpolyOptionSumDef_5
  refine fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [map_mul, map_pow, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have aux_sym_5102 := coeff_eval_eq_of_mvpoly_lem_10 𝒜 hW c t Θ hΘ
    have h_step_18403 : ∀ j s, aux_sym_636 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (aux_sym_311.aux_decl_360 f s)) ^ A * h_step_41180 f) =
        (c' none * x (.inl none)) ^ K *
          auxDef_8776 A x (aux_sym_636 c t 𝒜.D) (fun f => aux_sym_636 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, aux_eq_lem_8506, Sum.elim_inr, hE R c' x c t hc hx, map_prod, auxDef_8776,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [aux_sym_5102, map_mul, map_pow, map_prod, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_step_18403]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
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
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            aux_sym_5944 R c' x c t hc hx, h_step_18403] at h'
          exact (aux_iff_lem_1226 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_step_18403] at h'
          exact (aux_iff_lem_1916 hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_step_18403]
          exact (aux_iff_lem_1916 hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, aux_eq_lem_8506, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            aux_sym_5944 R c' x c t hc hx, h_step_18403]
          exact (aux_iff_lem_1226 hu hD' (by ring)).mpr (hs f s i)


theorem aux_le_lem_8524 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G' g := by
  have h_step_47979 : 1000 ≤ G^[2] g := hG.1.aux_le_lem_4309 g
  have a1 : g + 1 ≤ G^[1] g := hG.1.aux_sym_117 g
  have a2 : g + 1 ≤ G^[2] g := hG.1.up a1 (by norm_num)
  have a3 : (g + 1) ^ 3 ≤ G^[3] g := hG.1.aux_sym_32 a2 ((by norm_num : 3 ≤ 1000).trans h_step_47979)
  have aux_sym_5404 : 2 ≤ G^[3] g := hG.1.up ((by norm_num : 2 ≤ 1000).trans h_step_47979) (by norm_num)
  have aux_sym_6438 : 2 * (g + 1) ^ 3 ≤ G^[4] g := hG.1.aux_sym_351 aux_sym_5404 a3
  have aux_sym_6135 : 2 * (g + 1) ^ 3 + 2 ≤ G^[5] g := hG.1.aux_sym_266 aux_sym_6438 (hG.1.up aux_sym_5404 (by norm_num))
  have aux_sym_1912 := hG.1.aux_sym_351 aux_sym_6135 aux_sym_6135
  have a7 : 20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G^[7] g :=
    hG.1.aux_sym_351 (hG.1.up ((by norm_num : 20 ≤ 1000).trans h_step_47979) (by norm_num)) aux_sym_1912
  exact hG.le a7 (by norm_num)

end AuxNs6702

open AuxNs6702 in
theorem aux_lem_6593 : AuxNs6702 := by
  intro G G' hG γ ι ζ φ _ _ 𝒜 A e g hW hg hS
  classical
  obtain ⟨h_step_46571, h_step_39649, hzb, h_step_27026⟩ := hS
  have hw := aux_lem_16499 (h_step_39649.2 0)
  have hφ : card φ ≤ g := by omega
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_18697 : g ≤ (g + 1) ^ 3 := by nlinarith
  have aux_sym_8200 : ∀ s : Finset φ, s.card ≤ g → g + s.card * (g + 1) ^ 2 ≤ (g + 1) ^ 3 := fun s hs => by
    have := Nat.mul_le_mul_right ((g + 1) ^ 2) hs
    nlinarith
  have hβ' := fun f => eval_of_mvpoly_poly_lem_3 (h_step_27026 f) hw
  have aux_sym_10537 : aux_sym_388 ((g + 1) ^ 3) 𝒜.D := aux_sym_6714 h_step_18697 h_step_46571
  have aux_sym_6562 : ∀ f, aux_sym_388 ((g + 1) ^ 3) ((𝒜.β f).eval (-𝒜.W.coeff 0)) := fun f => aux_sym_6714 h2 (hβ' f)
  have iZ : ∀ aux_sym_4494 : φ × ζ, aux_sym_388 ((g + 1) ^ 3) ((𝒜.z aux_sym_4494.1 aux_sym_4494.2).eval (-𝒜.W.coeff 0)) := fun aux_sym_4494 =>
    aux_sym_6714 h2 (eval_of_mvpoly_poly_lem_3 (hzb aux_sym_4494.1 aux_sym_4494.2) hw)
  have h_step_20903 : aux_sym_388 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    aux_sym_6714 ((Nat.le_add_left _ g).trans (aux_sym_8200 _ (by simpa using hφ))) (prod_of_mvpoly_lem_2 _ _ fun f _ => hβ' f)
  have h_step_38355 : ∀ f, aux_sym_388 ((g + 1) ^ 3) (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := fun f =>
    aux_sym_6714 (aux_sym_8200 _ (Finset.card_erase_le.trans (by simpa using hφ)))
      (aux_lem_8754 h_step_46571 (prod_of_mvpoly_lem_2 _ _ fun f _ => hβ' f))
  set K := (g + 1) ^ 3 with hK
  set M := 2 * K + 2 with hM
  have hX : ∀ v : Option γ ⊕ aux_sym_311 ι φ, aux_sym_388 M (X v) := fun v => aux_sym_6714 (by omega) (mvpoly_lem_226 v)
  have hH : ∀ {P : MvPolynomial (γ ⊕ ι) ℤ}, aux_sym_388 K P → aux_sym_388 M (aux_sym_45 φ K P) := fun hP =>
    aux_sym_6714 (by omega) (of_mvpoly_lem_76 φ hP le_rfl)
  have hfin := aux_le_lem_8524 hG g
  rw [← hK, ← hM] at hfin
  have hc : (Finset.univ : Finset φ).card ≤ M := by rw [Finset.card_univ]; omega
  have hA : A ≤ M := by omega
  have he : e ≤ M := by omega
  have hK1 : K + 1 ≤ M := by omega
  have h1 : 1 ≤ M := by omega
  refine ⟨mvpolyOptionSumDef_6 A K (aux_sym_45 φ K 𝒜.D) (fun f => aux_sym_45 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => aux_sym_45 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))),
    mvpolyOptionProdDef_5 e K (aux_sym_45 φ K 𝒜.D) (aux_sym_45 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => aux_sym_45 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0))),
    mvpolyOptionSumDef_5 A K (aux_sym_45 φ K 𝒜.D) (fun f => aux_sym_45 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => aux_sym_45 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
      (fun aux_sym_4494 => aux_sym_45 φ K ((𝒜.z aux_sym_4494.1 aux_sym_4494.2).eval (-𝒜.W.coeff 0))), ?_, ?_, ?_,
    of_mvpoly_poly_lem_56 𝒜 A e K hW _ _ _ _ _
      (fun R _ c' x c t hc hx => eq_of_mvpoly_option_lem_9 _ aux_sym_10537.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx => eq_of_mvpoly_option_lem_9 _ h_step_20903.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => eq_of_mvpoly_option_lem_9 _ (aux_sym_6562 f).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx aux_sym_4494 => eq_of_mvpoly_option_lem_9 _ (iZ aux_sym_4494).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => eq_of_mvpoly_option_lem_9 _ (h_step_38355 f).1 c' x c t hc hx)⟩
  · unfold mvpolyOptionSumDef_6
    refine aux_sym_6714 (le_trans ?_ hfin) (aux_lem_8754 (aux_lem_9332 (aux_lem_8754 (hX _) (hX _)) _)
      (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_9332 (hX _) _) (hH aux_sym_10537))
        (prod_of_mvpoly_lem_2 _ _ fun f _ => hH (aux_sym_6562 f))) (prod_of_mvpoly_lem_2 _ _ fun f _ => aux_lem_8754 (hX _) (hX _))) (hX _)) (hX _))
        (sum_of_mvpoly_lem_2 _ _ fun f _ => aux_lem_8754 (aux_lem_8754 (hX _) (aux_lem_9332 (hX _) _)) (hH (h_step_38355 f)))))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
  · unfold mvpolyOptionProdDef_5
    refine aux_sym_6714 (le_trans ?_ hfin) (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754
      (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (hX _) (hX _)) (hH h_step_20903)) (hH aux_sym_10537)) (prod_of_mvpoly_lem_2 _ _ fun f _ => hH (aux_sym_6562 f)))
      (prod_of_mvpoly_lem_2 _ _ fun f _ => aux_lem_8754 (hX _) (hX _))) (hX _)) (aux_lem_9332 (aux_lem_8754 (hX _) (hX _)) _))
      (aux_lem_9332 (hX _) _))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M he, Nat.mul_le_mul_right M hc]
  · rintro (_ | h_step_1768)
    · refine aux_sym_6714 (le_trans ?_ hfin) (aux_lem_8754 (aux_lem_8754 (aux_lem_9332 (aux_lem_8754 (hX _) (hX _)) _)
        (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_9332 (hX _) _) (hH aux_sym_10537))
          (prod_of_mvpoly_lem_2 _ _ fun f _ => hH (aux_sym_6562 f))) (prod_of_mvpoly_lem_2 _ _ fun f _ => aux_lem_8754 (hX _) (hX _))) (hX _)))
        (aux_lem_27481 (aux_lem_8754 (hX _) (sum_of_mvpoly_lem_2 _ _ fun f _ =>
            aux_lem_8754 (aux_lem_8754 (hX _) (aux_lem_9332 (hX _) _)) (hH (h_step_38355 f))))
          (aux_lem_8754 (hX _) (sum_of_mvpoly_lem_2 _ _ fun f _ =>
            aux_lem_8754 (aux_lem_8754 (hX _) (aux_lem_9332 (hX _) _)) (hH (h_step_38355 f))))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
    · refine aux_sym_6714 (le_trans ?_ hfin) (aux_lem_8754 (aux_lem_8754 (aux_lem_9332 (aux_lem_8754 (hX _) (hX _)) _)
        (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_9332 (hX _) _)
          (prod_of_mvpoly_lem_2 _ _ fun f _ => hH (aux_sym_6562 f))) (prod_of_mvpoly_lem_2 _ _ fun f _ => aux_lem_8754 (hX _) (hX _))) (hX _))
          (hX _)) (sum_of_mvpoly_lem_2 _ _ fun f _ => aux_lem_8754 (aux_lem_8754 (hX _) (aux_lem_9332 (hX _) _)) (hH (h_step_38355 f)))))
        (aux_lem_8754 (hX _) (hH (iZ _))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
end aux_sym_5167.V.aux_sym_7037.AuxNs207
