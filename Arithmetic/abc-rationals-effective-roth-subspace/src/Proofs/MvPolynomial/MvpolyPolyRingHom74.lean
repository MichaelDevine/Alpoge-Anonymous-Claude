import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.MvPolynomial.MvpolyPolyRingHomEq46

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

section Size
variable {ι : Type}

private def mvpolyCoeffSumDef_22 (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_mvpoly_lem_64 {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : mvpolyCoeffSumDef_22 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem le_of_mvpoly_lem_175 (P Q : MvPolynomial ι ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_64 support_add,
    coeff_sum_eq_of_mvpoly_lem_64 (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    coeff_sum_eq_of_mvpoly_lem_64 (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_le_of_mvpoly_finset_lem_10 {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_175 _ _).trans (by omega)

private theorem aux_lem_17249 (a : ι →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_22 (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_64 support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem le_of_mvpoly_lem_62 (P Q : MvPolynomial ι ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_10 _ _).trans
    (Finset.sum_le_sum fun b _ => (aux_lem_17249 _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [mvpolyCoeffSumDef_22, mvpolyCoeffSumDef_22, Finset.sum_mul_sum]

private theorem aux_sym_6714 {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : aux_sym_388 a P) (h : a ≤ b) :
    aux_sym_388 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem mvpoly_lem_83 (a : ℕ) : aux_sym_388 a (0 : MvPolynomial ι ℤ) := by
  simp [aux_sym_388]

private theorem mvpoly_lem_66 {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    aux_sym_388 a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (aux_lem_17249 (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this

private theorem aux_sym_413 : aux_sym_388 0 (1 : MvPolynomial ι ℤ) := by
  simpa using mvpoly_lem_66 (ι := ι) (a := 0) (n := 1) (by norm_num)

private theorem mvpoly_lem_226 (i : ι) : aux_sym_388 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := aux_lem_17249 (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)

private theorem aux_lem_16499 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : aux_sym_388 a P) : aux_sym_388 a (-P) := by
  simpa [aux_sym_388, support_neg, totalDegree_neg] using hP

private theorem aux_lem_8754 {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : aux_sym_388 a P)
    (hQ : aux_sym_388 b Q) : aux_sym_388 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_62 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem aux_lem_9332 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : aux_sym_388 a P) (k : ℕ) :
    aux_sym_388 (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using aux_sym_413
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact aux_lem_8754 ih hP

private theorem prod_of_mvpoly_lem_2 {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, aux_sym_388 (b i) (f i)) : aux_sym_388 (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_413
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact aux_lem_8754 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem sum_of_mvpoly_lem_2 {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, aux_sym_388 a (f i)) (hs : s.card ≤ 2 ^ c) : aux_sym_388 (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) := sum_le_of_mvpoly_finset_lem_10 _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs

private theorem aux_sym_10023 {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : aux_sym_388 a P) : aux_sym_388 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem aux_le_lem_8643 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : aux_sym_388 a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)

private theorem coeff_le_of_mvpoly_lem_32 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : aux_sym_388 a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2

end Size

section h_step_23099
variable {ι : Type}

private theorem of_mvpoly_poly_lem_7 {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : AuxNs4315 a q) (h : a ≤ b) : AuxNs4315 b q :=
  ⟨hq.1.trans h, fun k => aux_sym_6714 (hq.2 k) h⟩

private theorem poly_lem_107 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : aux_sym_388 a P) :
    AuxNs4315 a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, mvpoly_lem_83 _]

private theorem mvpoly_poly_lem_37 {a : ℕ} (h : 1 ≤ a) :
    AuxNs4315 a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [aux_sym_6714 aux_sym_413 (Nat.zero_le _), mvpoly_lem_83 _]

private theorem poly_of_mvpoly_lem_3 {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : AuxNs4315 a q) (j : ℕ) : AuxNs4315 (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine aux_lem_8754 (mvpoly_lem_66 ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact mvpoly_lem_83 _

private theorem coeff_aeval_of_mvpoly_lem_12 {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]

private theorem mvpoly_sum_le_lem_15 {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs

private theorem mvpoly_poly_le_lem_15 {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_aeval_of_mvpoly_lem_12]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := mvpoly_sum_le_lem_15 hs.1
  omega

private theorem poly_finset_mem_of_mvpoly_lem_3 {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : aux_sym_388 g τ)
    (hc : ∀ j, aux_sym_388 b (c j)) (hw : aux_sym_388 e w) :
    aux_sym_388 (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (mvpoly_poly_le_lem_15 τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact coeff_aeval_of_mvpoly_lem_12 τ c k
  refine sum_of_mvpoly_lem_2 _ (fun k _ => aux_lem_8754 ?_ (aux_sym_6714 (aux_lem_9332 hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine sum_of_mvpoly_lem_2 _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (aux_le_lem_8643 hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine aux_lem_8754 (mvpoly_lem_66 (coeff_le_of_mvpoly_lem_32 hτ hs')) (aux_sym_6714
    (prod_of_mvpoly_lem_2 _ fun j _ => aux_lem_9332 (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((mvpoly_sum_le_lem_15 hs').trans hτ.1)

end h_step_23099

section Cover
variable {γ σ ν ζ φ : Type}

private theorem option_injective_lem_2 :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))

private theorem of_mvpoly_lem_68 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : aux_sym_388 a P) :
    aux_sym_388 a (aux_sym_5760.aux_sym_8714 γ σ ν P) :=
  aux_sym_10023 option_injective_lem_2 hP

private theorem of_mvpoly_poly_lem_6 {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : AuxNs4315 a q) : aux_sym_388 (3 * a) (aux_sym_5760.mvpolyOptionEvalDef q) := by
  rw [aux_sym_5760.mvpolyOptionEvalDef, q.as_sum_range' (a + 1)
      (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine aux_sym_6714 (sum_of_mvpoly_lem_2 _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact aux_sym_6714 (aux_lem_8754 (of_mvpoly_lem_68 (hq.2 k)) (aux_lem_9332 (mvpoly_lem_226 _) k)) (by omega)

variable [Fintype φ] [DecidableEq φ]

private theorem of_card_lem_30 (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : AuxNs508.auxDef_1466 g 𝒜) (hτ : aux_sym_388 g τ) :
        AuxNs508.auxDef_1466 (40 * (g + 1) ^ 3)
            (aux_sym_5760.polyOptionDef 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), AuxNs4315 g q →
      ∀ j, aux_sym_388 (6 * g) (aux_sym_5760.mvpolyOptionEvalDef (Polynomial.hasseDeriv j q)) :=
    fun q hq j => aux_sym_6714 (of_mvpoly_poly_lem_6 (poly_of_mvpoly_lem_3 hq j)) (by omega)
  have hd : aux_sym_388 (6 * g) (aux_sym_5760.mvpolyOptionDef_16 𝒜) := by
    rw [aux_sym_5760.mvpolyOptionDef_16, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have h_step_7449 : aux_sym_388 (6 * g) (aux_sym_5760.mvpolyOptionEvalDef 𝒜.W) := aux_sym_6714 (of_mvpoly_poly_lem_6 hW)
      (by omega)
  have aux_sym_5406 : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, aux_sym_388 (6 * g) P → k ≤ g →
      aux_sym_388 (6 * g * g) (P ^ k) := fun hP hk =>
    aux_sym_6714 (aux_lem_9332 hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, aux_sym_388 (6 * g + 6 * g * g) (aux_sym_5760.mvpolyPolyOptionDef_3 𝒜 j) := fun j => by
    have h1 : aux_sym_388 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      aux_sym_6714 (aux_lem_9332 (aux_lem_16499 aux_sym_413) _) (by simp)
    unfold aux_sym_5760.mvpolyPolyOptionDef_3
    exact aux_sym_6714 (aux_lem_8754 (aux_lem_8754 h1 (hH _ hW _)) (aux_sym_5406 h_step_7449 (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      aux_sym_388 (12 * g * (g + 1)) (aux_sym_5760.mvpolyPolyOptionDef_3 𝒜 j * aux_sym_5760.mvpolyOptionDef_16 𝒜 ^ (j
          : ℕ)) := fun j =>
    aux_sym_6714 (aux_lem_8754 (hnum j) (aux_sym_5406 hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : aux_sym_388 (6 * g * g) (aux_sym_5760.mvpolyOptionDef_16 𝒜 ^ 𝒜.W.natDegree) := aux_sym_5406 hd hN
  have h_step_13495 : aux_sym_388 (18 * (g + 1) ^ 3) (aux_sym_5760.mvpolyPolyFinsetDef_11 𝒜 τ) := by
    rw [aux_sym_5760.mvpolyPolyFinsetDef_11]
    exact aux_sym_6714 (poly_finset_mem_of_mvpoly_lem_3 rfl hτ hc hw) (by nlinarith)
  have hm : (aux_sym_5760.mvpolyOptionAevalDef 𝒜 τ).natDegree ≤ g :=
    (mvpoly_poly_le_lem_15 τ
        fun j => aux_sym_5760.mvpolyPolyOptionDef_3 𝒜 j * aux_sym_5760.mvpolyOptionDef_16 𝒜 ^ (j : ℕ)).trans hτ.1
  have aux_sym_8200 : ∀ s : Finset φ, aux_sym_388 (6 * g * g) (∏ f ∈ s, aux_sym_5760.mvpolyOptionEvalDef (𝒜.β f)) :=
      fun s => by
    refine aux_sym_6714 (prod_of_mvpoly_lem_2 s fun f _ => of_mvpoly_poly_lem_6 (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have h_step_29826 : aux_sym_388 (6 * g * g) (aux_sym_5760.mvpolyOptionProdDef_3 𝒜) := aux_sym_8200 _
  have hK : aux_sym_5760.polyDef_193 𝒜 M ≤ 2 * g + 1 :=
      by unfold aux_sym_5760.polyDef_193; omega
  have h_step_2288 : ∀ k ≤ aux_sym_5760.polyDef_193 𝒜 M, aux_sym_388 (6 * g * (2 * g + 1))
      (aux_sym_5760.mvpolyOptionDef_16 𝒜 ^ k) := fun k hk =>
    aux_sym_6714 (aux_lem_9332 hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have h_step_44711 : aux_sym_388 g (aux_sym_5760.aux_sym_8714 γ σ ν 𝒜.D) := of_mvpoly_lem_68 hD
  refine ⟨?_, mvpoly_poly_lem_37 (by nlinarith), fun f w => poly_lem_107 ?_, fun f => poly_lem_107 ?_⟩
  · exact aux_sym_6714 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 h_step_44711 (h_step_2288 _ le_rfl)) h_step_29826) h_step_13495)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [aux_sym_5760.aux_sym_1435]
    · exact aux_sym_6714 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 h_step_44711
        (h_step_2288 _ (Nat.sub_le _ _))) h_step_29826) h_step_13495) (hnum j)) (by nlinarith)
    · exact aux_sym_6714 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 h_step_44711
        (h_step_2288 _ (Nat.sub_le _ _))) (aux_sym_8200 _)) h_step_13495) (hH _ (hβ f) j))
        (aux_sym_5406 (aux_lem_16499 h_step_7449) (by have := j.isLt; omega))) (by nlinarith)
    · exact aux_sym_6714 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754
        (h_step_2288 _ (Nat.sub_le _ _)) h_step_29826) h_step_13495) (hH _ (hz f i) j))
        (aux_sym_5406 (aux_lem_16499 h_step_7449) (by have := j.isLt; omega))) (by nlinarith)
    · exact aux_sym_6714 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 h_step_44711 (h_step_2288 _ le_rfl)) h_step_29826)
        (aux_lem_9332 hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact aux_sym_6714 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (h_step_2288 _ le_rfl) h_step_29826) h_step_13495)
      (of_mvpoly_poly_lem_6 (hβ f))) (by nlinarith)

end Cover

private theorem aux_le_lem_354 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (g : ℕ) :
    40 * (g + 1) ^ 3 ≤ G' g := by
  have aux_sym_8526 : id ≤ G := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h.1.2 b
  have h_step_256 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le aux_sym_8526 8 (G g)
  have hk : 9 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (show 3 ≤ a + 10 by omega) 2).trans' le_rfl
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 6 * (g + 2) ^ 3 := by gcongr <;> omega
    _ ≤ (g + 2) ^ 6 * (g + 2) ^ 3 := by gcongr; omega
    _ = (g + 2) ^ 9 := by ring
    _ ≤ (a + g + 2) ^ 9 := by gcongr; omega
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hk
    _ ≤ G g := h.1.2 g
    _ ≤ G^[9] g := h_step_256
    _ ≤ G' g := h.2 g

theorem AuxNs4522.aux_lem_6098 : AuxNs3273 AuxNs508.mvpolyPolyCardDef_8 := by
  intro a G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  classical
  obtain ⟨hD, hW, hz, hβ⟩ := of_card_lem_30 𝒜 M τ (by omega) h𝒜 hτ
  have hE := aux_le_lem_354 hG g
  exact ⟨aux_sym_5760.polyOptionDef 𝒜 M τ, ⟨aux_sym_6714 hD hE, of_mvpoly_poly_lem_7 hW hE,
    fun f i => of_mvpoly_poly_lem_7 (hz f i) hE, fun f => of_mvpoly_poly_lem_7 (hβ f) hE⟩,
    aux_sym_5760.aux_lem_1682 𝒜 M τ⟩

end aux_sym_4781.aux_sym_9190.AuxNs896
