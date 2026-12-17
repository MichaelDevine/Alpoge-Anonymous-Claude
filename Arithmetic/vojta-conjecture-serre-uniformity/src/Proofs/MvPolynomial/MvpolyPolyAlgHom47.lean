module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq11
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_5167.V aux_sym_5167.V.aux_sym_280 aux_sym_5167.V.aux_sym_280.AuxNs4006 MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18 le_of_mvpoly_lem_131 le_of_mvpoly_lem_84 prod_le_of_mvpoly_finset_lem_3 sum_le_of_mvpoly_finset_lem_16 aux_lem_10125
  mvpoly_eq_zero_lem_60 eq_of_mvpoly_lem_133)
open Fintype (card)

namespace AuxNs494

variable {κ : Type}

theorem aux_lem_27466 {g g' : ℕ} {P : MvPolynomial κ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_lem_8754 {a b : ℕ} {P Q : MvPolynomial κ ℤ} (hP : aux_sym_388 a P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_131 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem aux_lem_9332 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : aux_sym_388 a P) (k : ℕ) : aux_sym_388 (k * a) (P ^ k) :=
  ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (le_of_mvpoly_lem_84 P k).trans (by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hP.2 k)⟩

theorem prod_of_mvpoly_lem_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) (h : ι → ℕ)
    (hf : ∀ i ∈ s, aux_sym_388 (h i) (f i)) : aux_sym_388 (∑ i ∈ s, h i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact aux_lem_8754 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem sum_of_mvpoly_lem_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) {k : ℕ} (hf : ∀ i ∈ s, aux_sym_388 k (f i)) :
    aux_sym_388 (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (sum_le_of_mvpoly_finset_lem_16 s f).trans ?_⟩
  calc ∑ i ∈ s, mvpolyCoeffSumDef_18 (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ k * 2 ^ s.card := by rw [mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := (pow_add _ _ _).symm

theorem mvpoly_lem_66 {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : aux_sym_388 a (C m : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_C m).le.trans (Nat.zero_le _), by show mvpolyCoeffSumDef_18 (C m : MvPolynomial κ ℤ) ≤ _; rw [C_apply, aux_lem_10125]; exact h⟩

theorem mvpoly_lem_83 {a : ℕ} : aux_sym_388 a (0 : MvPolynomial κ ℤ) := by
  simpa using mvpoly_lem_66 (κ := κ) (a := a) (m := 0) (by simp)

theorem aux_sym_413 {a : ℕ} : aux_sym_388 a (1 : MvPolynomial κ ℤ) := by
  simpa using mvpoly_lem_66 (κ := κ) (a := a) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem mvpoly_lem_226 (i : κ) : aux_sym_388 1 (X i : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_X i).le, by show mvpolyCoeffSumDef_18 (X i : MvPolynomial κ ℤ) ≤ _; rw [X, aux_lem_10125]; norm_num⟩

theorem aux_lem_16499 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : aux_sym_388 a P) : aux_sym_388 a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, by show mvpolyCoeffSumDef_18 (-P) ≤ _; rw [eq_of_mvpoly_lem_133]; exact hP.2⟩

theorem aux_sym_10023 {τ : Type} (f : κ → τ) {a : ℕ} {P : MvPolynomial κ ℤ} (hP : aux_sym_388 a P) :
    aux_sym_388 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show mvpolyCoeffSumDef_18 (rename f P) ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, aux_lem_10125]


theorem poly_of_mvpoly_lem_3 {b : ℕ} {a : Polynomial (MvPolynomial κ ℤ)} (ha : AuxNs4315 b a) (j : ℕ) :
    AuxNs4315 (b + b) (Polynomial.hasseDeriv j a) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le a j).trans (by have := ha.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ b
  · have hc : (((k + j).choose j : ℕ) : MvPolynomial κ ℤ) = C (((k + j).choose j : ℕ) : ℤ) := by simp
    rw [hc]
    refine aux_lem_8754 (mvpoly_lem_66 ?_) (ha.2 _)
    rw [Int.natAbs_natCast]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := ha.1; omega), mul_zero]
    exact mvpoly_lem_83

theorem poly_lem_107 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : aux_sym_388 a P) : AuxNs4315 a (Polynomial.C P) :=
  ⟨by simp, fun k => by rw [Polynomial.coeff_C]; split_ifs; exacts [hP, mvpoly_lem_83]⟩

theorem mvpoly_poly_lem_37 {a : ℕ} (ha : 1 ≤ a) : AuxNs4315 a (Polynomial.X : Polynomial (MvPolynomial κ ℤ)) :=
  ⟨Polynomial.natDegree_X_le.trans ha, fun k => by
    rw [Polynomial.coeff_X]; split_ifs; exacts [aux_sym_413, mvpoly_lem_83]⟩

theorem aux_lem_7283 {a a' : ℕ} (h : a ≤ a') {p : Polynomial (MvPolynomial κ ℤ)} (hp : AuxNs4315 a p) :
    AuxNs4315 a' p :=
  ⟨hp.1.trans h, fun k => aux_lem_27466 h (hp.2 k)⟩

theorem aux_lem_21422 {a a' : ℕ} {α ι ω ψ : Type} {𝒞 : aux_sym_280 α ι ω ψ} (h : a ≤ a') (hC : AuxNs3237 a 𝒞) :
    AuxNs3237 a' 𝒞 :=
  ⟨aux_lem_27466 h hC.1, aux_lem_7283 h hC.2.1, fun f i => aux_lem_7283 h (hC.2.2.1 f i),
    fun f => aux_lem_7283 h (hC.2.2.2 f)⟩

variable {γ σ ν : Type}

theorem of_mvpoly_poly_lem_6 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b d : ℕ} (hd : a.natDegree ≤ d)
    (ha : ∀ k, aux_sym_388 b (a.coeff k)) : aux_sym_388 (b + d + (d + 1)) (mvpolyOptionEvalDef_2 a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) := by
  rw [mvpolyOptionEvalDef_2, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  have h := sum_of_mvpoly_lem_2 (Finset.range (d + 1))
    (fun k => aux_sym_362 γ σ ν (a.coeff k) * (X (.inr (.inr none)) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ k)
    (k := b + d) fun k hk => by
      have hk' := Finset.mem_range.1 hk
      refine aux_lem_27466 ?_ (aux_lem_8754 (aux_sym_10023 _ (ha k)) (aux_lem_9332 (mvpoly_lem_226 _) k))
      omega
  simpa using h

theorem mvpoly_option_of_poly_lem {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : AuxNs4315 b a) :
    aux_sym_388 (4 * b + 1) (mvpolyOptionEvalDef_2 a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  aux_lem_27466 (by omega) (of_mvpoly_poly_lem_6 ha.1 fun k => aux_lem_27466 (Nat.le_add_right b b) (ha.2 k))

theorem mvpoly_poly_lem_60 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : AuxNs4315 b a)
    (j : ℕ) : aux_sym_388 (4 * b + 1) (mvpolyOptionEvalDef_2 (Polynomial.hasseDeriv j a) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  aux_lem_27466 (by omega) (of_mvpoly_poly_lem_6 (d := b) ((Polynomial.natDegree_hasseDeriv_le a j).trans
    (by have := ha.1; omega)) (poly_of_mvpoly_lem_3 ha j).2)

theorem aux_lem_13351 {ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) {b : ℕ} (hW : AuxNs4315 b 𝒜.W) :
    aux_sym_388 (4 * b + 1) (auxDef_3598 𝒜) := by
  have h := mvpoly_poly_lem_60 (γ := γ) (σ := σ) (ν := ν) hW 1
  rwa [Polynomial.hasseDeriv_one'] at h

theorem of_mvpoly_lem_68 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : aux_sym_388 a P) : aux_sym_388 a (aux_sym_362 γ σ ν P) :=
  aux_sym_10023 _ hP


theorem mvpoly_poly_mem_lem_11 {ι : Type} [Fintype ι] (τ : MvPolynomial ι ℤ) (y : ι → MvPolynomial κ ℤ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)) =
      ∑ α ∈ τ.support, Polynomial.C (C (τ.coeff α) * ∏ j, y j ^ α j) * Polynomial.X ^ (∑ j, α j) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Polynomial.C_mul, map_prod]
  simp only [Polynomial.C_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h : (algebraMap ℤ (Polynomial (MvPolynomial κ ℤ))) (τ.coeff α) = Polynomial.C (C (τ.coeff α)) := by simp
  rw [h]
  ring

theorem sum_le_of_mvpoly_lem_4 {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {b : ℕ} (hτ : aux_sym_388 b τ)
    {α : ι →₀ ℕ} (hα : α ∈ τ.support) : ∑ j, α j ≤ b := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hτ.1

theorem mvpoly_poly_le_lem_12 {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} (y : ι → MvPolynomial κ ℤ) {b : ℕ}
    (hτ : aux_sym_388 b τ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)).natDegree ≤ b := by
  rw [mvpoly_poly_mem_lem_11]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (sum_le_of_mvpoly_lem_4 hτ hα)

theorem mvpoly_poly_lem_30 {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {y : ι → MvPolynomial κ ℤ} {b Y : ℕ}
    (hτ : aux_sym_388 b τ) (hy : ∀ j, aux_sym_388 Y (y j)) (k : ℕ) :
    aux_sym_388 (b + b * Y) ((MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ :
      Polynomial (MvPolynomial κ ℤ)).coeff k) := by
  have hq : ∀ α ∈ τ.support, aux_sym_388 (b * Y) (∏ j, y j ^ α j) := fun α hα => by
    refine aux_lem_27466 ?_ (prod_of_mvpoly_lem_2 Finset.univ _ (fun j => α j * Y) fun j _ => aux_lem_9332 (hy j) _)
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (sum_le_of_mvpoly_lem_4 hτ hα)
  rw [mvpoly_poly_mem_lem_11, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_), (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_⟩
  · split_ifs
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (hq α hα).1.trans (Nat.le_add_left _ _)
    · simp
  · calc ∑ α ∈ τ.support, mvpolyCoeffSumDef_18 (if k = ∑ j, α j then C (τ.coeff α) * ∏ j, y j ^ α j else 0)
        ≤ ∑ α ∈ τ.support, (τ.coeff α).natAbs * 2 ^ (b * Y) := Finset.sum_le_sum fun α hα => by
          split_ifs
          · refine (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul (le_of_eq ?_) (hq α hα).2)
            rw [C_apply, aux_lem_10125]
          · simp [mvpoly_eq_zero_lem_60]
      _ = mvpolyCoeffSumDef_18 τ * 2 ^ (b * Y) := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ b * 2 ^ (b * Y) := Nat.mul_le_mul_right _ hτ.2
      _ = 2 ^ (b + b * Y) := (pow_add _ _ _).symm

variable {ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

theorem poly_lem_113 {b : ℕ} (hW : AuxNs4315 b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    aux_sym_388 ((𝒜.W.natDegree - j) * (4 * b + 1)) (mvpolyPolyOptionDef_2 𝒜 j) := by
  have h := aux_lem_8754 (aux_lem_8754 (aux_lem_9332 (aux_lem_16499 (aux_sym_413 (κ := γ ⊕ (σ ⊕ Option ν)) (a := 0)))
    (𝒜.W.natDegree - j)) (mvpoly_poly_lem_60 hW (𝒜.W.natDegree - j)))
    (aux_lem_9332 (mvpoly_option_of_poly_lem (ν := ν) hW) (𝒜.W.natDegree - j - 1))
  refine aux_lem_27466 (le_of_eq ?_) h
  have hj := j.isLt
  calc _ = (1 + (𝒜.W.natDegree - j - 1)) * (4 * b + 1) := by ring
    _ = _ := by rw [show 1 + (𝒜.W.natDegree - j - 1) = 𝒜.W.natDegree - j by omega]

theorem poly_lem_14 {b : ℕ} (hW : AuxNs4315 b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    aux_sym_388 (𝒜.W.natDegree * (4 * b + 1)) (mvpolyPolyOptionDef_2 𝒜 j * auxDef_3598 𝒜 ^ (j : ℕ)) := by
  refine aux_lem_27466 (le_of_eq ?_) (aux_lem_8754 (poly_lem_113 𝒜 hW j) (aux_lem_9332 (aux_lem_13351 𝒜 hW) j))
  have hj := j.isLt
  rw [← add_mul, Nat.sub_add_cancel hj.le]

theorem poly_lem_145 {b Y A : ℕ} (hτ : aux_sym_388 b τ) (hy : ∀ j, aux_sym_388 Y (mvpolyPolyOptionDef_2 𝒜 j * auxDef_3598 𝒜 ^ (j : ℕ)))
    (hw : aux_sym_388 A (auxDef_3598 𝒜)) :
    aux_sym_388 (b + b * Y + b * (𝒜.W.natDegree * A) + (b + 1)) (mvpolyPolyFinsetDef_14 𝒜 τ) := by
  have hm : (mvpolyOptionAevalDef_13 𝒜 τ).natDegree ≤ b := mvpoly_poly_le_lem_12 _ hτ
  have h := sum_of_mvpoly_lem_2 (Finset.range ((mvpolyOptionAevalDef_13 𝒜 τ).natDegree + 1))
    (fun k => (mvpolyOptionAevalDef_13 𝒜 τ).coeff k * (auxDef_3598 𝒜 ^ 𝒜.W.natDegree) ^ ((mvpolyOptionAevalDef_13 𝒜 τ).natDegree - k))
    (k := b + b * Y + b * (𝒜.W.natDegree * A)) fun k _ => by
      refine aux_lem_27466 ?_ (aux_lem_8754 (mvpoly_poly_lem_30 hτ hy k) (aux_lem_9332 (aux_lem_9332 hw _) _))
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le _ k).trans hm)) _
  rw [Finset.card_range] at h
  exact aux_lem_27466 (by omega) h

theorem card_prod_mem_of_finset_lem_13 {b : ℕ} (hβ : ∀ f, AuxNs4315 b (𝒜.β f)) (s : Finset φ) :
    aux_sym_388 (s.card * (4 * b + 1)) (∏ f ∈ s, mvpolyOptionEvalDef_2 (𝒜.β f)) := by
  have h := prod_of_mvpoly_lem_2 s (fun f => mvpolyOptionEvalDef_2 (𝒜.β f)) (fun _ => 4 * b + 1) fun f _ => mvpoly_option_of_poly_lem (hβ f)
  simpa using h

theorem aux_lem_1077 (g : ℕ) :
    g + (2 * g + 1) * (4 * g + 1) + g * (4 * g + 1) + (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) +
      (4 * g + 1) + g * (4 * g + 1) ≤ 32 * (g + 1) ^ 3 := by
  nlinarith [Nat.zero_le g, Nat.zero_le (g * g), Nat.zero_le (g * g * g)]

variable [Fintype φ]

theorem of_card_lem_30 {g : ℕ} (hg : M + card φ ≤ g) (hS : AuxNs3237 g 𝒜) (hτ : aux_sym_388 g τ) :
    AuxNs3237 (32 * (g + 1) ^ 3) (aux_sym_363 𝒜 M τ) := by
  have hN : 𝒜.W.natDegree ≤ g := hS.2.1.1
  have hex : aux_sym_10904 𝒜 M ≤ 2 * g + 1 := by unfold aux_sym_10904; omega
  have hw := aux_lem_13351 𝒜 hS.2.1
  have hD : aux_sym_388 g (aux_sym_362 γ σ ν 𝒜.D) := of_mvpoly_lem_68 hS.1
  have hW : ∀ e ≤ aux_sym_10904 𝒜 M, aux_sym_388 ((2 * g + 1) * (4 * g + 1)) (auxDef_3598 𝒜 ^ e) := fun e he =>
    aux_lem_27466 (Nat.mul_le_mul_right _ (he.trans hex)) (aux_lem_9332 hw e)
  have hB : ∀ s : Finset φ, aux_sym_388 (g * (4 * g + 1)) (∏ f ∈ s, mvpolyOptionEvalDef_2 (𝒜.β f)) := fun s => by
    refine aux_lem_27466 (Nat.mul_le_mul_right _ ?_) (card_prod_mem_of_finset_lem_13 𝒜 hS.2.2.2 s)
    have := Finset.card_le_univ s
    omega
  have hT : aux_sym_388 (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) (mvpolyPolyFinsetDef_14 𝒜 τ) := by
    refine aux_lem_27466 ?_ (poly_lem_145 𝒜 τ hτ (poly_lem_14 𝒜 hS.2.1) hw)
    have h1 : 𝒜.W.natDegree * (4 * g + 1) ≤ g * (4 * g + 1) := Nat.mul_le_mul_right _ hN
    have h2 := Nat.mul_le_mul_left g h1
    omega
  have hU : aux_sym_388 (g * (g * (4 * g + 1))) ((auxDef_3598 𝒜 ^ 𝒜.W.natDegree) ^ (mvpolyOptionAevalDef_13 𝒜 τ).natDegree) := by
    refine aux_lem_27466 ?_ (aux_lem_9332 (aux_lem_9332 hw _) _)
    have hm : (mvpolyOptionAevalDef_13 𝒜 τ).natDegree ≤ g := mvpoly_poly_le_lem_12 _ hτ
    exact Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hN)
  have hV : ∀ j ≤ M, aux_sym_388 (g * (4 * g + 1)) ((-mvpolyOptionEvalDef_2 𝒜.W) ^ j) := fun j hj => by
    refine aux_lem_27466 (Nat.mul_le_mul_right _ ?_) (aux_lem_9332 (aux_lem_16499 (mvpoly_option_of_poly_lem hS.2.1)) j)
    omega
  have hC : ∀ j, aux_sym_388 (g * (4 * g + 1)) (mvpolyPolyOptionDef_2 𝒜 j) := fun j => by
    refine aux_lem_27466 (Nat.mul_le_mul_right _ ?_) (poly_lem_113 𝒜 hS.2.1 j)
    omega
  refine aux_lem_21422 (aux_lem_1077 g) ⟨?_, mvpoly_poly_lem_37 (by omega), fun f w => poly_lem_107 ?_,
    fun f => poly_lem_107 ?_⟩
  · refine aux_lem_27466 ?_ (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 hD (hW _ le_rfl)) (hB _)) hT)
    omega
  · rcases w with j | ⟨_ | i, j⟩ | u
    · refine aux_lem_27466 ?_
        (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 hD (hW _ (Nat.sub_le _ _))) (hB _)) hT) (hC j))
      omega
    · refine aux_lem_27466 ?_ (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 hD
        (hW _ (Nat.sub_le _ _))) (hB _)) hT) (mvpoly_poly_lem_60 (hS.2.2.2 f) j))
        (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine aux_lem_27466 ?_ (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (hW _ (Nat.sub_le _ _))
        (hB _)) hT) (mvpoly_poly_lem_60 (hS.2.2.1 f i) j)) (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine aux_lem_27466 ?_ (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 hD (hW _ le_rfl)) (hB _)) hU)
      omega
  · refine aux_lem_27466 ?_
      (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (hW _ le_rfl) (hB _)) hT) (mvpoly_option_of_poly_lem (hS.2.2.2 f)))
    omega


theorem aux_le_lem_1156 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 32 * (g + 1) ^ 3 ≤ G' g := by
  have hG := hL.1
  have h1 : g + 1 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.aux_sym_117 g) (by norm_num)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have h32 : 32 ≤ G^[3] g := hG.up (le_trans (by norm_num) (hG.aux_le_lem_4309 g)) (by norm_num)
  have hp : (g + 1) ^ 3 ≤ G^[3] g := hG.aux_sym_32 h1 h3
  exact hL.le (hG.aux_sym_351 h32 hp) (by norm_num)

end AuxNs494

theorem aux_lem_30188 : AuxNs494 := by
  intro G G' hL γ σ ν ζ φ _ _ 𝒜 M g τ hg hS hτ
  exact ⟨AuxNs4006.aux_sym_363 𝒜 M τ, AuxNs494.aux_lem_21422 (AuxNs494.aux_le_lem_1156 hL g)
    (AuxNs494.of_card_lem_30 𝒜 M τ (by omega) hS hτ), AuxNs4006.aux_lem_5792 𝒜 M τ⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs207
