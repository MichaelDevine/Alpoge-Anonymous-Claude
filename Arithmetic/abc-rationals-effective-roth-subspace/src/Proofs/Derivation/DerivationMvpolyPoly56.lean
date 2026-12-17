import Proofs.MvPolynomial.MvpolyPolyFinset27
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892.AuxNs1406
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896

def aux_sym_3637 {τ σ F : Type} [CommRing F] (w : τ → F) :
    MvPolynomial (τ ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F :=
  aeval (Sum.elim (fun k => C (w k)) X)

theorem eq_of_mvpoly_lem_242 {τ σ F : Type} [CommRing F] (w : τ → F) (R : MvPolynomial (τ ⊕ σ) ℤ) :
    AuxNs3157.AuxNs47.subst w R = aux_sym_3637 w R := rfl

def aux_sym_7162 {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    MvPolynomial (τ ⊕ σ) ℤ :=
  ∑ α : Q.support, X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) 1

theorem aeval_eq_of_mvpoly_alg_hom_lem_23 {τ σ F S : Type} [CommRing F] [CommRing S] [Algebra F S]
    (Q : MvPolynomial σ F)
    (p : Q.support → τ) (φ : τ ⊕ σ → S) (hφ : ∀ α, φ (Sum.inl (p α)) = algebraMap F S (Q.coeff α)) :
    aeval φ (aux_sym_7162 Q p) = aeval (φ ∘ Sum.inr) Q := by
  classical
  conv_rhs => rw [Q.as_sum]
  rw [aux_sym_7162, map_sum, map_sum, ← Finset.sum_coe_sort Q.support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, hφ, aeval_monomial, aeval_monomial,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp

theorem eq_of_mvpoly_coeff_lem {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ)
    (w : τ → F)
    (hw : ∀ α, w (p α) = Q.coeff α) : aux_sym_3637 w (aux_sym_7162 Q p) = Q := by
  have h := aeval_eq_of_mvpoly_alg_hom_lem_23 (S := MvPolynomial σ F) Q p (Sum.elim (fun k => C (w k)) X)
    (fun α => by simp [hw, MvPolynomial.algebraMap_eq])
  simp only [Function.comp_def, Sum.elim_inr, aeval_X_left_apply] at h
  rw [aux_sym_3637]
  convert h using 3 <;> exact Subsingleton.elim _ _

theorem of_mvpoly_lem_147 {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    aux_sym_388 (Q.totalDegree + 1 + Q.support.card) (aux_sym_7162 Q p) := by
  classical
  have hm : ∀ α : Q.support, aux_sym_388 Q.totalDegree
      (monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) (1 : ℤ) : MvPolynomial (τ ⊕ σ) ℤ) := by
    intro α
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact le_totalDegree α.2
    · change AuxNs3157.AuxNs210.AuxNs3435.mvpolyCoeffSumDef_18 _ ≤ _
      rw [AuxNs3157.AuxNs210.AuxNs3435.aux_lem_10125]
      simpa using Nat.one_le_two_pow
  have h := AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 (σ := τ ⊕ σ) (g := 1 + Q.totalDegree)
      Finset.univ
    (fun α : Q.support => X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ))
        (1 : ℤ))
    (fun α _ => AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754
        (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _) (hm α))
  simpa [aux_sym_7162, Finset.card_univ, Fintype.card_coe, add_comm] using h

theorem coeff_aeval_eq_of_mvpoly_lem_4 {π σ F : Type} [CommRing F] (w : π → F) (R : MvPolynomial (π ⊕ σ) ℤ)
    (β : σ →₀ ℕ) :
    (aux_sym_3637 w R).coeff β = aeval w ((sumAlgEquiv ℤ σ π (rename Sum.swap R)).coeff β) := by
  have h : (aux_sym_3637 w : MvPolynomial (π ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F).toRingHom =
      (map (aeval w).toRingHom).comp ((sumAlgEquiv ℤ σ π).toRingHom.comp
          (rename Sum.swap).toRingHom) := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | i <;> simp [aux_sym_3637, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  have := congrArg (fun f => (f R).coeff β) h
  simpa [coeff_map] using this

theorem mvpoly_aeval_lem_20 {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (f : σ → MvPolynomial σ' A) (i : σ) (i' : σ')
    (hf : ∀ j, pderiv i' (f j) = if j = i then 1 else 0)
    (P : MvPolynomial σ R) : pderiv i' (aeval f P) = aeval f (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hf, Derivation.leibniz, pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X, Pi.single_apply]
    split_ifs <;> simp [mul_comm]

theorem mvpoly_aeval_le_lem_16 {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (f : σ → MvPolynomial σ' A) (hf : ∀ j, (f j).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simpa [Finsupp.sum] using le_totalDegree hα

theorem card_le_of_mvpoly_lem_13 {σ F : Type} [Fintype σ] [CommRing F] (Q : MvPolynomial σ F) :
    Q.support.card ≤ (Q.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have h : Fintype.card Q.support ≤ Fintype.card (σ → Fin (Q.totalDegree + 1)) :=
    Fintype.card_le_of_injective (fun α i => ⟨(α : σ →₀ ℕ) i,
      Nat.lt_succ_of_le ((monomial_le_degreeOf i α.2).trans (degreeOf_le_totalDegree Q i))⟩)
      (fun α β h => Subtype.ext (Finsupp.ext fun i => by simpa using congrFun h i))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

def aux_sym_131 {τ : Type} {s : ℕ} (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ (τ ⊕ Fin s) (rename (Sum.elim (fun k => some (Sum.inl k))
      (Option.map Sum.inr)) R)

theorem of_mvpoly_option_lem_25 {τ : Type} {s g : ℕ} {R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ}
    (hR : aux_sym_388 g R) :
    AuxNs4315 g (aux_sym_131 R) :=
  AuxNs3157.AuxNs210.AuxNs3435.of_mvpoly_option_lem_19
      (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 hR _)

theorem mvpoly_alg_hom_of_option_lem {τ F : Type} [CommRing F] {s : ℕ} (w : τ → F)
    (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    (aux_sym_131 R).map (aux_sym_3637 w : MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial
      (Fin s) F).toRingHom = optionEquivLeft F (Fin s) (aux_sym_3637 w R) := by
  have h : (Polynomial.mapRingHom (aux_sym_3637 w :
      MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom).comp
      ((optionEquivLeft ℤ (τ ⊕ Fin s)).toRingHom.comp (rename (Sum.elim (fun k => some (Sum.inl k))
        (Option.map Sum.inr))).toRingHom) =
      (optionEquivLeft F (Fin s)).toRingHom.comp (aux_sym_3637 w).toRingHom := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | (_ | i) <;> simp [aux_sym_3637, optionEquivLeft_X_none, optionEquivLeft_X_some,
        optionEquivLeft_C]
  exact RingHom.congr_fun h R

end aux_sym_4781.aux_sym_9190.aux_sym_2892.AuxNs1406

namespace aux_sym_4781.aux_sym_9190.aux_sym_2892.AuxNs1406
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896

theorem aux_eq_lem_16572 {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F)
    (t : Fin s → K) :
    aux_sym_416 (algebraMap F K ∘ c') t = (aeval t).toRingHom.comp
      (aux_sym_3637 c' : MvPolynomial (γ' ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom :=
  ringHom_ext (fun r => by simp [aux_sym_416])
      (fun i => by rcases i with k | i <;> simp [aux_sym_416, aux_sym_3637])

theorem aeval_eval_of_mvpoly_lem_8 {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}
    (t : Fin s → K) (y : K)
    (Q : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) Q).eval₂ (aeval t).toRingHom y =
        aeval (fun o : Option (Fin s) => o.elim y t) Q := by
  have h : (Polynomial.eval₂RingHom (aeval t).toRingHom y).comp
      (optionEquivLeft F (Fin s)).toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim y t)).toRingHom :=
    ringHom_ext (fun r => by simp [optionEquivLeft_C])
      (fun i => by rcases i with _ | i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some])
  exact RingHom.congr_fun h Q

def aux_sym_226 {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.C (q.coeff k * ℓ ^ (D - k)) * Polynomial.X ^ k

theorem coeff_lem_17 {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) (k : ℕ) :
    (aux_sym_226 ℓ D q).coeff k = if k ≤ D then q.coeff k * ℓ ^ (D - k) else 0 := by
  rw [aux_sym_226, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem poly_le_lem_184 {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) :
    (aux_sym_226 ℓ D q).natDegree ≤ D :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem finset_coeff_eq_of_poly_lem_9 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ℓ : R) (D : ℕ)
    (q : Polynomial R)
    (y : S) : (aux_sym_226 ℓ D q).eval₂ f (f ℓ * y) = f ℓ ^ D * ∑ k ∈ Finset.range (D + 1),
        f (q.coeff k) * y ^ k := by
  rw [aux_sym_226, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow,
    ← pow_sub_mul_pow (f ℓ) hk]
  ring

theorem of_mvpoly_poly_lem_117 {σ : Type} {m D : ℕ} {ℓ : MvPolynomial σ ℤ}
    {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : AuxNs4315 m q) (hℓ : aux_sym_388 m ℓ) : AuxNs4315 (D + m + D * m) (aux_sym_226 ℓ D q) := by
  refine ⟨(poly_le_lem_184 ℓ D q).trans (by omega), fun k => ?_⟩
  rw [coeff_lem_17]
  split_ifs with hk
  · refine AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 ?_ (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754
      (hq.2 k) (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 hℓ (D - k)))
    have := Nat.mul_le_mul_right m (Nat.sub_le D k)
    linarith
  · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _

theorem poly_of_mvpoly_lem_15 {σ : Type} {m d : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : AuxNs4315 m p)
    (hd : d ≤ m) : AuxNs4315 (m + 1) (Polynomial.X ^ d + p) := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by have := hp.1; omega)), fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  refine AuxNs3157.AuxNs210.AuxNs3435.aux_lem_33424 ?_ (hp.2 k)
  split_ifs
  · simpa using AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (σ := σ) (g := m) (m := 1)
      (by simpa using Nat.one_le_two_pow)
  · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 m

theorem alg_hom_of_mvpoly_poly_lem_3 {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F)
    (t : Fin s → K)
    (h_step_41793 : K) (ℓ : MvPolynomial (γ' ⊕ Fin s) ℤ) (d : ℕ)
    (W : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
    (hW : W.degree = d) (hℓ : aux_sym_3637 c' ℓ ≠ 0)
    (aux_sym_2099 : ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < d →
      b.eval₂ (aeval t).toRingHom h_step_41793 = 0 → b = 0) :
    aux_sym_4781.AuxNs6735.mvpolyPolyCoeffDef (algebraMap F K ∘ c') t (aux_sym_416 (algebraMap F K ∘ c') t ℓ * h_step_41793)
        W := by
  intro a ha hav k
  by_cases h0 : a = 0
  · simp [h0]
  have he := aux_eq_lem_16572 c' t
  have aux_sym_5150 : a.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (hW ▸ ha)
  have hb : ((a.map (aux_sym_3637 c').toRingHom).comp
      (Polynomial.C (aux_sym_3637 c' ℓ) * Polynomial.X)).natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_comp_le) ?_
    have h1 : (Polynomial.C (aux_sym_3637 c' ℓ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have h2 : (a.map (aux_sym_3637 c').toRingHom).natDegree ≤ a.natDegree :=
        Polynomial.natDegree_map_le
    calc (a.map (aux_sym_3637 c').toRingHom).natDegree *
          (Polynomial.C (aux_sym_3637 c' ℓ) * Polynomial.X).natDegree
        ≤ a.natDegree * 1 := Nat.mul_le_mul h2 h1
      _ < d := by simpa using aux_sym_5150
  have aux_sym_398 : ((a.map (aux_sym_3637 c').toRingHom).comp
      (Polynomial.C (aux_sym_3637 c' ℓ) * Polynomial.X)).eval₂
      (aeval t).toRingHom h_step_41793 = 0 := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_map]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have h1 : (aeval t).toRingHom (aux_sym_3637 c' ℓ) = aux_sym_416 (algebraMap F K ∘ c') t ℓ := by
      rw [he]; rfl
    rw [h1, ← he]
    exact hav
  rcases Polynomial.comp_eq_zero_iff.mp (aux_sym_2099 _ hb aux_sym_398) with h | ⟨_, h⟩
  · have h1 := congrArg (fun q => q.coeff k) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [he]
    change (aeval t) ((aux_sym_3637 c').toRingHom (a.coeff k)) = 0
    rw [h1, map_zero]
  · have h1 := congrArg (fun q => q.coeff 1) h
    simp at h1
    exact absurd h1 hℓ

end aux_sym_4781.aux_sym_9190.aux_sym_2892.AuxNs1406

namespace aux_sym_4781.aux_sym_9190.aux_sym_2892.AuxNs1406
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896

theorem mvpoly_lem_59 {τ σ F : Type} [CommRing F] [DecidableEq σ] (w : τ → F) (i : σ)
    (R : MvPolynomial (τ ⊕ σ) ℤ) : pderiv i (aux_sym_3637 w R) =
        aux_sym_3637 w (pderiv (Sum.inr i) R) := by
  classical
  refine mvpoly_aeval_lem_20 _ (Sum.inr i) i (fun j => ?_) R
  rcases j with k | j
  · simp
  · simp [pderiv_X, Pi.single_apply]

def aux_sym_2054 {τ ι : Type} {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ →ₐ[ℤ] MvPolynomial (τ ⊕ Option (Fin s)) ℤ :=
  aeval (Sum.elim (fun k => X (Sum.inl k))
      (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o))))

def aux_sym_8612 {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (ι ⊕ Option (Fin s)) F →ₐ[F] MvPolynomial (Option (Fin s)) F :=
  aeval (Sum.elim (fun l => C (μ l : F)) X)

theorem eq_of_mvpoly_option_lem_13 {τ ι F : Type} [CommRing F] {s : ℕ} (w : τ → F) (μ : ι → ℕ)
    (R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ) :
    aux_sym_3637 w (aux_sym_2054 μ R) = aux_sym_8612 μ (aux_sym_3637 w R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp [aux_sym_3637, aux_sym_2054, aux_sym_8612]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    rcases i with k | l | o <;> simp [aux_sym_3637, aux_sym_2054, aux_sym_8612]

theorem mvpoly_le_of_option_lem_11 {ι F : Type} [Field F] {s : ℕ} (μ : ι → ℕ)
    (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    (aux_sym_8612 μ R).totalDegree ≤ R.totalDegree :=
  mvpoly_aeval_le_lem_16 _ (fun j => by
    rcases j with l | o
    · exact (totalDegree_C _).le.trans zero_le_one
    · exact (totalDegree_X o).le) R

theorem mvpoly_eq_of_option_lem {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ)
    (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv none (aux_sym_8612 μ R) = aux_sym_8612 μ (pderiv (Sum.inr none) R) := by
  classical
  refine mvpoly_aeval_lem_20 _ (Sum.inr none) none (fun j => ?_) R
  rcases j with l | o
  · simp
  · simp [pderiv_X, Pi.single_apply]

theorem mvpoly_le_lem_99 {σ F : Type} [Field F] {V W : MvPolynomial σ F} (hW : W ≠ 0)
    (h : V ∣ W) :
    V.totalDegree ≤ W.totalDegree := by
  obtain ⟨q, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hW) (right_ne_zero_of_mul hW)]
  omega

theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : AuxNs4315 g q)
    (hg : g ≤ g') : AuxNs4315 g' q :=
  ⟨h.1.trans hg, fun k => AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 hg (h.2 k)⟩

theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (σ := σ) (g := g) (m := 1)
      (by simpa using Nat.one_le_two_pow)

end aux_sym_4781.aux_sym_9190.aux_sym_2892.AuxNs1406
