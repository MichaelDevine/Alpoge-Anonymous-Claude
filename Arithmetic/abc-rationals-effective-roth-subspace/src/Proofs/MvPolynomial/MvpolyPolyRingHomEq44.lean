import Proofs.NumberField.NumberFieldMvpolyPoly114
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.aux_sym_2892
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896
open Fintype (card)

namespace AuxNs2273

theorem aeval_eq_of_mvpoly_lem_241 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_416 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem aeval_eq_of_mvpoly_option_lem_11 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    mvpolyPolyEvalDef_8 c x Θ (optionEquivLeft ℤ _ R) = aeval
        (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [mvpolyPolyEvalDef_8, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C,
        algebraMap_int_eq]
    simp [aux_sym_416]
  | add p q hp hq => simp [mvpolyPolyEvalDef_8, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvpolyPolyEvalDef_8, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, aeval_eq_of_mvpoly_lem_241]

theorem aeval_lem_22 {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P =
        d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

def mvpolyFinsetOptionDef_8 {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)

theorem aeval_eq_of_mvpoly_lem_170 {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ}
    (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (mvpolyFinsetOptionDef_8 Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [mvpolyFinsetOptionDef_8, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, aeval_lem_22 (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem of_mvpoly_lem_212 {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : aux_sym_388 g Q)
    (k : ℕ) :
    aux_sym_388 g (homogeneousComponent k Q) := by
  have hsub : (homogeneousComponent k Q).support ⊆ Q.support := fun m hm => by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · exact mem_support_iff.2 hm
    · exact absurd rfl hm
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hQ.1, le_trans ?_ hQ.2⟩
  calc ∑ a ∈ (homogeneousComponent k Q).support, ((homogeneousComponent k Q).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent k Q).support, (Q.coeff a).natAbs := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [coeff_homogeneousComponent]
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Q.support, (Q.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem of_mvpoly_lem_393 {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : aux_sym_388 g Q) :
    aux_sym_388 (3 * g + 1) (mvpolyFinsetOptionDef_8 Q g) := by
  have h := AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by omega)
      (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332
          (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 none) (g - k))
          (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (of_mvpoly_lem_212 hQ k) some))
  rw [Finset.card_range] at h
  exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by omega) h

theorem eq_zero_of_mvpoly_alg_hom_lem_4 {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : mvpolyIdealAevalDef_2 (aux_sym_4781.AuxNs6735.aux_decl_31 c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : aux_sym_416 (algebraMap F K ∘ c) t f = 0) : aux_sym_416 c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      aux_sym_416 a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (aux_sym_416 a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [aux_sym_416, ψ]
      · cases i <;> simp [aux_sym_416, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have aux_sym_5060 : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have h_step_10379 : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) aux_sym_5060
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) h_step_10379
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this

theorem aeval_of_mvpoly_poly_lem_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) =
        mvpolyPolyEvalDef_8 c x Θ p := by
  rw [← aeval_eq_of_mvpoly_option_lem_11, AlgEquiv.apply_symm_apply]

theorem aeval_of_mvpoly_lem_22 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        aux_sym_416 c x p := by
  rw [aeval_rename, aeval_eq_of_mvpoly_lem_241]
  rfl

theorem of_mvpoly_poly_lem_120 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : AuxNs4315 N p) :
    aux_sym_388 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  AuxNs3157.AuxNs210.AuxNs3435.of_mvpoly_option_lem_9 (by rwa [AlgEquiv.apply_symm_apply])

theorem poly_of_mvpoly_lem {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : AuxNs4315 g W) :
    AuxNs4315 (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (hW.2 (k + 1))
      (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem poly_of_mvpoly_lem_17 {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_step_52881 : W.Monic) (hW : mvpolyPolyEvalDef_8 c x ϑ W = 0)
    (aux_sym_2099 : aux_sym_4781.AuxNs6735.mvpolyPolyCoeffDef c x ϑ W) : mvpolyPolyEvalDef_8 c x ϑ (Polynomial.derivative W) ≠
        0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [h_step_52881.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [mvpolyPolyEvalDef_8] at hW
  have := aux_sym_2099 _ (Polynomial.degree_derivative_lt h_step_52881.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      h_step_52881.coeff_natDegree] at this
  simp [aux_sym_416] at this
  exact_mod_cast this

theorem aux_le_lem_253 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ aux_sym_6031 a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans
        (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem aux_lem_21336 {G : ℕ → ℕ} (inverse : AuxNs3634 G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h_step_52881 : W.Monic)
    (hW : AuxNs4315 N W)
    (h_step_4185 : mvpolyPolyEvalDef_8 c t ϑ W = 0) (aux_sym_2099 : aux_sym_4781.AuxNs6735.mvpolyPolyCoeffDef c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : aux_sym_388 N b₁) (h₂ : aux_sym_388 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), aux_sym_388 (G N) D ∧
      aux_sym_388 (2 * G N + 1 + N) P ∧ aux_sym_416 c t D ≠ 0 ∧
      aux_sym_416 c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', aux_sym_2439, h_step_12378⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) h_step_52881 hW
    (AuxNs3157.AuxNs210.AuxNs3435.of_mvpoly_option_lem_19 h₂) h_step_4185 aux_sym_2099
        (by rwa [aeval_eq_of_mvpoly_option_lem_11])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (of_mvpoly_poly_lem_120 hb') h₁, aux_sym_2439, ?_⟩
  rw [map_mul, aeval_of_mvpoly_poly_lem_2, h_step_12378, aeval_eq_of_mvpoly_option_lem_11, mul_assoc, hy]

def auxDef_9520 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))

theorem aeval_of_mvpoly_poly_lem {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : AuxNs4315 g B) (hA : ∀ l, AuxNs4315 g (A l))
    (hBA : ∀ l, mvpolyPolyEvalDef_8 c t ϑ B * x l = mvpolyPolyEvalDef_8 c t ϑ (A l)) {Q : MvPolynomial
        (γ ⊕ ι) ℤ}
    (hQ : aux_sym_388 g Q) :
    aux_sym_388 (10 * (g + 1) ^ 2) (aeval (auxDef_9520 B A) (mvpolyFinsetOptionDef_8 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (auxDef_9520 B A) (mvpolyFinsetOptionDef_8 Q g)) =
        mvpolyPolyEvalDef_8 c t ϑ B ^ g * aux_sym_416 c x Q := by
  constructor
  · refine AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 ?_
      (AuxNs3157.AuxNs210.AuxNs3435.aeval_of_mvpoly_lem_47 (of_mvpoly_lem_393 hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by omega) (of_mvpoly_poly_lem_120 hB)
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
        (by omega) (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (of_mvpoly_poly_lem_120 hB)
            (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _))
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
        (by omega) (of_mvpoly_poly_lem_120 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (auxDef_9520 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (mvpolyPolyEvalDef_8 c t ϑ B) fun i =>
            mvpolyPolyEvalDef_8 c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact aeval_of_mvpoly_poly_lem_2 c t ϑ B
      · simp only [auxDef_9520, Option.elim_some, Sum.elim_inl, map_mul, aeval_of_mvpoly_poly_lem_2,
            aeval_X]
      · simp only [auxDef_9520, Option.elim_some, Sum.elim_inr, aeval_of_mvpoly_poly_lem_2, hBA]
    rw [this, aeval_eq_of_mvpoly_lem_170 hQ.1, aeval_eq_of_mvpoly_lem_241]

theorem option_aeval_of_mvpoly_lem_13 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (aux_sym_4781.AuxNs6735.optionDef_25 c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) =
        aux_sym_416 c x p := by
  rw [aeval_rename, aeval_eq_of_mvpoly_lem_241]
  rfl

theorem option_aeval_of_mvpoly_lem_10 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (aux_sym_4781.AuxNs6735.optionDef_25 c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option
        Φ)).toRingHom
      (X (Sum.inr none))) = mvpolyPolyEvalDef_8 c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, mvpolyPolyEvalDef_8]
  congr 1
  · ext q
    · simp [aux_sym_416]
    · exact option_aeval_of_mvpoly_lem_13 c x Θ v (X _)
  · simp [aux_sym_4781.AuxNs6735.optionDef_25]

theorem aeval_of_mvpoly_lem_24 {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (aux_sym_4781.AuxNs6735.optionDef_25 c x Θ v) (rename (Sum.elim
        (fun j => Sum.inl (Sum.inl j)) fun l =>
      Sum.inr (some (co l))) p) = aux_sym_416 c (v ∘ co) p := by
  rw [aeval_rename, aeval_eq_of_mvpoly_lem_241]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem aux_le_lem_195 (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem aux_le_lem_8436 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end AuxNs2273
end aux_sym_4781.aux_sym_9190.aux_sym_2892
