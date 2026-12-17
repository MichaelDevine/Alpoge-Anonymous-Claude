import Proofs.NumberField.NumberFieldMvpolyPolyLe66
import Proofs.MvPolynomial.MvpolyPolyMatrix156

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs272
  aux_sym_5167.V.AuxNs6735
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)

namespace AuxNs2273

theorem aeval_eq_of_mvpoly_lem_241 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem aeval_eq_of_mvpoly_option_lem_11 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    mvpolyPolyEvalDef_14 c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [mvpolyPolyEvalDef_14, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [aux_sym_636]
  | add p q hp hq => simp [mvpolyPolyEvalDef_14, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvpolyPolyEvalDef_14, map_mul, Polynomial.eval₂_mul] at *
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
  have h := sum_of_mvpoly_lem_2 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => aux_sym_6714 (by omega)
      (aux_lem_8754 (aux_lem_9332 (mvpoly_lem_226 none) (g - k))
          (aux_sym_10023 (of_mvpoly_lem_212 hQ k) some))
  rw [Finset.card_range] at h
  exact aux_sym_6714 (by omega) h

theorem eq_zero_of_mvpoly_alg_hom_lem_4 {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : AuxNs1139 (aux_decl_31 c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : aux_sym_636 (algebraMap F K ∘ c) t f = 0) : aux_sym_636 c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      aux_sym_636 a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (aux_sym_636 a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [aux_sym_636, ψ]
      · cases i <;> simp [aux_sym_636, ψ]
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
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) = mvpolyPolyEvalDef_14 c x Θ p := by
  rw [← aeval_eq_of_mvpoly_option_lem_11, AlgEquiv.apply_symm_apply]

theorem aeval_of_mvpoly_lem_22 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        aux_sym_636 c x p := by
  rw [aeval_rename, aeval_eq_of_mvpoly_lem_241]
  rfl

theorem of_mvpoly_poly_lem_120 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : AuxNs4315 N p) :
    aux_sym_388 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  of_mvpoly_option_lem_9 (by rwa [AlgEquiv.apply_symm_apply])

theorem poly_of_mvpoly_lem {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : AuxNs4315 g W) :
    AuxNs4315 (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact mvpoly_lem_83 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact aux_lem_8754 (hW.2 (k + 1)) (mvpoly_lem_66
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem poly_of_mvpoly_lem_17 {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_step_52881 : W.Monic) (hW : mvpolyPolyEvalDef_14 c x ϑ W = 0)
    (aux_sym_2099 : mvpolyPolyCoeffDef c x ϑ W) : mvpolyPolyEvalDef_14 c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [h_step_52881.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [mvpolyPolyEvalDef_14] at hW
  have := aux_sym_2099 _ (Polynomial.degree_derivative_lt h_step_52881.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      h_step_52881.coeff_natDegree] at this
  simp [aux_sym_636] at this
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
    (h_step_4185 : mvpolyPolyEvalDef_14 c t ϑ W = 0) (aux_sym_2099 : mvpolyPolyCoeffDef c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : aux_sym_388 N b₁) (h₂ : aux_sym_388 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), aux_sym_388 (G N) D ∧
      aux_sym_388 (2 * G N + 1 + N) P ∧ aux_sym_636 c t D ≠ 0 ∧
      aux_sym_636 c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', aux_sym_2439, h_step_12378⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) h_step_52881 hW
    (of_mvpoly_option_lem_19 h₂) h_step_4185 aux_sym_2099 (by rwa [aeval_eq_of_mvpoly_option_lem_11])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      aux_lem_8754 (of_mvpoly_poly_lem_120 hb') h₁, aux_sym_2439, ?_⟩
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
    (hBA : ∀ l, mvpolyPolyEvalDef_14 c t ϑ B * x l = mvpolyPolyEvalDef_14 c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ}
    (hQ : aux_sym_388 g Q) :
    aux_sym_388 (10 * (g + 1) ^ 2) (aeval (auxDef_9520 B A) (mvpolyFinsetOptionDef_8 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (auxDef_9520 B A) (mvpolyFinsetOptionDef_8 Q g)) =
        mvpolyPolyEvalDef_14 c t ϑ B ^ g * aux_sym_636 c x Q := by
  constructor
  · refine aux_sym_6714 ?_ (aeval_of_mvpoly_lem_47 (of_mvpoly_lem_393 hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact aux_sym_6714 (by omega) (of_mvpoly_poly_lem_120 hB)
    · exact aux_sym_6714 (by omega) (aux_lem_8754 (of_mvpoly_poly_lem_120 hB) (mvpoly_lem_226 _))
    · exact aux_sym_6714 (by omega) (of_mvpoly_poly_lem_120 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (auxDef_9520 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (mvpolyPolyEvalDef_14 c t ϑ B) fun i =>
            mvpolyPolyEvalDef_14 c t ϑ B * Sum.elim c x i := by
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
    aeval (optionDef_25 c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = aux_sym_636 c x p := by
  rw [aeval_rename, aeval_eq_of_mvpoly_lem_241]
  rfl

theorem option_aeval_of_mvpoly_lem_10 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (optionDef_25 c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom
        (X (Sum.inr none))) =
      mvpolyPolyEvalDef_14 c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, mvpolyPolyEvalDef_14]
  congr 1
  · ext q
    · simp [aux_sym_636]
    · exact option_aeval_of_mvpoly_lem_13 c x Θ v (X _)
  · simp [optionDef_25]

theorem aeval_of_mvpoly_lem_24 {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (optionDef_25 c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l =>
        Sum.inr (some (co l))) p) =
      aux_sym_636 c (v ∘ co) p := by
  rw [aeval_rename, aeval_eq_of_mvpoly_lem_241]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem aux_le_lem_195 (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem aux_le_lem_8436 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end AuxNs2273
open AuxNs2273 in
theorem aux_lem_10687 : auxDef_3703 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      h_step_52881 hind hx0
    hnd h_step_4185 aux_sym_2099 h_step_14137 hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := aux_sym_636 c' x θ with aux_sym_4395
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, aux_sym_6142, h_step_15479, aux_sym_969⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := poly_of_mvpoly_lem_17 c' t ϑ h_step_52881 h_step_4185 aux_sym_2099
  let N₁ := 10 * (g + 1) ^ 2
  let aux_sym_907 : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, aux_sym_388 N₁ b₁ ∧
      aux_sym_388 N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have aux_sym_3753 : ∀ N, aux_sym_388 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using mvpoly_lem_66 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, aux_sym_388 N₁ p → aux_sym_907 (ev p) := fun p hp => ⟨p, 1, hp, aux_sym_3753 N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = mvpolyPolyEvalDef_14 c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aeval_of_mvpoly_poly_lem_2 c' t ϑ B)
  have h_step_27026 : aux_sym_388 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (aux_lem_9332 (of_mvpoly_poly_lem_120 hB) g)
  have aux_sym_8159 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_388 g Q → ∃ b, aux_sym_388 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * aux_sym_636 c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := aeval_of_mvpoly_poly_lem c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have h_step_45916 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ h_step_14137
  have h_step_9948 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_388 g Q → aux_sym_907 (aux_sym_636 c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := aux_sym_8159 Q hQ
    exact ⟨b, _, hb, h_step_27026, h_step_45916, hbe.symm⟩
  have hinv : ∀ y, aux_sym_907 y → y ≠ 0 → aux_sym_907 y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let aux_sym_3604 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have h_step_40429 : aux_sym_636 c' x aux_sym_3604 = ∏ i, t i := by simp [aux_sym_3604, aux_sym_636]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
      (fun f => aux_sym_636 c' x (num f) / aux_sym_636 c' x (den f)) ∪
    Finset.univ.image fun f => aux_sym_636 c' x (den f)) ∪
        {∏ i, t i, ϑ + k, (k : K), mvpolyPolyEvalDef_14 c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ aux_sym_907 y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (of_mvpoly_poly_lem_120 (hA l)),
        aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (of_mvpoly_poly_lem_120 hB), ?_, ?_⟩
      · exact (aeval_of_mvpoly_poly_lem_2 c' t ϑ B).trans_ne h_step_14137
      · exact (congrArg (· * x l) (aeval_of_mvpoly_poly_lem_2 c' t ϑ B)).trans
          ((hBA l).trans (aeval_of_mvpoly_poly_lem_2 c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, aux_sym_1930, aux_sym_6653⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := aux_sym_8159 _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := aux_sym_8159 _ hd
      refine ⟨div_ne_zero aux_sym_1930 aux_sym_6653, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero h_step_45916 aux_sym_6653, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, h_step_9948 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← h_step_40429]
      exact h_step_9948 aux_sym_3604 (aux_sym_6714 (by simp; omega)
          (prod_of_mvpoly_lem_2 Finset.univ _ fun i _ => mvpoly_lem_226 _))
    · refine ⟨h_step_15479, ?_⟩
      have := hconst (X none + C k) (aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (aux_lem_33424 (mvpoly_lem_226 none) (mvpoly_lem_66 (by simpa using aux_sym_969))))
      simpa [ev] using this
    · refine ⟨aux_sym_6142, ?_⟩
      have := hconst (C k) (aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (mvpoly_lem_66 (g := 1) (by simpa using aux_sym_969)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (of_mvpoly_poly_lem_120 (poly_of_mvpoly_lem hW)))
      rwa [aeval_of_mvpoly_poly_lem_2] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ aux_sym_907 y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have h_step_3901 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have h_step_49716 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have h_step_31419 : AuxNs4315 N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => aux_sym_6714 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      aux_sym_388 N₂ D ∧ aux_sym_388 N₂ P ∧ aux_sym_636 c' t D ≠ 0 ∧ aux_sym_636 c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, h_step_42762⟩ := aux_lem_21336 inverse c' t ϑ h_step_52881 h_step_31419 h_step_4185 aux_sym_2099 h₁
        h₂ h0 hy
    exact ⟨D, P, aux_sym_6714 (by omega) hD, hP, hD0, h_step_42762⟩
  choose D P hD hP hD0 h_step_42762 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have h_step_27451 : aux_sym_636 c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {aux_sym_636 c' t dl, (aux_sym_636 c' t dl)⁻¹}
  have h_step_5725 : ∀ y ∈ F, y ∈ F₀ ∨ y = aux_sym_636 c' t dl ∨ y = (aux_sym_636 c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have h_step_32963 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases h_step_5725 y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact h_step_27451
    · exact inv_ne_zero h_step_27451
  have h_step_29100 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases h_step_5725 y hy with h | rfl | rfl
    · exact h_step_32963 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := aux_sym_636 c' t dl) (b := (aux_sym_636 c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have h_step_16731 : ∀ f : {y // y ∈ F}, ∃ p, aux_sym_388 N₃ p ∧ aux_sym_636 c' t dl * f.1 = ev p := by
    intro f
    rcases h_step_5725 f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), aux_sym_6714 ?_
        (aux_lem_8754 (hP _) (aux_sym_10023 (prod_of_mvpoly_lem_2 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← h_step_42762, aeval_of_mvpoly_lem_22, map_prod, map_prod,
            ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), aux_sym_6714 ?_ (aux_sym_10023 (aux_lem_8754
        (prod_of_mvpoly_lem_2 Finset.univ _ fun f' _ => hD f')
            (prod_of_mvpoly_lem_2 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aeval_of_mvpoly_lem_22, h, map_mul]
    · refine ⟨1, aux_sym_3753 N₃, ?_⟩
      rw [h, mul_inv_cancel₀ h_step_27451, map_one]
  choose h_step_12454 h_step_34441 h_step_16731 using h_step_16731
  have aux_sym_9985 : ∀ y ∈ F₁, y ∈ F := fun y hy => h_step_32963 _ (h_step_3901 _ hy)
  have h_step_1664 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => h_step_29100 _ (aux_sym_9985 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, aux_sym_9985 _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨aux_sym_636 c' x (num f) / aux_sym_636 c' x (den f), aux_sym_9985 _ (by simp [F₁])⟩
  let aux_sym_3037 : Ψ → Φ := fun f => ⟨(aux_sym_636 c' x (den f))⁻¹, h_step_1664 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, aux_sym_9985 _ (by simp [F₁])⟩
  let aux_sym_6198 : Φ := ⟨ϑ + k, aux_sym_9985 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, aux_sym_9985 _ (by simp [F₁])⟩
  let aux_sym_6682 : Φ := ⟨(aux_sym_636 c' t dl)⁻¹, by simp [F]⟩
  let aux_sym_3644 : Φ := ⟨(mvpolyPolyEvalDef_14 c' t ϑ (Polynomial.derivative W))⁻¹, h_step_1664 (by simp [F₁])⟩
  let 𝓜 : AuxNs400 γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (h_step_12454 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, h_step_29100 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      aux_sym_4184 := fun _ => pt
      monic := ⟨h_step_52881, fun _ => Polynomial.monic_one⟩
      aux_sym_8621 := fun _ => Nat.zero_le _
      aux_sym_10494 := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, aux_sym_636 c' t 𝓜.dl * f.1 = mvpolyPolyEvalDef_14 c' t ϑ (𝓜.el f) := fun f =>
    (h_step_16731 f).trans (aeval_eq_of_mvpoly_option_lem_11 c' t ϑ (h_step_12454 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AuxNs1139 (aux_decl_31 c) c'' → IsUnit (aux_sym_636 c'' T 𝓜.dl) → mvpolyPolyEvalDef_14 c'' T Θ 𝓜.W = 0 →
      (∀ f, aux_sym_636 c'' T 𝓜.dl * v' f = mvpolyPolyEvalDef_14 c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (optionDef_25 c' t ϑ Subtype.val) H = 0 →
        aeval (optionDef_25 c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ aux_sym_6589 H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' h_step_52881 aux_sym_2099 h_step_4185 hgen
      (fun f hf => eq_zero_of_mvpoly_alg_hom_lem_4 c t hind c'' T hc hf) hu hΘ aux_sym_6589 H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let aux_sym_7815 : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have h_step_40667 : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AuxNs1139 (aux_decl_31 c) c'' → IsUnit (aux_sym_636 c'' T 𝓜.dl) → mvpolyPolyEvalDef_14 c'' T Θ 𝓜.W = 0 →
      (∀ f, aux_sym_636 c'' T 𝓜.dl * v' f = mvpolyPolyEvalDef_14 c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ aux_sym_6589 i
    have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [optionDef_25, co, t])
    simpa [optionDef_25, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AuxNs1139 (aux_decl_31 c) c'' → IsUnit (aux_sym_636 c'' T 𝓜.dl) → mvpolyPolyEvalDef_14 c'' T Θ 𝓜.W = 0 →
      (∀ f, aux_sym_636 c'' T 𝓜.dl * v' f = mvpolyPolyEvalDef_14 c'' T Θ (𝓜.el f)) →
      v' aux_sym_3644 * mvpolyPolyEvalDef_14 c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ aux_sym_6589
    have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589 (X (Sum.inr (some aux_sym_3644)) * aux_sym_7815 - 1) (by
      rw [map_sub, map_mul, map_one, option_aeval_of_mvpoly_lem_10, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, option_aeval_of_mvpoly_lem_10, aeval_X, sub_eq_zero] at h
  have aux_sym_8590 : mvpolyPolyIdealDef_4 𝓜 (aux_decl_31 c) := by
    intro S _ c'' T Θ v' hc hu hΘ aux_sym_6589
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ aux_sym_6589), fun f => ?_,
      h_step_40667 S c'' T Θ v' hc hu hΘ aux_sym_6589, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [optionDef_25, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [optionDef_25, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589 (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [optionDef_25, pt])
      simpa [optionDef_25, sub_eq_zero] using h
  have complete : mvpolyPolyIdealDef_6 𝓜 (aux_decl_31 c) := by
    refine ⟨aux_sym_6198, sa', aux_sym_6682, aux_sym_3644, fun S _ c'' T Θ v' hc hu hΘ aux_sym_6589 =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ aux_sym_6589⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589
          (X (Sum.inr (some aux_sym_6198)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [optionDef_25, aux_sym_6198, sa'])
      simpa [optionDef_25, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589 (X (Sum.inr (some aux_sym_6682)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, option_aeval_of_mvpoly_lem_13, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h_step_27451))
      rwa [map_sub, map_mul, map_one, option_aeval_of_mvpoly_lem_13, aeval_X, sub_eq_zero] at h
  have h_step_25479 := aux_le_lem_253 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := h_step_25479 b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (h_step_25479 g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have aux_sym_4030 : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have aux_sym_8385 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (aux_le_lem_195 g) ((h_step_25479 g).trans (h12.trans (h23.trans aux_sym_4030)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := aux_le_lem_8436 _
    exact e1.trans (e2.trans ((h_step_25479 _).trans aux_sym_4030))
  have bounded : AuxNs4843 (G^[4] g) 𝓜 := by
    refine ⟨?_, aux_sym_6714 ((?_ : _ ≤ N₃).trans hN₃) (prod_of_mvpoly_lem_2 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => aux_sym_6714 (by omega) (hW.2 j)⟩,
      fun f => of_mvpoly_option_lem_19 (aux_sym_6714 hN₃ (h_step_34441 f)), fun _ => mvpoly_lem_83 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨aux_sym_8590, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 h_step_27451, h_step_4185, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, aux_sym_6589⟩
  refine ⟨funext (h_step_40667 S c'' T Θ v' hc hu hΘ aux_sym_6589), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589 (X (Sum.inr (some (aux_sym_3037 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aeval_of_mvpoly_lem_24, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aeval_of_mvpoly_lem_24, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ aux_sym_6589
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aeval_of_mvpoly_lem_24, aeval_of_mvpoly_lem_24, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aeval_of_mvpoly_lem_24, aeval_of_mvpoly_lem_24, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ aux_sym_6589 (rename ρ h)
        (by rw [aeval_of_mvpoly_lem_24]; exact hh)
    rwa [aeval_of_mvpoly_lem_24] at h'

end aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892
