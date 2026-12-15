import Proofs.PolynomialRings.CoreArithmeticNs1128NatDegLePart3
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart7

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518 Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs48
  Arithmetic2.V.ArtinGaloisNs3096
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

namespace PolynomialRingsNs726

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1348 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1328 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    mvpolyPolyDef_1352 c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [mvpolyPolyDef_1352, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [abelianHeightsDef_36]
  | add p q hp hq => simp [mvpolyPolyDef_1352, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvpolyPolyDef_1352, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, polynomial_rings_eq_of_mvpoly_poly_lem_1348]

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P =
        d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

def IsMvpolyPolyTotDegLePred16 {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_962 {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ}
    (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (IsMvpolyPolyTotDegLePred16 Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [IsMvpolyPolyTotDegLePred16, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, matrix_linear_eq_of_mvpoly_poly_lem_186 (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_572 {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded2 g Q)
    (k : ℕ) :
    Bounded2 g (homogeneousComponent k Q) := by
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

theorem polynomial_rings_prop_of_mvpoly_poly_lem_988 {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded2 g Q) :
    Bounded2 (3 * g + 1) (IsMvpolyPolyTotDegLePred16 Q g) := by
  have h := card_sum_mem_of_mvpoly_poly_lem_10 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega)
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 none) (g - k))
          (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (polynomial_rings_prop_of_mvpoly_poly_lem_572 hQ k) some))
  rw [Finset.card_range] at h
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) h

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_100 {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : MatrixLinearNs402 (primePrimeDef c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : abelianHeightsDef_36 (algebraMap F K ∘ c) t f = 0) : abelianHeightsDef_36 c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      abelianHeightsDef_36 a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (abelianHeightsDef_36 a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [abelianHeightsDef_36, ψ]
      · cases i <;> simp [abelianHeightsDef_36, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have h_step_hyp_11792 : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) mvpoly_poly_coeff_eq_lem_106
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) h_step_hyp_11792
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this

theorem polynomial_rings_eq_of_mvpoly_poly_lem_356 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) = mvpolyPolyDef_1352 c x Θ p := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1328, AlgEquiv.apply_symm_apply]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_378 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        abelianHeightsDef_36 c x p := by
  rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_1348]
  rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1116 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : PolynomialRingsNs1488 N p) :
    Bounded2 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  combinatorics_graph_prop_of_mvpoly_poly_lem_44 (by rwa [AlgEquiv.apply_symm_apply])

theorem poly_deriv_prop_of_mvpoly_lem {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : PolynomialRingsNs1488 g W) :
    PolynomialRingsNs1488 (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact mvpoly_poly_le_lem_90 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hW.2 (k + 1)) (mvpoly_poly_tot_deg_le_lem_60
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem poly_deriv_ne_zero_of_mvpoly_lem_12 {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_step_hyp_59764 : W.Monic) (hW : mvpolyPolyDef_1352 c x ϑ W = 0)
    (artin_galois_exists_of_submodule_matrix_lem : IsMvpolyPolyPropPred4 c x ϑ W) : mvpolyPolyDef_1352 c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [h_step_hyp_59764.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [mvpolyPolyDef_1352] at hW
  have := artin_galois_exists_of_submodule_matrix_lem _ (Polynomial.degree_derivative_lt h_step_hyp_59764.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      h_step_hyp_59764.coeff_natDegree] at this
  simp [abelianHeightsDef_36] at this
  exact_mod_cast this

theorem polynomial_rings_le_lem_54 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ coreArithmeticDef_1626 a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans
        (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem mvpoly_poly_ne_zero_lem_194 {G : ℕ → ℕ} (inverse : PolynomialRingsNs1234 G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h_step_hyp_59764 : W.Monic)
    (hW : PolynomialRingsNs1488 N W)
    (h_step_hyp_4764 : mvpolyPolyDef_1352 c t ϑ W = 0) (artin_galois_exists_of_submodule_matrix_lem : IsMvpolyPolyPropPred4 c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : Bounded2 N b₁) (h₂ : Bounded2 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded2 (G N) D ∧
      Bounded2 (2 * G N + 1 + N) P ∧ abelianHeightsDef_36 c t D ≠ 0 ∧
      abelianHeightsDef_36 c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', polynomial_rings_eq_lem_1442, h_step_hyp_14030⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) h_step_hyp_59764 hW
    (combinatorics_graph_prop_of_mvpoly_poly_lem_118 h₂) h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem (by rwa [polynomial_rings_eq_of_mvpoly_poly_lem_1328])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1116 hb') h₁, polynomial_rings_eq_lem_1442, ?_⟩
  rw [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_356, h_step_hyp_14030, polynomial_rings_eq_of_mvpoly_poly_lem_1328, mul_assoc, hy]

def artinGaloisDef_1110 {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_134 {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : PolynomialRingsNs1488 g B) (hA : ∀ l, PolynomialRingsNs1488 g (A l))
    (hBA : ∀ l, mvpolyPolyDef_1352 c t ϑ B * x l = mvpolyPolyDef_1352 c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ}
    (hQ : Bounded2 g Q) :
    Bounded2 (10 * (g + 1) ^ 2) (aeval (artinGaloisDef_1110 B A) (IsMvpolyPolyTotDegLePred16 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (artinGaloisDef_1110 B A) (IsMvpolyPolyTotDegLePred16 Q g)) =
        mvpolyPolyDef_1352 c t ϑ B ^ g * abelianHeightsDef_36 c x Q := by
  constructor
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (combinatorics_graph_prop_of_mvpoly_poly_lem_82 (polynomial_rings_prop_of_mvpoly_poly_lem_988 hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1116 hB)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1116 hB) (mvpoly_poly_inj_le_lem_8 _))
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1116 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (artinGaloisDef_1110 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (mvpolyPolyDef_1352 c t ϑ B) fun i =>
            mvpolyPolyDef_1352 c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact polynomial_rings_eq_of_mvpoly_poly_lem_356 c t ϑ B
      · simp only [artinGaloisDef_1110, Option.elim_some, Sum.elim_inl, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_356,
            aeval_X]
      · simp only [artinGaloisDef_1110, Option.elim_some, Sum.elim_inr, polynomial_rings_eq_of_mvpoly_poly_lem_356, hBA]
    rw [this, polynomial_rings_eq_of_mvpoly_poly_lem_962 hQ.1, polynomial_rings_eq_of_mvpoly_poly_lem_1348]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1236 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (mvpolyPolyDef_278 c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = abelianHeightsDef_36 c x p := by
  rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_1348]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_988 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (mvpolyPolyDef_278 c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom
        (X (Sum.inr none))) =
      mvpolyPolyDef_1352 c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, mvpolyPolyDef_1352]
  congr 1
  · ext q
    · simp [abelianHeightsDef_36]
    · exact polynomial_rings_eq_of_mvpoly_poly_lem_1236 c x Θ v (X _)
  · simp [mvpolyPolyDef_278]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_412 {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (mvpolyPolyDef_278 c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l =>
        Sum.inr (some (co l))) p) =
      abelianHeightsDef_36 c (v ∘ co) p := by
  rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_1348]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem polynomial_rings_le_lem_38 (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem polynomial_rings_le_lem_1530 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end PolynomialRingsNs726
open PolynomialRingsNs726 in
theorem polynomial_rings_eq_lem_2356 : IsPolynomialRingsEqPred378 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      h_step_hyp_59764 hind hx0
    hnd h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem h_step_hyp_16014 hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := abelianHeightsDef_36 c' x θ with val_fld_2606
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, core_arithmetic_exists_lem_758, h_step_hyp_17552, core_arithmetic_eq_lem_1694⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := poly_deriv_ne_zero_of_mvpoly_lem_12 c' t ϑ h_step_hyp_59764 h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem
  let N₁ := 10 * (g + 1) ^ 2
  let ArtinGaloisClosureNs : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, Bounded2 N₁ b₁ ∧
      Bounded2 N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have matrix_linear_le_lem_796 : ∀ N, Bounded2 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, Bounded2 N₁ p → ArtinGaloisClosureNs (ev p) := fun p hp => ⟨p, 1, hp, matrix_linear_le_lem_796 N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = mvpolyPolyDef_1352 c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (polynomial_rings_eq_of_mvpoly_poly_lem_356 c' t ϑ B)
  have h_log_hyp_264 : Bounded2 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_1116 hB) g)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g Q → ∃ b, Bounded2 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * abelianHeightsDef_36 c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_134 c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have h_ne_zero_hyp_1696 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ h_step_hyp_16014
  have h_step_hyp_11326 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g Q → ArtinGaloisClosureNs (abelianHeightsDef_36 c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 Q hQ
    exact ⟨b, _, hb, h_log_hyp_264, h_ne_zero_hyp_1696, hbe.symm⟩
  have hinv : ∀ y, ArtinGaloisClosureNs y → y ≠ 0 → ArtinGaloisClosureNs y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let MatrixLinearNs972 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have h_step_hyp_45786 : abelianHeightsDef_36 c' x MatrixLinearNs972 = ∏ i, t i := by simp [MatrixLinearNs972, abelianHeightsDef_36]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
      (fun f => abelianHeightsDef_36 c' x (num f) / abelianHeightsDef_36 c' x (den f)) ∪
    Finset.univ.image fun f => abelianHeightsDef_36 c' x (den f)) ∪
        {∏ i, t i, ϑ + k, (k : K), mvpolyPolyDef_1352 c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ ArtinGaloisClosureNs y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (polynomial_rings_prop_of_mvpoly_poly_lem_1116 (hA l)),
        witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (polynomial_rings_prop_of_mvpoly_poly_lem_1116 hB), ?_, ?_⟩
      · exact (polynomial_rings_eq_of_mvpoly_poly_lem_356 c' t ϑ B).trans_ne h_step_hyp_16014
      · exact (congrArg (· * x l) (polynomial_rings_eq_of_mvpoly_poly_lem_356 c' t ϑ B)).trans
          ((hBA l).trans (polynomial_rings_eq_of_mvpoly_poly_lem_356 c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, core_arithmetic_le_lem_1142, core_arithmetic_exists_lem_828⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 _ hd
      refine ⟨div_ne_zero core_arithmetic_le_lem_1142 core_arithmetic_exists_lem_828, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero h_ne_zero_hyp_1696 core_arithmetic_exists_lem_828, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, h_step_hyp_11326 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← h_step_hyp_45786]
      exact h_step_hyp_11326 MatrixLinearNs972 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by simp; omega)
          (prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun i _ => mvpoly_poly_inj_le_lem_8 _))
    · refine ⟨h_step_hyp_17552, ?_⟩
      have := hconst (X none + C k) (witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (polynomial_rings_prop_of_mvpoly_poly_lem_1126 (mvpoly_poly_inj_le_lem_8 none) (mvpoly_poly_tot_deg_le_lem_60 (by simpa using core_arithmetic_eq_lem_1694))))
      simpa [ev] using this
    · refine ⟨core_arithmetic_exists_lem_758, ?_⟩
      have := hconst (C k) (witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (mvpoly_poly_tot_deg_le_lem_60 (g := 1) (by simpa using core_arithmetic_eq_lem_1694)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (polynomial_rings_prop_of_mvpoly_poly_lem_1116 (poly_deriv_prop_of_mvpoly_lem hW)))
      rwa [polynomial_rings_eq_of_mvpoly_poly_lem_356] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ ArtinGaloisClosureNs y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have h_mem_hyp_340 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have h_card_le_hyp_378 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have h_le_hyp_8788 : PolynomialRingsNs1488 N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      Bounded2 N₂ D ∧ Bounded2 N₂ P ∧ abelianHeightsDef_36 c' t D ≠ 0 ∧ abelianHeightsDef_36 c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, h_eq_hyp_7458⟩ := mvpoly_poly_ne_zero_lem_194 inverse c' t ϑ h_step_hyp_59764 h_le_hyp_8788 h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem h₁
        h₂ h0 hy
    exact ⟨D, P, witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hD, hP, hD0, h_eq_hyp_7458⟩
  choose D P hD hP hD0 h_eq_hyp_7458 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have h_step_hyp_31108 : abelianHeightsDef_36 c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {abelianHeightsDef_36 c' t dl, (abelianHeightsDef_36 c' t dl)⁻¹}
  have h_mem_hyp_482 : ∀ y ∈ F, y ∈ F₀ ∨ y = abelianHeightsDef_36 c' t dl ∨ y = (abelianHeightsDef_36 c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have h_mem_hyp_2550 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases h_mem_hyp_482 y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact h_step_hyp_31108
    · exact inv_ne_zero h_step_hyp_31108
  have h_cont_hyp_136 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases h_mem_hyp_482 y hy with h | rfl | rfl
    · exact h_mem_hyp_2550 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := abelianHeightsDef_36 c' t dl) (b := (abelianHeightsDef_36 c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have h_le_hyp_4608 : ∀ f : {y // y ∈ F}, ∃ p, Bounded2 N₃ p ∧ abelianHeightsDef_36 c' t dl * f.1 = ev p := by
    intro f
    rcases h_mem_hyp_482 f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), witt_subspace_prop_of_mvpoly_poly_lem_190 ?_
        (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP _) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (prod_mem_of_mvpoly_poly_lem_12 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← h_eq_hyp_7458, polynomial_rings_eq_of_mvpoly_poly_lem_378, map_prod, map_prod,
            ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (polynomial_rings_prop_of_mvpoly_poly_lem_300
        (prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun f' _ => hD f')
            (prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [polynomial_rings_eq_of_mvpoly_poly_lem_378, h, map_mul]
    · refine ⟨1, matrix_linear_le_lem_796 N₃, ?_⟩
      rw [h, mul_inv_cancel₀ h_step_hyp_31108, map_one]
  choose h_step_hyp_14128 h_step_hyp_38972 h_le_hyp_4608 using h_le_hyp_4608
  have polynomial_rings_eq_lem_6720 : ∀ y ∈ F₁, y ∈ F := fun y hy => h_mem_hyp_2550 _ (h_mem_hyp_340 _ hy)
  have h_step_hyp_1918 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => h_cont_hyp_136 _ (polynomial_rings_eq_lem_6720 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, polynomial_rings_eq_lem_6720 _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨abelianHeightsDef_36 c' x (num f) / abelianHeightsDef_36 c' x (den f), polynomial_rings_eq_lem_6720 _ (by simp [F₁])⟩
  let has_deriv_eq_lem_26 : Ψ → Φ := fun f => ⟨(abelianHeightsDef_36 c' x (den f))⁻¹, h_step_hyp_1918 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, polynomial_rings_eq_lem_6720 _ (by simp [F₁])⟩
  let polynomialRingsDef_692 : Φ := ⟨ϑ + k, polynomial_rings_eq_lem_6720 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, polynomial_rings_eq_lem_6720 _ (by simp [F₁])⟩
  let artin_galois_le_lem_2234 : Φ := ⟨(abelianHeightsDef_36 c' t dl)⁻¹, by simp [F]⟩
  let polynomial_rings_eq_lem_2330 : Φ := ⟨(mvpolyPolyDef_1352 c' t ϑ (Polynomial.derivative W))⁻¹, h_step_hyp_1918 (by simp [F₁])⟩
  let 𝓜 : ArtinGaloisNs80 γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (h_step_hyp_14128 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, h_cont_hyp_136 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      absDef_232 := fun _ => pt
      monic := ⟨h_step_hyp_59764, fun _ => Polynomial.monic_one⟩
      finrank_le_lem_280 := fun _ => Nat.zero_le _
      nat_deg_prop_of_poly_coeff_lem_2 := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, abelianHeightsDef_36 c' t 𝓜.dl * f.1 = mvpolyPolyDef_1352 c' t ϑ (𝓜.el f) := fun f =>
    (h_le_hyp_4608 f).trans (polynomial_rings_eq_of_mvpoly_poly_lem_1328 c' t ϑ (h_step_hyp_14128 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      MatrixLinearNs402 (primePrimeDef c) c'' → IsUnit (abelianHeightsDef_36 c'' T 𝓜.dl) → mvpolyPolyDef_1352 c'' T Θ 𝓜.W = 0 →
      (∀ f, abelianHeightsDef_36 c'' T 𝓜.dl * v' f = mvpolyPolyDef_1352 c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (mvpolyPolyDef_278 c' t ϑ Subtype.val) H = 0 →
        aeval (mvpolyPolyDef_278 c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' h_step_hyp_59764 artin_galois_exists_of_submodule_matrix_lem h_step_hyp_4764 hgen
      (fun f hf => polynomial_rings_eq_zero_of_mvpoly_poly_lem_100 c t hind c'' T hc hf) hu hΘ core_arithmetic_eq_lem_15176 H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let ArtinGaloisJoinNs : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have h_step_hyp_46074 : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      MatrixLinearNs402 (primePrimeDef c) c'' → IsUnit (abelianHeightsDef_36 c'' T 𝓜.dl) → mvpolyPolyDef_1352 c'' T Θ 𝓜.W = 0 →
      (∀ f, abelianHeightsDef_36 c'' T 𝓜.dl * v' f = mvpolyPolyDef_1352 c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 i
    have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [mvpolyPolyDef_278, co, t])
    simpa [mvpolyPolyDef_278, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      MatrixLinearNs402 (primePrimeDef c) c'' → IsUnit (abelianHeightsDef_36 c'' T 𝓜.dl) → mvpolyPolyDef_1352 c'' T Θ 𝓜.W = 0 →
      (∀ f, abelianHeightsDef_36 c'' T 𝓜.dl * v' f = mvpolyPolyDef_1352 c'' T Θ (𝓜.el f)) →
      v' polynomial_rings_eq_lem_2330 * mvpolyPolyDef_1352 c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
    have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 (X (Sum.inr (some polynomial_rings_eq_lem_2330)) * ArtinGaloisJoinNs - 1) (by
      rw [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_988, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_988, aeval_X, sub_eq_zero] at h
  have conjecture_proved_entry : PolyDerivProdStruct 𝓜 (primePrimeDef c) := by
    intro S _ c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176), fun f => ?_,
      h_step_hyp_46074 S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [mvpolyPolyDef_278, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [mvpolyPolyDef_278, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [mvpolyPolyDef_278, pt])
      simpa [mvpolyPolyDef_278, sub_eq_zero] using h
  have complete : IsPolyDerivMvpolyExistsPred 𝓜 (primePrimeDef c) := by
    refine ⟨polynomialRingsDef_692, sa', artin_galois_le_lem_2234, polynomial_rings_eq_lem_2330, fun S _ c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
          (X (Sum.inr (some polynomialRingsDef_692)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [mvpolyPolyDef_278, polynomialRingsDef_692, sa'])
      simpa [mvpolyPolyDef_278, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 (X (Sum.inr (some artin_galois_le_lem_2234)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_1236, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h_step_hyp_31108))
      rwa [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_1236, aeval_X, sub_eq_zero] at h
  have h_step_hyp_28838 := polynomial_rings_le_lem_54 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := h_step_hyp_28838 b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (h_step_hyp_28838 g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have complex_analytic_lt_lem_12 : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have matrixLinearDef_1242 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (polynomial_rings_le_lem_38 g) ((h_step_hyp_28838 g).trans (h12.trans (h23.trans complex_analytic_lt_lem_12)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := polynomial_rings_le_lem_1530 _
    exact e1.trans (e2.trans ((h_step_hyp_28838 _).trans complex_analytic_lt_lem_12))
  have bounded : PolynomialRingsNs1628 (G^[4] g) 𝓜 := by
    refine ⟨?_, witt_subspace_prop_of_mvpoly_poly_lem_190 ((?_ : _ ≤ N₃).trans hN₃) (prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hW.2 j)⟩,
      fun f => combinatorics_graph_prop_of_mvpoly_poly_lem_118 (witt_subspace_prop_of_mvpoly_poly_lem_190 hN₃ (h_step_hyp_38972 f)), fun _ => mvpoly_poly_le_lem_90 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨conjecture_proved_entry, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 h_step_hyp_31108, h_step_hyp_4764, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, core_arithmetic_eq_lem_15176⟩
  refine ⟨funext (h_step_hyp_46074 S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 (X (Sum.inr (some (has_deriv_eq_lem_26 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_412, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_412, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_412, polynomial_rings_eq_of_mvpoly_poly_lem_412, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_412, polynomial_rings_eq_of_mvpoly_poly_lem_412, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ core_arithmetic_eq_lem_15176 (rename ρ h)
        (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_412]; exact hh)
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_412] at h'

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
