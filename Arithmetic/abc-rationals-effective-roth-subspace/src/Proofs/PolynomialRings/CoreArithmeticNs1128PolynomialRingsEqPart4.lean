import Proofs.PolynomialRings.CoreArithmeticNs1128MvpolyPolyExistsPart2
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138
open Fintype (card)

namespace PolynomialRingsNs726

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1348 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_56 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1328 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    mvpolyPolyDef_1012 c x Θ (optionEquivLeft ℤ _ R) = aeval
        (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [mvpolyPolyDef_1012, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C,
        algebraMap_int_eq]
    simp [mvpolyPolyDef_56]
  | add p q hp hq => simp [mvpolyPolyDef_1012, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvpolyPolyDef_1012, map_mul, Polynomial.eval₂_mul] at *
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
  have h := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.card_sum_mem_of_mvpoly_poly_lem_10 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega)
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 none) (g - k))
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (polynomial_rings_prop_of_mvpoly_poly_lem_572 hQ k) some))
  rw [Finset.card_range] at h
  exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) h

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_100 {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : IsMvpolyPolyPropPred66 (ExplicitBounds.ArtinGaloisNs3096.primePrimeDef c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : mvpolyPolyDef_56 (algebraMap F K ∘ c) t f = 0) : mvpolyPolyDef_56 c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      mvpolyPolyDef_56 a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (mvpolyPolyDef_56 a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [mvpolyPolyDef_56, ψ]
      · cases i <;> simp [mvpolyPolyDef_56, ψ]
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
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) =
        mvpolyPolyDef_1012 c x Θ p := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1328, AlgEquiv.apply_symm_apply]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_378 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        mvpolyPolyDef_56 c x p := by
  rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_1348]
  rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1116 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : PolynomialRingsNs1488 N p) :
    Bounded2 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_44 (by rwa [AlgEquiv.apply_symm_apply])

theorem poly_deriv_prop_of_mvpoly_lem {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : PolynomialRingsNs1488 g W) :
    PolynomialRingsNs1488 (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (hW.2 (k + 1))
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem poly_deriv_ne_zero_of_mvpoly_lem_12 {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_step_hyp_59764 : W.Monic) (hW : mvpolyPolyDef_1012 c x ϑ W = 0)
    (artin_galois_exists_of_submodule_matrix_lem : ExplicitBounds.ArtinGaloisNs3096.IsMvpolyPolyPropPred4 c x ϑ W) : mvpolyPolyDef_1012 c x ϑ (Polynomial.derivative W) ≠
        0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [h_step_hyp_59764.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [mvpolyPolyDef_1012] at hW
  have := artin_galois_exists_of_submodule_matrix_lem _ (Polynomial.degree_derivative_lt h_step_hyp_59764.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      h_step_hyp_59764.coeff_natDegree] at this
  simp [mvpolyPolyDef_56] at this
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
    (h_step_hyp_4764 : mvpolyPolyDef_1012 c t ϑ W = 0) (artin_galois_exists_of_submodule_matrix_lem : ExplicitBounds.ArtinGaloisNs3096.IsMvpolyPolyPropPred4 c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : Bounded2 N b₁) (h₂ : Bounded2 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded2 (G N) D ∧
      Bounded2 (2 * G N + 1 + N) P ∧ mvpolyPolyDef_56 c t D ≠ 0 ∧
      mvpolyPolyDef_56 c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', polynomial_rings_eq_lem_1442, h_step_hyp_14030⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) h_step_hyp_59764 hW
    (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118 h₂) h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem
        (by rwa [polynomial_rings_eq_of_mvpoly_poly_lem_1328])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1116 hb') h₁, polynomial_rings_eq_lem_1442, ?_⟩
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
    (hBA : ∀ l, mvpolyPolyDef_1012 c t ϑ B * x l = mvpolyPolyDef_1012 c t ϑ (A l)) {Q : MvPolynomial
        (γ ⊕ ι) ℤ}
    (hQ : Bounded2 g Q) :
    Bounded2 (10 * (g + 1) ^ 2) (aeval (artinGaloisDef_1110 B A) (IsMvpolyPolyTotDegLePred16 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (artinGaloisDef_1110 B A) (IsMvpolyPolyTotDegLePred16 Q g)) =
        mvpolyPolyDef_1012 c t ϑ B ^ g * mvpolyPolyDef_56 c x Q := by
  constructor
  · refine MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_82 (polynomial_rings_prop_of_mvpoly_poly_lem_988 hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1116 hB)
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
        (by omega) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1116 hB)
            (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _))
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
        (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1116 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (artinGaloisDef_1110 B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (mvpolyPolyDef_1012 c t ϑ B) fun i =>
            mvpolyPolyDef_1012 c t ϑ B * Sum.elim c x i := by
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
    aeval (ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278 c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) =
        mvpolyPolyDef_56 c x p := by
  rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_1348]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_988 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278 c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option
        Φ)).toRingHom
      (X (Sum.inr none))) = mvpolyPolyDef_1012 c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, mvpolyPolyDef_1012]
  congr 1
  · ext q
    · simp [mvpolyPolyDef_56]
    · exact polynomial_rings_eq_of_mvpoly_poly_lem_1236 c x Θ v (X _)
  · simp [ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_412 {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (ExplicitBounds.ArtinGaloisNs3096.mvpolyPolyDef_278 c x Θ v) (rename (Sum.elim
        (fun j => Sum.inl (Sum.inl j)) fun l =>
      Sum.inr (some (co l))) p) = mvpolyPolyDef_56 c (v ∘ co) p := by
  rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_1348]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem polynomial_rings_le_lem_38 (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem polynomial_rings_le_lem_1530 (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end PolynomialRingsNs726
end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
