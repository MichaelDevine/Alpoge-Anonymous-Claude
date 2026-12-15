import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq
import Proofs.PolynomialRings.CoreArithmeticNs24PolynomialRingsEqPart2

noncomputable section

namespace Arithmetic2.MatrixLinearNs136

open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714 (artin_galois_eq_zero_lem_6 artin_galois_mem_lem_24 sum_mem_lem_4)
open Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24.PolynomialRingsNs594 (polynomial_rings_mem_of_mvpoly_poly_lem_264 core_arithmetic_eq_lem_14718)

namespace PolynomialRingsEvalNs

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem abelian_heights_prop_lem_178 {σ R : Type} [CommRing R] {e e' : ℕ} (h : e ≤ e') {t : σ → R}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h0, hb, he⟩ := ht
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : AlgOfSize e y x) : AlgOfSize e' y x :=
  abelian_heights_prop_lem_178 h hx

theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 :=
  ⟨X none, X_ne_zero _, (combinatorics_graph_eq_lem_6106 (Option τ) Empty 0 0 0 0).2.2.1 none, by simp⟩

theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem abs_ne_zero_lem {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {f : K} (hf : f ∈ z.A) (hi : f⁻¹ ∈ z.A)
    (h0 : f ≠ 0) : z.val f⁻¹ = (z.val f)⁻¹ ∧ z.val f ≠ 0 := by
  have h1 : z.val f * z.val f⁻¹ = 1 := by
    rw [← artin_galois_mem_lem_24 z hf hi, mul_inv_cancel₀ h0, Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.tensor_liouville_eq_zero_lem_2]
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

theorem deriv_eq_of_mvpoly_poly_lem_214 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem sum_mem_lem_590 {K τ : Type} [Field K] [CharZero K] [Fintype τ] (c : τ → K)
    (D : τ → Derivation ℚ K K) (u : K) : (∑ a, c a • D a) u = ∑ a, c a * D a u := by
  simp

theorem polynomial_rings_eq_lem_2502 (dual : MatrixLinearNs2526.PolynomialRingsStruct130) {K : Type} [Field K] [CharZero K] {n : ℕ} {v : Fin n → K}
    (core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℚ v) :
    ∃ δ : Fin n → Derivation ℚ K K, ∀ t s, δ t (v s) = if t = s then 1 else 0 := by
  classical
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range v) core_arithmetic_eq_lem_15176.to_subtype_range
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, hD⟩ := dual K ⊥ t ((↑) : t → K) hbot
  refine ⟨fun i => D ⟨v i, hst ⟨i, rfl⟩⟩, fun i j => ?_⟩
  rw [hD ⟨v i, hst ⟨i, rfl⟩⟩ ⟨v j, hst ⟨j, rfl⟩⟩]
  simp [Subtype.ext_iff, core_arithmetic_eq_lem_15176.injective.eq_iff]

theorem matrix_eq_of_sum_lem_4 (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (E : ArtinGaloisNs758) [DecidableEq E.τ] (D : E.τ → Derivation ℚ E.K E.K)
    (hy : IsTranscendenceBasis ℚ E.y) (hD : ∀ i j, D i (E.y j) = if i = j then 1 else 0)
    (d : Derivation ℚ E.K E.K) : d = ∑ a, d (E.y a) • D a := by
  classical
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ E.K)).1 hy
  refine sub_eq_zero.1 (ext E.K ⊥ E.K E.τ E.y hbot _ (fun q hq => ?_) fun j => ?_)
  · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hq
    rw [Derivation.sub_apply, sum_mem_lem_590]
    simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
  · rw [Derivation.sub_apply, sum_mem_lem_590]
    simp [hD]

theorem matrix_linear_le_lem_2 {G G' : ℕ → ℕ} (hL : Lift G G') {g k x : ℕ} (hk : k ≤ 98) (hx : x ≤ G^[k] g) : G x ≤ G' g :=
  hL.le (hL.1.abelian_heights_le_lem_2 hx) (by omega)

end PolynomialRingsEvalNs

open PolynomialRingsEvalNs in
theorem deriv_eq_lem_428 : IsPolynomialRingsEqPred1112 := by
  intro dual ext G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 cramer E _ g ι F _ _ x D z hy hD hF hgen
  obtain ⟨core_arithmetic_eq_lem_13166, nat_deg_ne_zero_of_coeff_lem, dependent, -, -, -, -, deriv, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350
  obtain ⟨hτ, -, hx⟩ := hF
  have hG := hL.1
  have artin_galois_subset_lem_58 : ∀ {f : E.K} {e : ℕ}, AlgOfSize e E.y f → e ≤ G' g → f ∈ z.A :=
    fun hf he => hgen _ (artin_galois_prop_lem_3028 he hf)
  have h_step_hyp_21172 := matrix_linear_le_lem_1434 E.y
  have h12 : G 1 ≤ G^[2] g := hG.abelian_heights_le_lem_2 (i := 1) (Nat.one_le_of_lt (hG.core_arithmetic_le_lem_36 g))
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ 1 → AlgOfSize (G^[2] g) E.y (m : E.K) :=
    fun m hm => artin_galois_prop_lem_3028 h12 ((core_arithmetic_eq_lem_13166 E 1 0 0 h_step_hyp_21172 h_step_hyp_21172).2.2.2.2.2 m hm)
  have h1 : AlgOfSize (G^[2] g) E.y (1 : E.K) := by simpa using hint 1 (by norm_num)
  have h0 : AlgOfSize (G^[2] g) E.y (0 : E.K) := by simpa using hint 0 (by norm_num)
  have hg2 : g ≤ G^[2] g := hG.core_arithmetic_le_lem_262 2 g
  have h_step_hyp_13630 : ∀ a, E.ConvexMeasureNs1988 (G^[2] g) fun i => D a (E.y i) := fun a =>
    ⟨hτ.trans hg2, hτ.trans hg2, fun i => by simp only [hD]; split_ifs; exacts [h1, h0]⟩
  have h_coeff_ne_zero_hyp_14 : ∀ a l, AlgOfSize (G (G^[2] g)) E.y (D a (x l)) :=
    fun a l => deriv E (G^[2] g) (D a) (x l) (h_step_hyp_13630 a) (artin_galois_prop_lem_3028 hg2 (hx l))
  have h_step_hyp_32548 : ∀ a l, D a (x l) ∈ z.A := fun a l => artin_galois_subset_lem_58 (h_coeff_ne_zero_hyp_14 a l) (matrix_linear_le_lem_2 hL (k := 2) (by norm_num) le_rfl)
  have h_mem_hyp_1816 : ∀ l, x l ∈ z.A := fun l => artin_galois_subset_lem_58 (hx l) (hL.le (x := g) (i := 0) le_rfl (by norm_num))
  have h_step_hyp_35876 : ∀ l, (x l)⁻¹ ∈ z.A := fun l =>
    artin_galois_subset_lem_58 (core_arithmetic_eq_lem_13166 E g _ _ (hx l) (hx l)).2.2.2.1 (matrix_linear_le_lem_2 hL (k := 0) (by norm_num) le_rfl)
  have hxA : ∀ l, x l ∈ z.A ∧ z.val (x l) = (z.val ∘ x) l := fun l => ⟨h_mem_hyp_1816 l, rfl⟩
  refine ⟨fun a l => ?_, fun a => ?_, ?_⟩
  ·
    by_cases hl : x l = 0
    · simp [hl, artin_galois_eq_zero_lem_6]
    · rw [div_eq_mul_inv, artin_galois_mem_lem_24 z (h_step_hyp_32548 a l) (h_step_hyp_35876 l), (abs_ne_zero_lem z (h_mem_hyp_1816 l) (h_step_hyp_35876 l) hl).1, div_eq_mul_inv]
  ·
    intro p hp hp0
    have hpx : aeval x p = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have hm := polynomial_rings_mem_of_mvpoly_poly_lem_264 z x (z.val ∘ x) hxA p
      have log_height_finrank_log_le_lem_8 : AlgOfSize (G g) E.y (aeval x p) :=
        (nat_deg_ne_zero_of_coeff_lem E g ι).1 x _ hx ⟨p, 1, hp, mvpoly_poly_eq_lem_34 g, by simp, by simp⟩
      have hi : (aeval x p)⁻¹ ∈ z.A :=
        artin_galois_subset_lem_58 (core_arithmetic_eq_lem_13166 E (G g) _ _ log_height_finrank_log_le_lem_8 log_height_finrank_log_le_lem_8).2.2.2.1 (matrix_linear_le_lem_2 hL (k := 1) (by norm_num) le_rfl)
      exact (abs_ne_zero_lem z hm.1 hi coeff_ne_zero_of_val_lem).2 (hm.2.trans hp0)
    have hc := deriv_eq_of_mvpoly_poly_lem_214 (D a) x p
    rw [hpx, map_zero] at hc
    have core_arithmetic_eq_lem_15176 := congrArg z.val hc
    rw [artin_galois_eq_zero_lem_6 z, sum_mem_lem_4 z Finset.univ (fun l => aeval x (pderiv l p) * D a (x l))
      fun l _ => z.A.mul_mem (polynomial_rings_mem_of_mvpoly_poly_lem_264 z x _ hxA (pderiv l p)).1 (h_step_hyp_32548 a l)] at core_arithmetic_eq_lem_15176
    refine Eq.trans ?_ core_arithmetic_eq_lem_15176.symm
    simp only [derivDef_6]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [artin_galois_mem_lem_24 z (polynomial_rings_mem_of_mvpoly_poly_lem_264 z x _ hxA (pderiv l p)).1 (h_step_hyp_32548 a l), (polynomial_rings_mem_of_mvpoly_poly_lem_264 z x _ hxA (pderiv l p)).2,
      mul_comm]
  ·
    intro n hn T
    by_cases hind : AlgebraicIndependent ℚ (x ∘ T)
    · right
      obtain ⟨δ, hδ⟩ := polynomial_rings_eq_lem_2502 dual hind
      have prop_fld_1140 : ∀ t s, δ t (x (T s)) = if t = s then 1 else 0 := hδ
      have hg3 : g ≤ G (G^[2] g) := hg2.trans (hG.core_arithmetic_le_lem_36 _).le
      have h_exists_hyp_20 : ∀ t, ∃ c : E.τ → E.K, ∀ s,
          ∑ a, z.val (D a (x (T s))) * z.val (c a) = if t = s then 1 else 0 := by
        intro t
        obtain ⟨c, hc, hcs⟩ := cramer E (G (G^[2] g)) ⊤ (Fin n) E.τ (fun s a => D a (x (T s)))
          (fun s => if t = s then 1 else 0) (hτ.trans hg3)
          (fun s => ⟨⟨IntermediateField.mem_top, by
            split_ifs
            exacts [artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le h1, artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le h0]⟩,
            fun a => ⟨IntermediateField.mem_top, h_coeff_ne_zero_hyp_14 a (T s)⟩⟩)
          ⟨fun a => δ t (E.y a), fun s => by
            show ∑ a, D a (x (T s)) * δ t (E.y a) = if t = s then 1 else 0
            have h := DFunLike.congr_fun (matrix_eq_of_sum_lem_4 ext E D hy hD (δ t)) (x (T s))
            rw [prop_fld_1140 t s, sum_mem_lem_590] at h
            rw [h]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _⟩
        have h_mem_hyp_2060 : ∀ a, c a ∈ z.A := fun a =>
          artin_galois_subset_lem_58 (hc a).2 (matrix_linear_le_lem_2 hL (k := 3) (by norm_num) (hG.abelian_heights_le_lem_2 le_rfl))
        refine ⟨c, fun s => ?_⟩
        have h2 : z.val (∑ a, D a (x (T s)) * c a) = z.val (if t = s then (1 : E.K) else 0) := congrArg z.val (hcs s)
        rw [core_arithmetic_eq_lem_14718, sum_mem_lem_4 z Finset.univ (fun a => D a (x (T s)) * c a)
          fun a _ => z.A.mul_mem (h_step_hyp_32548 a (T s)) (h_mem_hyp_2060 a)] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun a _ => (artin_galois_mem_lem_24 z (h_step_hyp_32548 a (T s)) (h_mem_hyp_2060 a)).symm
      choose c hc using h_exists_hyp_20
      rw [Fintype.linearIndependent_iff]
      intro μ hμ t
      have h_deriv_hyp_28 : ∀ a, ∑ s, μ s * z.val (D a (x (T s))) = 0 := fun a => by
        simpa [Finset.sum_apply] using congrFun hμ a
      calc μ t = ∑ s, μ s * (if t = s then 1 else 0) := by simp
        _ = ∑ s, μ s * ∑ a, z.val (D a (x (T s))) * z.val (c t a) :=
          Finset.sum_congr rfl fun s _ => by rw [hc t s]
        _ = ∑ a, (∑ s, μ s * z.val (D a (x (T s)))) * z.val (c t a) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp [h_deriv_hyp_28]
    · left
      obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_mem_hyp_2294⟩ := dependent E g (Fin n) (x ∘ T) ⟨hτ, by simpa using hn, fun s => hx (T s)⟩ hind
      refine ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 (hL.le (x := G g) (i := 1) le_rfl (by norm_num)) h_step_hyp_60686, ?_⟩
      have hm := polynomial_rings_mem_of_mvpoly_poly_lem_264 z (x ∘ T) (z.val ∘ x ∘ T) (fun s => hxA (T s)) H
      exact hm.2.symm.trans (by rw [h_mem_hyp_2294, artin_galois_eq_zero_lem_6])

end Arithmetic2.MatrixLinearNs136
