module

public import Proofs.AbelianHeights.LangLogHeightFinrank
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.PolynomialRings.PolynomialRingsNs496SchemesCurvesEq
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Lang
open AbcStatement NumberField Height MvPolynomial Module

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simp [Bounded2, Nat.one_le_two_pow]

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, hx⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g g' P Q
  exact h hP hQ

private theorem prod_mem_of_mvpoly_poly_lem_12 {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ τ g g 0 0
  exact (h s f hf).2

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_118 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded2 g R) : PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g g 0 0
  exact h R hR

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1048 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_140 {ι K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, CoreArithmeticNs62.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [CoreArithmeticNs62.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [CoreArithmeticNs62.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private theorem artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a b : K}
    (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [CoreArithmeticNs62.val, dite_eq_left (z.A.mul_mem ha hb), CoreArithmeticNs62.val, dite_eq_left ha, CoreArithmeticNs62.val,
    dite_eq_left hb, ← map_mul]
  rfl

private theorem polynomial_rings_ne_zero_lem_4 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a : K} (ha : a ≠ 0)
    (h : a ∈ z.A) (h' : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  have e := congrArg z.φ (show (⟨a, h⟩ : z.A) * ⟨a⁻¹, h'⟩ = 1 from Subtype.ext (mul_inv_cancel₀ ha))
  rw [map_mul, map_one] at e
  rw [CoreArithmeticNs62.val, dite_eq_left h]
  exact left_ne_zero_of_mul_eq_one e

private theorem log_height_le_lem_144 {F : Type} [Field F] [AdmissibleAbsValues F] {N : ℕ}
    (v : Fin N → F) (i j : Fin N) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight,
    show (![v i, v j] : Fin 2 → F) = v ∘ ![i, j] by ext k; fin_cases k <;> rfl]
  exact logHeight_comp_le _ _

private theorem prod_mem_of_mvpoly_poly_lem_26 {σ K : Type} [Field K] {N : ℕ} (x : σ → K) (f : Fin (N + 1) → K)
    (a b : Fin (N + 1) → MvPolynomial σ ℤ)
    (hab : ∀ i, aeval x (b i) * (f i / f 0) = aeval x (a i)) (i : Fin (N + 1)) :
    (∏ j, aeval x (b j)) / f 0 * f i = aeval x (a i * ∏ j ∈ Finset.univ.erase i, b j) := by
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab i]
  ring

theorem artin_galois_eq_lem_434 : ArtinGaloisNs442 := by
  intro G G' hG hL h_step_hyp_29500 hR g P T f h_le_hyp_15198 hind hq
  classical
  have h_le_hyp_724 := hG.1
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, h_step_hyp_33998, -, -, -, -, -, h_step_hyp_58122, -⟩ := hL
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_le_hyp_15198.2.1 }
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with hρ
  have hxs : ∀ l, AlgOfSize g E.y (P.x l) := h_le_hyp_15198.2.2.1
  have h_le_hyp_10892 : ∀ i, AlgOfSize (G^[1] g) E.y (ρ i) := fun i =>
    (h_step_hyp_56674 E g (Fin (P.M + 1))).1 P.x (ρ i) hxs (hq i.succ)
  choose a b ha hb polynomial_rings_eq_lem_496 hab using hq
  set p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun i => a i * ∏ j ∈ Finset.univ.erase i, b j with hp
  set q : P.K := (∏ j, aeval P.x (b j)) / f 0 with h_step_hyp_38540
  have hqf : ∀ i, q * f i = aeval P.x (p i) := prod_mem_of_mvpoly_poly_lem_26 P.x f a b hab
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T h_le_hyp_15198.2.1.injective.of_comp
  have hg1 : g ≤ G^[1] g := h_le_hyp_724.core_arithmetic_le_lem_262 1 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := h_le_hyp_724.witt_subspace_le_lem_236 g; have := h_le_hyp_15198.1; simp; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := h_le_hyp_724.witt_subspace_le_lem_236 g; have := h_le_hyp_15198.1; simp; omega
  have core_arithmetic_le_lem_1142 : P.n ≤ G^[1] g := (Nat.le_succ _).trans hn1
  have h_step_hyp_42050 : P.n + (P.M + 1) + 1 ≤ G^[3] g :=
    h_le_hyp_724.log_le_lem_14 (h_le_hyp_724.log_le_lem_14 core_arithmetic_le_lem_1142 hM1) ((by omega : 1 ≤ P.M + 1).trans (h_le_hyp_724.up hM1 (by norm_num)))
  have hpb : ∀ i, Bounded2 (G^[3] g) (p i) := fun i => by
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (ha i) (prod_mem_of_mvpoly_poly_lem_12 _ _ fun j _ => hb j)) ?_
    have hc : (Finset.univ.erase i).card ≤ G^[1] g := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
      exact core_arithmetic_le_lem_1142
    exact h_le_hyp_724.log_le_lem_14 (h_le_hyp_724.up hg1 (by norm_num)) (h_le_hyp_724.tensor_liouville_le_lem_8 hc hg1)
  have h_lin_indep_not_hyp : ∀ l, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, R ≠ 0 ∧ Bounded2 (G^[2] g) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) R = 0 := fun l => by
    refine h_step_hyp_33998 E (G^[1] g) (Option (Fin P.n)) _ ⟨?_, ?_, ?_⟩ ?_
    · exact (Fintype.card_fin _).trans_le core_arithmetic_le_lem_1142
    · simpa using hn1
    · rintro (_ | i)
      exacts [artin_galois_prop_lem_3028 (hxs l) hg1, h_le_hyp_10892 i]
    · intro hi
      refine Arithmetic2.V.PolynomialRingsNs496.polynomial_rings_not_lem_6 P.deriv_sum_eq_of_coeff_lem (Fin.cons (P.x l) ρ) ?_
      have e : (Fin.cons (P.x l) ρ : Fin (P.n + 1) → P.K) =
          (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) ∘ finSuccEquiv P.n := by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k <;> simp
      rw [e]
      exact hi.comp _ (finSuccEquiv P.n).injective
  choose R h_step_hyp_14068 hRb h_step_hyp_37832 using h_lin_indep_not_hyp
  set c : Fin (P.M + 1) → MvPolynomial (Fin P.n) ℤ :=
    fun l => (optionEquivLeft ℤ (Fin P.n) (R l)).leadingCoeff with hc
  have hc0 : ∀ l, c l ≠ 0 := fun l =>
    Polynomial.leadingCoeff_ne_zero.2 (by simpa using h_step_hyp_14068 l)
  have hcs : ∀ l, AlgOfSize (G^[4] g) E.y (aeval ρ (c l))⁻¹ := fun l => by
    have h1 : AlgOfSize (G^[3] g) E.y (aeval ρ (c l)) :=
      (h_step_hyp_56674 E (G^[2] g) (Fin P.n)).1 ρ _
        (fun i => artin_galois_prop_lem_3028 (h_le_hyp_10892 i) (h_le_hyp_724.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
        ⟨c l, 1, (combinatorics_graph_prop_of_mvpoly_poly_lem_118 (hRb l)).2 _, mvpoly_poly_eq_lem_34 _, by simp, by simp⟩
    exact (h_mem_hyp_2498 E _ _ _ h1 h1).2.2.2.1
  have h_step_hyp_33696 : AlgOfSize (G^[5] g) E.y (aeval P.x (p 0))⁻¹ := by
    have h1 : AlgOfSize (G^[4] g) E.y (aeval P.x (p 0)) :=
      (h_step_hyp_56674 E (G^[3] g) (Fin (P.M + 1))).1 P.x _
        (fun l => artin_galois_prop_lem_3028 (hxs l) (h_le_hyp_724.core_arithmetic_le_lem_262 3 g))
        ⟨p 0, 1, hpb 0, mvpoly_poly_eq_lem_34 _, by simp, by simp⟩
    exact (h_mem_hyp_2498 E _ _ _ h1 h1).2.2.2.1
  set 𝒢 : Finset P.K := insert (aeval P.x (p 0))⁻¹
    (Finset.univ.image ρ ∪ Finset.univ.image fun l => (aeval ρ (c l))⁻¹) with h𝒢
  have h_step_hyp_39190 : Field.FewOptimal (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have hcard : 𝒢.card ≤ P.n + (P.M + 1) + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans (by simp))
            (Finset.card_image_le.trans (by simp)))) 1)
      exact hcard.trans (h_le_hyp_724.up h_step_hyp_42050 (by norm_num))
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
      rcases hw with rfl | ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩
      · exact h_step_hyp_33696
      · exact artin_galois_prop_lem_3028 (h_le_hyp_10892 i) (h_le_hyp_724.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
      · exact artin_galois_prop_lem_3028 (hcs l) (h_le_hyp_724.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  obtain ⟨h, h_step_hyp_32836, hhx, matrix_linear_exists_lem_288⟩ := h_step_hyp_29500 E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢
    ⟨(Fintype.card_fin _).trans_le (h_le_hyp_724.up core_arithmetic_le_lem_1142 (by norm_num)),
      (Fintype.card_fin _).trans_le (h_le_hyp_724.up hM1 (by norm_num)),
      fun l => artin_galois_prop_lem_3028 (hxs l) (h_le_hyp_724.core_arithmetic_le_lem_262 5 g)⟩ P.adjoin_x h_step_hyp_39190
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := h_step_hyp_58122 E (G^[6] g) (Fin (P.M + 1)) P.x T h rfl
    (fun l => artin_galois_prop_lem_3028 (hxs l) (h_le_hyp_724.core_arithmetic_le_lem_262 6 g)) h_step_hyp_32836 hhx
  refine ⟨p, q, fun i => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 (hpb i) (hG.le le_rfl (by norm_num)), hqf i⟩, ?_⟩
  intro F _ _ y hy
  by_cases hhy : aeval y h = 0
  · exact Or.inl ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_60686 (hG.le (i := 7) le_rfl (by norm_num)), h_step_hyp_24646 F y hy hhy⟩
  right
  obtain ⟨z, h_step_hyp_56860, hzx⟩ := matrix_linear_exists_lem_288 F y hy hhy
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have zmodDef_48 : ∀ Q, z.val (aeval P.x Q) = aeval y Q := fun Q => by
    rw [(polynomial_rings_mem_of_mvpoly_poly_lem_140 z P.x hxA Q).2]
    exact congrArg (aeval · Q) (funext fun l => (hzx l).2)
  have h_le_hyp_9082 : ∀ i, ρ i ∈ z.A := fun i =>
    h_step_hyp_56860 _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))))
  have h_step_hyp_61688 : ∀ l, (aeval ρ (c l))⁻¹ ∈ z.A := fun l =>
    h_step_hyp_56860 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ l))))
  set polynomial_rings_eq_of_mvpoly_poly_lem_1356 : Fin (P.n + 1) → F := fun i => aeval y (p i) with hpy
  have h_eq_hyp_736 : ∀ i, logHeight₁ (z.val (ρ i)) ≤ logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356 := fun i => by
    have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := fun h0 => by
      have h := hind.transcendental i
      rw [show ρ i = 0 by simp [hρ, h0]] at h
      exact h isAlgebraic_zero
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← hqf 0]
      exact mul_ne_zero (div_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => polynomial_rings_eq_lem_496 j) core_arithmetic_eq_zero_lem_46) core_arithmetic_eq_zero_lem_46
    have hrel : aeval P.x (p 0) * ρ i = aeval P.x (p i.succ) := by
      rw [← hqf 0, ← hqf i.succ, hρ]
      field_simp
    have h_eq_hyp_7088 := (polynomial_rings_mem_of_mvpoly_poly_lem_140 z P.x hxA (p 0)).1
    have hu0 : polynomial_rings_eq_of_mvpoly_poly_lem_1356 0 ≠ 0 := by
      rw [show polynomial_rings_eq_of_mvpoly_poly_lem_1356 0 = aeval y (p 0) from rfl, ← zmodDef_48]
      exact polynomial_rings_ne_zero_lem_4 z hp0 h_eq_hyp_7088 (h_step_hyp_56860 _ (Finset.mem_insert_self _ _))
    have e : z.val (ρ i) = polynomial_rings_eq_of_mvpoly_poly_lem_1356 i.succ / polynomial_rings_eq_of_mvpoly_poly_lem_1356 0 := by
      rw [eq_div_iff hu0, show polynomial_rings_eq_of_mvpoly_poly_lem_1356 i.succ = aeval y (p i.succ) from rfl,
        show polynomial_rings_eq_of_mvpoly_poly_lem_1356 0 = aeval y (p 0) from rfl, ← zmodDef_48, ← zmodDef_48, ← hrel, artin_galois_mem_lem_24 z h_eq_hyp_7088 (h_le_hyp_9082 i),
        mul_comm]
    rw [e]
    exact log_height_le_lem_144 polynomial_rings_eq_of_mvpoly_poly_lem_1356 i.succ 0
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (z.val (ρ i))) := fun l => by
    have h_mem_hyp_1534 : ∀ o : Option (Fin P.n), o.elim (P.x l) ρ ∈ z.A := by
      rintro (_ | i)
      exacts [hxA l, h_le_hyp_9082 i]
    have h_sum_eq_hyp_40 := (polynomial_rings_mem_of_mvpoly_poly_lem_140 z _ h_mem_hyp_1534 (R l)).2
    rw [h_step_hyp_37832 l, artin_galois_eq_zero_lem_6] at h_sum_eq_hyp_40
    have e : z.val ∘ (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) =
        fun o => o.elim (y l) (z.val ∘ ρ) := by
      funext o
      cases o <;> simp [(hzx l).2]
    rw [e, polynomial_rings_eq_of_mvpoly_poly_lem_1048] at h_sum_eq_hyp_40
    refine hR (G^[2] g) F (Fin P.n) (z.val ∘ ρ) (y l) _ (combinatorics_graph_prop_of_mvpoly_poly_lem_118 (hRb l))
      ⟨(optionEquivLeft ℤ (Fin P.n) (R l)).natDegree, ?_⟩ h_sum_eq_hyp_40.symm
    have core_arithmetic_eq_lem_15176 := polynomial_rings_mem_of_mvpoly_poly_lem_140 z ρ h_le_hyp_9082 (c l)
    change aeval (z.val ∘ ρ) (c l) ≠ 0
    rw [← core_arithmetic_eq_lem_15176.2]
    exact polynomial_rings_ne_zero_lem_4 z (polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 hind (hc0 l)) core_arithmetic_eq_lem_15176.1 (h_step_hyp_61688 l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_hyp_4022 : 0 ≤ logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356 := logHeight_nonneg _
  set MatrixLinearNs1582 : ℝ := (G (G^[2] g) : ℝ) with val_fld_1626
  have val_fld_1626 : 0 ≤ MatrixLinearNs1582 := Nat.cast_nonneg _
  have h_step_hyp_46074 : ∀ l, logHeight₁ (y l) ≤ MatrixLinearNs1582 * (finrank ℚ F + P.n * logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356) := fun l => by
    have h2 : ∑ i, ht (z.val (ρ i)) ≤ P.n * (logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356 / finrank ℚ F) :=
      (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (h_eq_hyp_736 i) hd.le).trans
        (by simp)
    have h3 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]; field_simp
    rw [h3]
    calc (finrank ℚ F : ℝ) * ht (y l)
        ≤ finrank ℚ F * (MatrixLinearNs1582 * (1 + P.n * (logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356 / finrank ℚ F))) :=
          mul_le_mul_of_nonneg_left ((witt_subspace_prop_of_mvpoly_poly_lem_138 l).trans
            (mul_le_mul_of_nonneg_left (by linarith) val_fld_1626)) hd.le
      _ = MatrixLinearNs1582 * (finrank ℚ F + P.n * logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356) := by field_simp
  have hconst : (P.M + 1) * (P.n + 1) * G (G^[2] g) ≤ G' g := by
    have h4 : (P.M + 1) * (P.n + 1) ≤ G^[4] g :=
      h_le_hyp_724.tensor_liouville_le_lem_8 (h_le_hyp_724.up hM1 (by norm_num : 1 ≤ 3)) (h_le_hyp_724.up hn1 (by norm_num : 1 ≤ 3))
    have h3 : G (G^[2] g) ≤ G^[4] g :=
      h_le_hyp_724.up (Function.iterate_succ_apply' G 2 g).ge (by norm_num : 3 ≤ 4)
    exact hG.le (h_le_hyp_724.tensor_liouville_le_lem_8 h4 h3) (by norm_num : 5 ≤ 99)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := Arithmetic2.V.PolynomialRingsNs496.log_height_sum_le_lem_16 y
    _ ≤ ∑ _l : Fin (P.M + 1), MatrixLinearNs1582 * (finrank ℚ F + P.n * logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356) :=
      Finset.sum_le_sum fun l _ => h_step_hyp_46074 l
    _ = (P.M + 1) * MatrixLinearNs1582 * (finrank ℚ F + P.n * logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356) := by simp; ring
    _ ≤ (P.M + 1) * MatrixLinearNs1582 * ((P.n + 1) * (finrank ℚ F + logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = ((P.M + 1) * (P.n + 1) * G (G^[2] g) : ℕ) * (finrank ℚ F + logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356) := by
      push_cast; ring
    _ ≤ G' g * (finrank ℚ F + logHeight polynomial_rings_eq_of_mvpoly_poly_lem_1356) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hconst) (by positivity)

end Arithmetic2.V.EffectiveForm.Lang
