module
public import Proofs.MatrixLinear.SharpFormMatrixLinearPred110

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Fintype (card)
open Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

private def matrixDef_186 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (t k) / t k

private def matrixLinearDef_110 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (i : Fin r) : Derivation ℚ K K :=
  ∑ b, (matrixDef_186 v t)⁻¹ i b • v b

private theorem sum_mem_lem_2000 {K ι : Type} [Field K] [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (g : K) : (∑ b ∈ s, D b) g = ∑ b ∈ s, D b g := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) D s) g
  simp only [Derivation.coeFnAddMonoidHom_apply] at this
  rw [this, Finset.sum_apply]

private theorem matrix_linear_ne_zero_lem_346 {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (h : abelianHeightsDef_608 v t ≠ 0) (k : Fin r) : t k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem matrix_linear_eq_lem_11696 {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (h : abelianHeightsDef_608 v t ≠ 0) (i k : Fin r) :
    matrixLinearDef_110 v t i (t k) = if i = k then t k else 0 := by
  have diff_det_eq_of_matrix_lem_6 : IsUnit (matrixDef_186 v t).det := isUnit_iff_ne_zero.mpr h
  have hm := congrFun (congrFun (Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6) i) k
  have hk := matrix_linear_ne_zero_lem_346 v t h k
  have : matrixLinearDef_110 v t i (t k) = ((matrixDef_186 v t)⁻¹ * matrixDef_186 v t) i k * t k := by
    rw [matrixLinearDef_110, sum_mem_lem_2000, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [matrixDef_186, mul_assoc, div_mul_cancel₀ _ hk]
  rw [this, hm, Matrix.one_apply]
  split_ifs <;> simp

private theorem matrix_linear_eq_zero_lem_1122 {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (g : K) (hg : ∀ i, v i g = 0) (i : Fin r) : matrixLinearDef_110 v t i g = 0 := by
  rw [matrixLinearDef_110, sum_mem_lem_2000]
  simp [hg]

private theorem mvpoly_poly_eq_lem_1090 {K Ω π κ : Type} [Field K] [Field Ω] [Algebra K Ω] (p : π → K)
    (G : MvPolynomial (π ⊕ κ) ℤ) :
    subst (algebraMap K Ω ∘ p) G = MvPolynomial.map (algebraMap K Ω) (subst p G) := by
  unfold subst
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP]; rcases i with i | i <;> simp

private theorem artin_galois_eq_lem_904 {K Ω γ κ ι : Type} [Field K] [Field Ω] [Algebra K Ω] (a : ℕ)
    (y : γ → K) (t : κ → K) (ξ : ι → K) (h : IsMvpolyPolyExistsPred264 a y t ξ) :
    IsMvpolyPolyExistsPred264 a (algebraMap K Ω ∘ y) (algebraMap K Ω ∘ t) (algebraMap K Ω ∘ ξ) := by
  intro l
  obtain ⟨G, hb, coeff_ne_zero_of_val_lem, h0⟩ := h l
  refine ⟨G, hb, ?_, ?_⟩
  · rw [mvpoly_poly_eq_lem_1090]
    exact fun h' => coeff_ne_zero_of_val_lem ((MvPolynomial.map_injective _ (algebraMap K Ω).injective)
      (by simpa using h'))
  · have : (Sum.elim (algebraMap K Ω ∘ y) fun o : Option κ => o.elim ((algebraMap K Ω ∘ ξ) l)
        (algebraMap K Ω ∘ t)) = algebraMap K Ω ∘ Sum.elim y fun o : Option κ => o.elim (ξ l) t := by
      funext x
      rcases x with x | _ | x <;> rfl
    rw [this, MvPolynomial.aeval_algebraMap_apply, h0, map_zero]

private theorem mvpoly_poly_card_exists_lem_4 (h_exists_hyp_278 : MvpolyPolyCardStruct) (hlift : CoreArithmeticNs144.ArtinGaloisStruct676)
    {K γ ι : Type} [Field K] [CharZero K] [Fintype ι] (r a : ℕ) (y : γ → K) (ξ : ι → K)
    (I : Fin r → ι) (v : Fin r → Derivation ℚ K K) (hι : card ι ≤ a) (hy : ∀ i k, v i (y k) = 0)
    (h_step_hyp_5298 : abelianHeightsDef_608 v (ξ ∘ I) ≠ 0) (halg : IsMvpolyPolyExistsPred264 a y (ξ ∘ I) ξ) :
    ∃ (S : Finset (MvPolynomial γ ℤ))
      (v' : Fin r → Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)),
      S.card ≤ polynomialRingsDef_442 r a ∧ (∀ s ∈ S, Bounded2 (polynomialRingsDef_442 r a) s) ∧
      (∀ i g, v' i (algebraMap K (AlgebraicClosure K) g) =
        algebraMap K (AlgebraicClosure K) (matrixLinearDef_110 v (ξ ∘ I) i g)) ∧
      ∀ (O : ValuationSubring (AlgebraicClosure K)) (𝒲 : CoreArithmeticNs88 O (polynomialRingsDef_442 r a))
        (D : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)),
        (∀ P, Bounded2 (polynomialRingsDef_442 r a) P →
          MvPolynomial.aeval (Sum.elim (algebraMap K (AlgebraicClosure K) ∘ y)
            (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)) P = 0 ∨
          MvPolynomial.aeval (Sum.elim (algebraMap K (AlgebraicClosure K) ∘ y)
            (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)) P ∈ 𝒲.H) →
        (∀ s ∈ S, 𝒲.MatrixLinearExpansionNs D (MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ y) s)) →
        ∃ c : Fin r → AlgebraicClosure K, ∀ l,
          𝒲.MatrixLinearExpansionNs (D + ∑ i, c i • v' i) (algebraMap K (AlgebraicClosure K) (ξ l)) := by
  choose v' hv' using fun i => hlift K (matrixLinearDef_110 v (ξ ∘ I) i)
  have h_sum_hyp_218 : ∀ i k, v' i ((algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I) k) = 0 ↔ i ≠ k := by
    intro i k
    simp only [Function.comp_apply, hv']
    have := matrix_linear_eq_lem_11696 v (ξ ∘ I) h_step_hyp_5298 i k
    simp only [Function.comp_apply] at this
    rw [this]
    have hk := matrix_linear_ne_zero_lem_346 v (ξ ∘ I) h_step_hyp_5298 k
    simp only [Function.comp_apply] at hk
    split_ifs with h <;> simp [h, hk]
  have h_step_hyp_14332 : ∀ i k, v' i ((algebraMap K (AlgebraicClosure K) ∘ y) k) = 0 := by
    intro i k
    simp only [Function.comp_apply, hv', matrix_linear_eq_zero_lem_1122 v (ξ ∘ I) (y k) (fun b => hy b k),
      map_zero]
  obtain ⟨S, hcard, hb, hS⟩ := h_exists_hyp_278 (AlgebraicClosure K) γ ι r a
    (algebraMap K (AlgebraicClosure K) ∘ y) (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)
    (algebraMap K (AlgebraicClosure K) ∘ ξ) v' hι h_sum_hyp_218 h_step_hyp_14332
    (artin_galois_eq_lem_904 a y (ξ ∘ I) ξ halg)
  exact ⟨S, v', hcard, hb, hv', fun O 𝒲 D h1 h2 => hS O 𝒲 D h1 h2⟩

private theorem abelian_heights_le_of_mvpoly_poly_lem_14 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs ≤
      ∑ e ∈ P.support, (P.coeff e).natAbs + ∑ e ∈ Q.support, (Q.coeff e).natAbs := by
  classical
  calc ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs
      ≤ ∑ e ∈ P.support ∪ Q.support, ((P + Q).coeff e).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ e ∈ P.support ∪ Q.support, ((P.coeff e).natAbs + (Q.coeff e).natAbs) :=
        Finset.sum_le_sum fun e _ => by
          have : (P + Q).coeff e = P.coeff e + Q.coeff e := by simp
          rw [this]
          exact Int.natAbs_add_le _ _
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; rfl).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; rfl).symm

private theorem mvpoly_poly_prop_lem_192 {σ : Type} (g : ℕ) (hg : 1 ≤ g) (k : σ) (m : ℤ)
    (hm : m.natAbs ≤ 1) :
    Bounded2 g (MvPolynomial.X k + MvPolynomial.C m) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans ?_, (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans ?_⟩
  · rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    simpa using hg
  · have h1 : ∑ e ∈ (MvPolynomial.X k : MvPolynomial σ ℤ).support,
        ((MvPolynomial.X k : MvPolynomial σ ℤ).coeff e).natAbs = 1 := by
      simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
    have h2 : ∑ e ∈ (MvPolynomial.C m : MvPolynomial σ ℤ).support,
        ((MvPolynomial.C m : MvPolynomial σ ℤ).coeff e).natAbs ≤ 1 := by
      rcases eq_or_ne m 0 with h | h
      · simp [h]
      · rw [MvPolynomial.support_C, ite_eq_right_of_eq_false _ _ (eq_false h), Finset.sum_singleton,
          MvPolynomial.coeff_zero_C]
        exact hm
    have h3 : 2 ≤ 2 ^ g := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    omega

private theorem matrix_linear_eq_lem_14036 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {f : K}
    (hf : f ∈ z.A) (m : ℤ) : z.val (f + m) = z.val f + m := by
  have hfm : f + m ∈ z.A := add_mem hf (intCast_mem z.A m)
  unfold CoreArithmeticNs62.val
  rw [dite_eq_left hfm, dite_eq_left hf]
  have : (⟨f + m, hfm⟩ : z.A) = ⟨f, hf⟩ + (m : z.A) := by ext; simp
  rw [this, map_add, map_intCast]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_112 {σ : Type} {g b X : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hgb : g ≤ b) (hX : 2 ≤ X) : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b P := by
  refine ⟨hP.1.trans hgb, ?_⟩
  calc Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 P ≤ 2 ^ g := hP.2
    _ ≤ X ^ g := Nat.pow_le_pow_left hX g
    _ ≤ X ^ b := Nat.pow_le_pow_right (by omega) hgb

private theorem matrix_linear_prop_of_mvpoly_poly_lem_228 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (hreg : MvpolyPolySumStruct8)
    {γ β : Type} [Fintype γ] [Finite β] (a' X L g : ℕ) (y : γ → 𝒢.K)
    (u : β → Derivation ℚ 𝒢.K 𝒢.K) (S : Finset (MvPolynomial γ ℤ)) (hg : 1 ≤ g) (h_ideal_mem_hyp_64 : g ≤ size L)
    (h_step_hyp_10646 : card γ ≤ g) (h_le_hyp_11354 : card γ ≤ 2 ^ a') (hs : 𝒢.s ≤ a') (ha : a' ≤ L) (hX : 2 ≤ X)
    (hS : S.card ≤ g) (h_nat_deg_hyp_62 : ∀ s ∈ S, Bounded2 g s)
    (hy : ∀ k, 𝒢.MatrixLinearNs2330 X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c)
    (zmodDef_48 : ∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → 𝒢.z.val (MvPolynomial.aeval y s) ≠ 0)
    (hli : LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 u y).row) :
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), (∀ l, Bounded2 g (τ l)) ∧
      𝒢.WittSubspaceNs36 (2 * g) X (L + sumDef_256 a' 1) (fun l => MvPolynomial.aeval y (τ l)) ∧
      LinearIndependent F (𝒢.polynomial_rings_eq_lem_4394 u fun l => MvPolynomial.aeval y (τ l)).row ∧
      (∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → ∃ l, τ l = s) ∧
      ∀ k, ∃ l, ∃ m : ℤ, MvPolynomial.aeval y (τ l) = y k + m := by
  classical
  let m : γ → ℤ := fun k => if 𝒢.z.val (y k) = 0 then 1 else 0
  let T : Finset (MvPolynomial γ ℤ) := S.filter (fun s => MvPolynomial.aeval y s ≠ 0) ∪
    Finset.univ.image fun k => MvPolynomial.X k + MvPolynomial.C (m k)
  have hshift : ∀ k, MvPolynomial.X k + MvPolynomial.C (m k) ∈ T := fun k =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hT : ∀ P ∈ T, Bounded2 g P ∧ 𝒢.z.val (MvPolynomial.aeval y P) ≠ 0 := by
    intro P hP
    rcases Finset.mem_union.mp hP with h | h
    · obtain ⟨h_step_hyp_36616, coeff_ne_zero_of_val_lem⟩ := Finset.mem_filter.mp h
      exact ⟨h_nat_deg_hyp_62 P h_step_hyp_36616, zmodDef_48 P h_step_hyp_36616 coeff_ne_zero_of_val_lem⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
      refine ⟨mvpoly_poly_prop_lem_192 g hg k (m k) (by simp only [m]; split_ifs <;> simp), ?_⟩
      rw [show MvPolynomial.aeval y (MvPolynomial.X k + MvPolynomial.C (m k)) = y k + (m k : 𝒢.K) by
        simp, matrix_linear_eq_lem_14036 𝒢.z (hy k).1.1 (m k)]
      simp only [m]
      split_ifs with h0
      · simp [h0]
      · simpa using h0
  have hmem : ∀ l, (T.equivFin.symm l : MvPolynomial γ ℤ) ∈ T := fun l => (T.equivFin.symm l).2
  refine ⟨T.card, fun l => (T.equivFin.symm l : MvPolynomial γ ℤ), fun l => (hT _ (hmem l)).1,
    ⟨?_, fun l => ⟨?_, (hT _ (hmem l)).2⟩⟩, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, two_mul]
    refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_filter_le _ _).trans hS)
      (Finset.card_image_le.trans ?_))
    simpa using h_step_hyp_10646
  · exact (hreg F 𝒢 a' X L).2.2.2.1 γ y _ hs ha hX h_le_hyp_11354 (fun k => (hy k).1)
      (polynomial_rings_prop_of_mvpoly_poly_lem_112 (hT _ (hmem l)).1 h_ideal_mem_hyp_64 hX)
  · cases nonempty_fintype β
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine (Fintype.linearIndependent_iff.mp hli) c ?_
    funext k
    have h := congrFun hc (T.equivFin ⟨_, hshift k⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h ⊢
    simpa [Germ.polynomial_rings_eq_lem_4394, Matrix.row, map_intCast] using h
  · intro s hs coeff_ne_zero_of_val_lem
    exact ⟨T.equivFin ⟨s, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, coeff_ne_zero_of_val_lem⟩)⟩, by simp⟩
  · intro k
    exact ⟨T.equivFin ⟨_, hshift k⟩, m k, by simp⟩

private theorem core_arithmetic_le_lem_6308 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ}
    (h : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b P) (hb : b ≤ b') (hX : 1 ≤ X) : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem abelian_heights_le_lem_18 (L : ℕ) : L ≤ size L :=
  ((Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self)).le

private theorem matrix_linear_le_lem_1988 (a : ℕ) : sumDef_256 a 1 + sumDef_256 a 0 ≤ sumDef_256 a 6 := by
  unfold sumDef_256
  have hx : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = x at hx ⊢
  have h5 : 2 ≤ x ^ 5 := hx.trans (Nat.le_self_pow (by norm_num) _)
  calc x ^ 1 + x ^ 0 = x + 1 := by rw [pow_one, pow_zero]
    _ ≤ x * 2 := by omega
    _ ≤ x * x ^ 5 := Nat.mul_le_mul_left _ h5
    _ = x ^ 6 := by ring

private theorem polynomial_rings_prop_lem_1620 {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L 6) :
    𝒢.SchemesCurvesNs180 a X (L + sumDef_256 a 1) 0 := by
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH h_step_hyp_47216 => h.2.2.2 H hH ?_⟩
  refine core_arithmetic_le_lem_6308 h_step_hyp_47216 (polynomial_rings_le_lem_1326 ?_) (by have := h.2.2.1; omega)
  have := matrix_linear_le_lem_1988 a
  omega

private theorem polynomial_rings_le_lem_1210 (r a : ℕ) : a ≤ polynomialRingsDef_442 r a := by
  unfold polynomialRingsDef_442
  refine (Nat.lt_pow_succ_log_self (by norm_num) a).le.trans (Nat.pow_le_pow_right two_pos ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem matrix_linear_prop_lem_430 {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}
    (𝒲 : CoreArithmeticNs88 O n) {D D' : Derivation ℚ Ω Ω} {x : Ω} (h : D x = D' x) (hD : 𝒲.MatrixLinearExpansionNs D x) :
    𝒲.MatrixLinearExpansionNs D' x := by
  unfold CoreArithmeticNs88.MatrixLinearExpansionNs at hD ⊢
  rwa [← h]

private theorem mvpoly_poly_eq_lem_1202 {K σ : Type} [Field K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ x) P =
      algebraMap K (AlgebraicClosure K) (MvPolynomial.aeval x P) :=
  MvPolynomial.aeval_algebraMap_apply _ _ _

theorem matrix_linear_eq_lem_3444 : IsMatrixLinearEqPred422 := by
  intro hlift hreg _ _ h_exists_hyp_278 F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h_closed_hyp_32
  obtain ⟨hsq, -, h_le_hyp_4028, hξ, -, hγ, hy, -, hvy, h_step_hyp_5298, hli, halg⟩ := h_closed_hyp_32
  have h_le_hyp_8424 : a ≤ polynomialRingsDef_442 r a := polynomial_rings_le_lem_1210 r a
  have hg1 : 1 ≤ polynomialRingsDef_442 r a := Nat.one_le_two_pow
  have hgg : polynomialRingsDef_442 r a ≤ a' := (Nat.le_self_pow two_ne_zero _).trans hsq
  have h_eq_hyp_8412 := polynomial_rings_prop_lem_1620 𝒢 h_le_hyp_4028
  obtain ⟨hs, h_lt_hyp_154, hX, -⟩ := h_le_hyp_4028
  have h_ideal_mem_hyp_64 : polynomialRingsDef_442 r a ≤ size L := hgg.trans (h_lt_hyp_154.trans (abelian_heights_le_lem_18 L))
  have h_le_hyp_11354 : card γ ≤ 2 ^ a' := (hγ.trans (h_le_hyp_8424.trans hgg)).trans Nat.lt_two_pow_self.le
  obtain ⟨S, v₀, hS, h_nat_deg_hyp_62, hv₀, h_step_hyp_32840⟩ :=
    mvpoly_poly_card_exists_lem_4 h_exists_hyp_278 hlift r a y ξ I v hξ.1 hvy h_step_hyp_5298 halg
  have zmodDef_48 : ∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → 𝒢.z.val (MvPolynomial.aeval y s) ≠ 0 := by
    intro s hs' coeff_ne_zero_of_val_lem
    have h_step_hyp_9776 : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a' 1) (MvPolynomial.aeval y s) :=
      (hreg F 𝒢 a' X L).2.2.2.1 γ y s hs h_lt_hyp_154 hX h_le_hyp_11354 (fun k => (hy k).1)
        (polynomial_rings_prop_of_mvpoly_poly_lem_112 (h_nat_deg_hyp_62 s hs') h_ideal_mem_hyp_64 hX)
    exact ((hreg F 𝒢 a' X (L + sumDef_256 a' 1)).2.2.2.2.1 _ h_eq_hyp_8412 h_step_hyp_9776).1 coeff_ne_zero_of_val_lem
  obtain ⟨N, τ, h_eq_hyp_8288, h_ideal_le_hyp_8, h_lin_indep_hyp_58, h_sum_mem_hyp_134, -⟩ := matrix_linear_prop_of_mvpoly_poly_lem_228 𝒢 hreg a' X L (polynomialRingsDef_442 r a) y u S
    hg1 h_ideal_mem_hyp_64 (hγ.trans h_le_hyp_8424) h_le_hyp_11354 hs h_lt_hyp_154 hX hS h_nat_deg_hyp_62 hy zmodDef_48 hli
  refine ⟨N, τ, h_eq_hyp_8288, h_ideal_le_hyp_8, h_lin_indep_hyp_58, ?_⟩
  intro v' hv' O 𝒲 D hH h_step_hyp_47996
  have helim : (Sum.elim (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ y)
      (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ ξ ∘ I)) =
      algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ Sum.elim y (ξ ∘ I) := by
    funext x
    rcases x with x | x <;> rfl
  obtain ⟨c, hc⟩ := h_step_hyp_32840 O 𝒲 D (fun P hP => by rw [helim, mvpoly_poly_eq_lem_1202]; exact hH P hP)
    (fun s hs' => by
      rw [mvpoly_poly_eq_lem_1202]
      by_cases h0 : MvPolynomial.aeval y s = 0
      · left
        rw [h0, map_zero]
      · obtain ⟨l, hl⟩ := h_sum_mem_hyp_134 s hs' h0
        rw [← hl]
        exact h_step_hyp_47996 l)
  refine ⟨fun b => ∑ i, c i * algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ((matrixDef_186 v (ξ ∘ I))⁻¹ i b),
    fun l => matrix_linear_prop_lem_430 𝒲 ?_ (hc l)⟩
  simp only [Derivation.add_apply, sum_mem_lem_2000, Derivation.smul_apply, smul_eq_mul, hv₀,
    hv', matrixLinearDef_110, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end Arithmetic2.V.SharpForm
