module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
import Proofs.MatrixLinear.SystemKernelMatrixLinear1336
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open AbcStatement Module MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.System
open Fintype (card)

private theorem abelian_heights_le_of_mvpoly_poly_lem_14 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

private theorem mvpoly_poly_supp_mem_lem_120 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private theorem mvpoly_poly_card_prop_lem_6 {ι : Type} [Fintype ι] : Bounded2 (card ι + 1) (∑ i,
    X i : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
  · rw [MvPolynomial.totalDegree_X]
    omega
  · have key : ∀ s : Finset ι, ∑ a ∈ (∑ i ∈ s, X i : MvPolynomial ι ℤ).support,
        ((∑ i ∈ s, X i : MvPolynomial ι ℤ).coeff a).natAbs ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
        refine (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans ?_
        rw [mvpoly_poly_supp_mem_lem_120]
        omega
    have h2 : card ι ≤ 2 ^ (card ι + 1) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact (key Finset.univ).trans (by rw [Finset.card_univ]; exact h2)

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [MvPolynomial.totalDegree_one]; omega, ?_⟩
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, MvPolynomial.support_monomial]
  simpa using Nat.one_le_two_pow

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y (0 : K) := by
  refine ⟨X none, MvPolynomial.X_ne_zero _, ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩, by simp⟩
  rw [mvpoly_poly_supp_mem_lem_120]
  norm_num

private abbrev artinGaloisDef_576 (S : ComplexAnalyticNs64) (h : AlgebraicIndependent ℚ S.y) : ArtinGaloisNs758 where
  K := S.K
  τ := Fin S.m ⊕ Fin S.s
  y := S.y
  indep := h

private theorem card_sum_mem_lem_58 {G : ℕ →
    ℕ} (hR : PolynomialRingsNs10.WittSubspaceNs60 G) {S : ComplexAnalyticNs64} (h : AlgebraicIndependent ℚ S.y)
    {ℓ : ℕ} {ι : Type} [Fintype ι] (t : ι → S.K) (ht : ∀ i,
        AlgOfSize ℓ S.y (t i)) (hc : card ι + 1 ≤ ℓ) :
    AlgOfSize (G ℓ) S.y (∑ i, t i) :=
  (hR (artinGaloisDef_576 S h) ℓ ι).1 t _ ht ⟨∑ i, X i, 1, witt_subspace_prop_of_mvpoly_poly_lem_190 hc mvpoly_poly_card_prop_lem_6, mvpoly_poly_eq_lem_34 ℓ,
      by simp, by simp [MvPolynomial.aeval_X]⟩

private theorem sum_mem_lem_590 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem polynomial_rings_le_lem_1326 {S : ComplexAnalyticNs64} {g g' : ℕ} (h : g ≤ g') (hS : S.PolynomialRingsNs10 g) : S.PolynomialRingsNs10 g' :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => artin_galois_prop_lem_3028 h (hS.size.1 j),
    fun l => artin_galois_prop_lem_3028 h (hS.size.2.1 l), fun i => artin_galois_prop_lem_3028 h (hS.size.2.2 i)⟩

private theorem combinatorics_graph_prop_lem_842 {S : ComplexAnalyticNs64} {g g' : ℕ} (h : g ≤ g') {κ : Type} {v : κ →
    Derivation ℚ S.K S.K}
    (core_arithmetic_eq_lem_15176 : S.MatrixLinearNs220 g v) : S.MatrixLinearNs220 g' v :=
  ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2.1, fun a i => artin_galois_prop_lem_3028 h (core_arithmetic_eq_lem_15176.2.2 a i)⟩

private theorem lin_indep_prop_lem_78 (S : ComplexAnalyticNs64) : LinearIndependent S.K S.D := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ S.K S.K => d (S.T j)) hc
  simp only [sum_mem_lem_590, S.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ,
    ite_true, Derivation.zero_apply] at h
  exact h

theorem matrix_linear_eq_lem_13348 : IsMatrixLinearEqPred1002 := by
  intro h_step_hyp_38376 h_subset_hyp_210 _ G G' hL val_fld_5846 hDL S g n r' v f γ hS core_arithmetic_eq_lem_15176 hn h_ne_zero_hyp_934 hinv h_coeff_hyp_50 hsurj hinj
  classical
  have hG : CoreArithmeticNs3170 G := hL.1
  obtain ⟨hA, hR, -⟩ := val_fld_5846
  set W := Submodule.span S.K (Set.range v) with h_eq_hyp_5796
  have hind : AlgebraicIndependent ℚ S.y := hS.indep
  have hsucc : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have up : ∀ {i j : ℕ} {x : S.K}, i ≤ j → AlgOfSize (G^[i] g) S.y x → AlgOfSize (G^[j] g) S.y x :=
    fun h hx => artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 h le_rfl) hx
  have hcard : ∀ {i k : ℕ}, 1 ≤ i → k ≤ g → k + 1 ≤ G^[i] g := by
    intro i k hi hk
    have := hG.artin_galois_le_lem_3310 i g
    omega
  have add' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i] g) S.y b →
      AlgOfSize (G^[i + 1] g) S.y (a + b) := fun ha hb => by
    rw [← hsucc]; exact (hA (artinGaloisDef_576 S hind) _ _ _ ha hb).1
  have mul' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i] g) S.y b →
      AlgOfSize (G^[i + 1] g) S.y (a * b) := fun ha hb => by
    rw [← hsucc]; exact (hA (artinGaloisDef_576 S hind) _ _ _ ha hb).2.1
  have neg' : ∀ {i : ℕ} {a : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i + 1] g) S.y (-a) :=
    fun ha => by rw [← hsucc]; exact (hA (artinGaloisDef_576 S hind) _ _ _ ha ha).2.2.1
  have inv' : ∀ {i : ℕ} {a : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i + 1] g) S.y a⁻¹ :=
    fun ha => by rw [← hsucc]; exact (hA (artinGaloisDef_576 S hind) _ _ _ ha ha).2.2.2.1
  have sub' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i] g) S.y b →
      AlgOfSize (G^[i + 2] g) S.y (a - b) := fun ha hb => by
    rw [sub_eq_add_neg]; exact add' (up (Nat.le_succ _) ha) (neg' hb)
  have div' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i] g) S.y b →
      AlgOfSize (G^[i + 2] g) S.y (a / b) := fun ha hb => by
    rw [div_eq_mul_inv]; exact mul' (up (Nat.le_succ _) ha) (inv' hb)
  have sum' : ∀ {i k : ℕ} (t : Fin k → S.K), 1 ≤ i → k ≤ g → (∀ j, AlgOfSize (G^[i] g) S.y (t j)) →
      AlgOfSize (G^[i + 1] g) S.y (∑ j, t j) := fun t hi hk ht => by
    rw [← hsucc]; exact card_sum_mem_lem_58 hR hind t ht (by simpa using hcard hi hk)
  have h_step_hyp_26384 : AlgOfSize (G^[1] g) S.y 0 :=
    artin_galois_prop_lem_3028 (by have := hG.artin_galois_le_lem_3310 1 g; omega) (matrix_linear_le_lem_1434 S.y)
  have core_arithmetic_eq_lem_18438 : AlgOfSize (G^[2] g) S.y 1 := by
    have h := (hA (artinGaloisDef_576 S hind) _ _ _ h_step_hyp_26384 h_step_hyp_26384).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [hsucc] at h
    simpa using h
  have h_step_hyp_24882 : ∀ j i, AlgOfSize (G^[2] g) S.y (S.D j (S.T i)) := fun j i => by
    rw [S.dual]
    split_ifs
    · exact core_arithmetic_eq_lem_18438
    · exact up (by norm_num) h_step_hyp_26384
  have h_step_hyp_45240 : S.MatrixLinearNs220 (G^[2] g) S.D :=
    ⟨fun a x hx => S.vertical a x hx, lin_indep_prop_lem_78 S, h_step_hyp_24882⟩
  have h_step_hyp_45532 : ∀ i, S.PolynomialRingsNs10 (G^[i] g) := fun i => polynomial_rings_le_lem_1326 (hG.core_arithmetic_le_lem_262 i g) hS
  have matrix_linear_eq_lem_4296 : S.MatrixLinearNs220 (G^[2] g) v := combinatorics_graph_prop_lem_842 (hG.core_arithmetic_le_lem_262 2 g) core_arithmetic_eq_lem_15176
  have expand : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → d = ∑ j, d (S.T j) • S.D j :=
    fun d hd => h_step_hyp_38376 S.K S.κ S.s S.T S.D S.basis ⟨fun i x hx => S.vertical i x hx, S.dual⟩ d hd
  obtain ⟨-, -, -, h_eq_hyp_1426⟩ := hDL S g (Fin r') v hS core_arithmetic_eq_lem_15176
  obtain ⟨nu, u, h_step_hyp_48592, h_step_hyp_59656⟩ := h_eq_hyp_1426 Empty (fun e => e.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with h_step_hyp_56340
  have hV2 : S.MatrixLinearNs220 (G^[2] g) V := combinatorics_graph_prop_lem_842 (hG.core_arithmetic_le_lem_2330 (i :=
      1) (by norm_num) le_rfl) h_step_hyp_48592
  obtain ⟨-, -, hc3, -⟩ := hDL S (G^[2] g) _ V (h_step_hyp_45532 2) hV2
  have h_submodule_mem_hyp_80 : ∀ j, S.D j ∈ Submodule.span S.K (Set.range V) := fun j =>
    (h_step_hyp_59656 (S.D j)).2 ⟨fun x hx => S.vertical j x hx, fun m => m.elim⟩
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun S.K).1 (h_submodule_mem_hyp_80 j)
  have h_step_hyp_48326 : ∀ j a, AlgOfSize (G^[3] g) S.y (cf j a) := fun j a => by
    rw [← hsucc]; exact hc3 (cf j) (fun i => by rw [hcf j]; exact h_step_hyp_24882 j i) a
  obtain ⟨-, h_step_hyp_51604, -, -⟩ := hDL S (G^[2] g) _ v (h_step_hyp_45532 2) matrix_linear_eq_lem_4296
  obtain ⟨-, h_step_hyp_21086, -, -⟩ := hDL S (G^[2] g) _ S.D (h_step_hyp_45532 2) h_step_hyp_45240
  have hf2 : ∀ i, AlgOfSize (G^[2] g) S.y (f i) := fun i => up (Nat.zero_le 2) (h_ne_zero_hyp_934 i).1
  have h_step_hyp_56298 : ∀ i, AlgOfSize (G^[2] g) S.y (γ i) := fun i => up (Nat.zero_le 2) (h_ne_zero_hyp_934 i).2
  have hvf : ∀ a i, AlgOfSize (G^[3] g) S.y (v a (f i)) := fun a i =>
      by rw [← hsucc]; exact h_step_hyp_51604 a _ (hf2 i)
  have h_step_hyp_61188 : ∀ a i, AlgOfSize (G^[3] g) S.y (v a (γ i)) := fun a i =>
      by rw [← hsucc]; exact h_step_hyp_51604 a _ (h_step_hyp_56298 i)
  have hDf : ∀ j i, AlgOfSize (G^[3] g) S.y (S.D j (f i)) := fun j i => by
    rw [← hsucc]; exact h_step_hyp_21086 j _ (hf2 i)
  have h_step_hyp_13162 : ∀ j i, AlgOfSize (G^[3] g) S.y (S.D j (γ i)) := fun j i => by
    rw [← hsucc]; exact h_step_hyp_21086 j _ (h_step_hyp_56298 i)
  have hq : ∀ (d : Derivation ℚ S.K S.K) i, AlgOfSize (G^[3] g) S.y (d (f i)) →
      AlgOfSize (G^[5] g) S.y (d (f i) / f i) := fun d i h => div' h (up (by norm_num) (hf2 i))
  have h_step_hyp_51758 : ∀ d : Derivation ℚ S.K S.K, (∀ i, AlgOfSize (G^[3] g) S.y (d (f i))) →
      AlgOfSize (G^[7] g) S.y (sumDef_378 f γ d) := fun d h =>
    sum' (fun i => γ i * (d (f i) / f i)) (by norm_num) hn fun i =>
        mul' (up (by norm_num) (h_step_hyp_56298 i)) (hq d i (h i))
  have h_step_hyp_14588 : ∀ j a, AlgOfSize (G^[9] g) S.y (submoduleSumDef_2 f γ (S.D j) (v a)) := fun j a =>
    sum' (fun i => v a (γ i) * (S.D j (f i) / f i) - S.D j (γ i) *
        (v a (f i) / f i)) (by norm_num) hn fun i =>
      sub' (mul' (up (by norm_num) (h_step_hyp_61188 a i)) (hq _ i (hDf j i))) (mul' (up (by norm_num) (h_step_hyp_13162 j i))
          (hq _ i (hvf a i)))
  obtain ⟨IsTensorLiouvilleExistsPred64, hBD⟩ : ∃ IsTensorLiouvilleExistsPred64 : Fin S.s → Fin r' → S.K, ∀ j a,
      IsTensorLiouvilleExistsPred64 j a = submoduleSumDef_2 f γ (S.D j) (v a) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_step_hyp_42634, h_step_hyp_38582⟩ : ∃ h_step_hyp_42634 : Fin nu → Fin S.s → S.K, ∀ k j, h_step_hyp_42634 k j = cf j (.inr k) := ⟨_,
      fun _ _ => rfl⟩
  obtain ⟨h_step_hyp_14908, h_step_hyp_62952⟩ : ∃ h_step_hyp_14908 : Fin S.s → S.K, ∀ j, h_step_hyp_14908 j = sumDef_378 f γ (S.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_hyp_61330, h_step_hyp_61556⟩ : ∃ h_step_hyp_61330 : Fin r' × Fin r' → Fin S.s → S.K, ∀ p j,
      h_step_hyp_61330 p j = IsTensorLiouvilleExistsPred64 j p.1 * sumDef_378 f γ (v p.2) - IsTensorLiouvilleExistsPred64 j p.2 * sumDef_378 f γ (v p.1) := ⟨_, fun _ _ =>
          rfl⟩
  have h_le_hyp_7178 : ∀ k j, AlgOfSize (G^[12] g) S.y (h_step_hyp_42634 k j) := fun k j => by
    rw [h_step_hyp_38582]; exact up (by norm_num) (h_step_hyp_48326 j _)
  have h_step_hyp_28214 : ∀ j, AlgOfSize (G^[12] g) S.y (h_step_hyp_14908 j) := fun j => by
    rw [h_step_hyp_62952]; exact up (by norm_num) (h_step_hyp_51758 _ (hDf j))
  have h_step_hyp_28524 : ∀ p j, AlgOfSize (G^[12] g) S.y (h_step_hyp_61330 p j) := fun p j => by
    rw [h_step_hyp_61556, hBD, hBD]
    exact sub' (mul' (h_step_hyp_14588 j p.1) (up (by norm_num) (h_step_hyp_51758 _ (hvf p.2))))
      (mul' (h_step_hyp_14588 j p.2) (up (by norm_num) (h_step_hyp_51758 _ (hvf p.1))))

  have h_step_hyp_22318 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      d = ∑ a, (∑ j, cf j a * d (S.T j)) • V a := fun d hd => by
    conv_lhs => rw [expand d hd]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h_mem_hyp_46 : ∀ d ∈ W, ∀ x ∈ S.κ, d x = 0 := fun d hd =>
    ((h_step_hyp_59656 d).1 (Submodule.span_mono
      (Set.range_subset_iff.2 fun a => ⟨Sum.inl a, rfl⟩ : Set.range v ⊆ Set.range V) hd)).1
  have h_mem_hyp_2280 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ W ↔ ∀ k, ∑ j, h_step_hyp_42634 k j * d (S.T j) = 0) := by
    intro d hd
    simp only [h_step_hyp_38582]
    constructor
    · intro hW k
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (S.T j)) - Sum.elim c 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← h_step_hyp_22318 d hd, Fintype.sum_sum_type]
        simp [h_step_hyp_56340, hc]
      have := Fintype.linearIndependent_iff.1 h_step_hyp_48592.2.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [h_step_hyp_22318 d hd, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)) ?_
      simp [h]
  have h_step_hyp_50184 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      sumDef_378 f γ d = ∑ j, h_step_hyp_14908 j * d (S.T j) := by
    intro d hd
    conv_lhs => rw [expand d hd]
    rw [← matrix_linear_eq_lem_6870, map_sum]
    simp only [map_smul, matrix_linear_eq_lem_6870, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h_step_hyp_62952, mul_comm]
  have h_step_hyp_8472 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a,
      matrixLinearDef_312 f γ d (v a) = ∑ j, IsTensorLiouvilleExistsPred64 j a * d (S.T j) := by
    intro d hd a
    conv_lhs => rw [expand d hd]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, matrix_linear_eq_lem_3432, hBD, mul_comm]
  have h_step_hyp_39758 : ∀ c : Fin r' → S.K, sumDef_378 f γ (∑ a, c a • v a) = ∑ a, c a * sumDef_378 f γ (v a) :=
      fun c => by
    rw [← matrix_linear_eq_lem_6870, map_sum]
    simp only [map_smul, matrix_linear_eq_lem_6870, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := h_coeff_hyp_50
  obtain ⟨w₀, h_step_hyp_1206, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have h_step_hyp_60164 : sumDef_378 f γ w₀ = 1 := by
    simp only [sumDef_378, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ a, sumDef_378 f γ (v a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 h_step_hyp_1206
    rw [← hc, h_step_hyp_39758] at h_step_hyp_60164
    simp [hcon] at h_step_hyp_60164
  have h_sum_hyp_68 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a b,
      ∑ j, h_step_hyp_61330 (a, b) j * d (S.T j) =
        matrixLinearDef_312 f γ d (v a) * sumDef_378 f γ (v b) - matrixLinearDef_312 f γ d (v b) * sumDef_378 f γ (v a) :=
            by
    intro d hd a b
    rw [h_step_hyp_8472 d hd a, h_step_hyp_8472 d hd b, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h_step_hyp_61556]; ring
  have h_integral_hyp_2 : ∀ d ∈ IsSubmoduleSubmoduleIffPred W f γ, ((∀ x ∈ IsSubmoduleSubmoduleIffPred W f γ, matrixLinearDef_312 f γ d x = 0) ↔
      ∀ a b, matrixLinearDef_312 f γ d (v a) * sumDef_378 f γ (v b) - matrixLinearDef_312 f γ d (v b) *
          sumDef_378 f γ (v a) = 0) := by
    intro d _
    constructor
    · intro h a b
      have hx : sumDef_378 f γ (v b) • v a - sumDef_378 f γ (v a) • v b ∈ IsSubmoduleSubmoduleIffPred W f γ := by
        refine submodule_iff_lem_206.2 ⟨W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩))
          (W.smul_mem _ (Submodule.subset_span ⟨b, rfl⟩)), ?_⟩
        rw [← matrix_linear_eq_lem_6870, map_sub, map_smul, map_smul, matrix_linear_eq_lem_6870, matrix_linear_eq_lem_6870,
            smul_eq_mul,
          smul_eq_mul]
        ring
      have := h _ hx
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    · intro h x hx
      obtain ⟨hxW, hx0⟩ := submodule_iff_lem_206.1 hx
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hxW
      rw [h_step_hyp_39758] at hx0
      have key : sumDef_378 f γ (v a₀) * matrixLinearDef_312 f γ d (∑ a, c a • v a) = 0 := by
        rw [map_sum, Finset.mul_sum]
        calc ∑ a, sumDef_378 f γ (v a₀) * matrixLinearDef_312 f γ d (c a • v a)
            = ∑ a, matrixLinearDef_312 f γ d (v a₀) * (c a * sumDef_378 f γ (v a)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [map_smul, smul_eq_mul]
                linear_combination c a * h a a₀
          _ = 0 := by rw [← Finset.mul_sum, hx0, mul_zero]
      exact (mul_eq_zero.1 key).resolve_left ha₀
  have h_iff_hyp_78 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → (d ∈ IsSubmoduleSubmoduleIffPred W f γ ↔
      (∀ k, ∑ j, h_step_hyp_42634 k j * d (S.T j) = 0) ∧ ∑ j, h_step_hyp_14908 j * d (S.T j) = 0) := fun d hd => by
    rw [submodule_iff_lem_206, h_mem_hyp_2280 d hd, h_step_hyp_50184 d hd]
  have val_fld_892 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f γ) (matrixLinearDef_312 f γ) ↔ ((∀ k, ∑ j, h_step_hyp_42634 k j * d (S.T j) = 0) ∧
        ∑ j, h_step_hyp_14908 j * d (S.T j) = 0) ∧ ∀ p, ∑ j, h_step_hyp_61330 p j * d (S.T j) = 0) := fun d hd => by
    rw [matrix_linear_iff_of_submodule_lem_22, ← h_iff_hyp_78 d hd]
    constructor
    · rintro ⟨hH, h⟩
      exact ⟨hH, fun ⟨a, b⟩ => by rw [h_sum_hyp_68 d hd]; exact (h_integral_hyp_2 d hH).1 h a b⟩
    · rintro ⟨hH, h⟩
      exact ⟨hH, (h_integral_hyp_2 d hH).2 fun a b => by rw [← h_sum_hyp_68 d hd]; exact h (a, b)⟩

  obtain ⟨-, -, -, h_le_hyp_9678⟩ := hDL S (G^[12] g) (Fin 0) (fun a => a.elim0) (h_step_hyp_45532 12)
    ⟨fun a => a.elim0, linearIndependent_empty_type, fun a => a.elim0⟩
  obtain ⟨nR, IsPolynomialRingsExistsPred342, h_step_hyp_46156, h_submodule_hyp_38⟩ := h_le_hyp_9678 ((Fin nu ⊕ Unit) ⊕ (Fin r' × Fin r'))
    (Sum.elim (Sum.elim h_step_hyp_42634 fun _ => h_step_hyp_14908) h_step_hyp_61330)
    (by rintro ((k | _) | p) i; exacts [h_le_hyp_7178 k i, h_step_hyp_28214 i, h_step_hyp_28524 p i]) (fun _ a => a.elim0)
  have h_supp_subset_hyp_20 : Submodule.span S.K (Set.range IsPolynomialRingsExistsPred342) = logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f γ) (matrixLinearDef_312 f γ) := by
    have hr : Set.range (Sum.elim (fun a : Fin 0 => a.elim0) IsPolynomialRingsExistsPred342) = Set.range IsPolynomialRingsExistsPred342 := by
      rw [Set.Sum.elim_range]
      simp
    ext d
    rw [← hr, h_submodule_hyp_38]
    constructor
    · rintro ⟨hd, h⟩
      exact (val_fld_892 d hd).2 ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · intro hd
      have h_step_hyp_42908 : ∀ x ∈ S.κ, d x = 0 := h_mem_hyp_46 d (submodule_iff_lem_206.1 (matrix_linear_iff_of_submodule_lem_22.1 hd).1).1
      obtain ⟨⟨h1, h2⟩, h3⟩ := (val_fld_892 d h_step_hyp_42908).1 hd
      exact ⟨h_step_hyp_42908, by rintro ((k | _) | p); exacts [h1 k, h2, h3 p]⟩
  have h_mem_hyp_98 : S.MatrixLinearNs220 (G^[13] g) IsPolynomialRingsExistsPred342 := by
    have hli : LinearIndependent S.K IsPolynomialRingsExistsPred342 := by
      have := (linearIndependent_sum.1 h_step_hyp_46156.2.1).2.1
      rwa [Sum.elim_comp_inr] at this
    have : S.MatrixLinearNs220 (G (G^[12] g)) IsPolynomialRingsExistsPred342 := ⟨fun a => h_step_hyp_46156.1 (.inr a), hli, fun a i =>
        h_step_hyp_46156.2.2 (.inr a) i⟩
    rwa [hsucc] at this
  have h_mem_hyp_2870 : ∀ a, IsPolynomialRingsExistsPred342 a ∈ logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f γ) (matrixLinearDef_312 f γ) := fun a =>
    h_supp_subset_hyp_20 ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨-, -, -, h_step_hyp_22158⟩ := hDL S (G^[13] g) _ IsPolynomialRingsExistsPred342 (h_step_hyp_45532 13) h_mem_hyp_98
  obtain ⟨matrix_linear_le_lem_2276, h, h_step_hyp_21778, h_step_hyp_55026⟩ := h_step_hyp_22158 (Fin nu ⊕ Unit) (Sum.elim h_step_hyp_42634 fun _ => h_step_hyp_14908)
    (by rintro (k | _) i; exacts [up (by norm_num) (h_le_hyp_7178 k i), up (by norm_num) (h_step_hyp_28214 i)])
    (by
      intro m a
      have := (h_iff_hyp_78 (IsPolynomialRingsExistsPred342 a) (h_mem_hyp_98.1 a)).1 (matrix_linear_iff_of_submodule_lem_22.1 (h_mem_hyp_2870 a)).1
      rcases m with k | _
      exacts [this.1 k, this.2])
  have h_step_hyp_47808 : Submodule.span S.K (Set.range (Sum.elim IsPolynomialRingsExistsPred342 h)) = IsSubmoduleSubmoduleIffPred W f γ := by
    ext d
    rw [h_step_hyp_55026]
    constructor
    · rintro ⟨hd, hm⟩
      exact (h_iff_hyp_78 d hd).2 ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · intro hd
      have h_step_hyp_42908 := h_mem_hyp_46 d (submodule_iff_lem_206.1 hd).1
      obtain ⟨h1, h2⟩ := (h_iff_hyp_78 d h_step_hyp_42908).1 hd
      exact ⟨h_step_hyp_42908, by rintro (k | _); exacts [h1 k, h2]⟩
  have hF0 : S.MatrixLinearNs220 (G^[14] g) (Sum.elim IsPolynomialRingsExistsPred342 h) := by
    rwa [hsucc] at h_step_hyp_21778
  have h_mem_hyp_218 : ∀ x, Sum.elim IsPolynomialRingsExistsPred342 h x ∈ IsSubmoduleSubmoduleIffPred W f γ := fun x =>
      h_step_hyp_47808 ▸ Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨-, -, -, h_step_hyp_59248⟩ := hDL S (G^[14] g) _ (Sum.elim IsPolynomialRingsExistsPred342 h) (h_step_hyp_45532 14) hF0
  obtain ⟨ne, e, h_step_hyp_21418, h_step_hyp_13090⟩ := h_step_hyp_59248 (Fin nu) h_step_hyp_42634 (fun k i => up (by norm_num) (h_le_hyp_7178 k i))
    (fun k x => (h_mem_hyp_2280 _ (hF0.1 x)).1 (submodule_iff_lem_206.1 (h_mem_hyp_218 x)).1 k)
  have h_step_hyp_38166 : Submodule.span S.K (Set.range (Sum.elim (Sum.elim IsPolynomialRingsExistsPred342 h) e)) = W := by
    ext d
    rw [h_step_hyp_13090]
    exact ⟨fun ⟨hd, hm⟩ => (h_mem_hyp_2280 d hd).2 hm, fun hd => ⟨h_mem_hyp_46 d hd, (h_mem_hyp_2280 d (h_mem_hyp_46 d hd)).1 hd⟩⟩
  have h_disjoint_hyp_38 : Disjoint (IsSubmoduleSubmoduleIffPred W f γ) (Submodule.span S.K (Set.range e)) := by
    have := (linearIndependent_sum.1 h_step_hyp_21418.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, h_step_hyp_47808] at this
  have h_lin_indep_hyp_32 : LinearIndependent S.K e := by
    have := (linearIndependent_sum.1 h_step_hyp_21418.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  have h_step_hyp_45142 : ∀ k, e k ∈ W := fun k => h_step_hyp_38166 ▸ Submodule.subset_span ⟨.inr k, rfl⟩
  have hne1 : ne ≤ 1 := by
    let φ : (Fin ne → S.K) →ₗ[S.K] S.K := matrixLinearDef_108 f γ ∘ₗ Fintype.linearCombination S.K e
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro t ht
      have hmem : ∑ k, t k • e k ∈ IsSubmoduleSubmoduleIffPred W f γ :=
        submodule_iff_lem_206.2 ⟨W.sum_mem fun k _ => W.smul_mem _ (h_step_hyp_45142 k), by
          rw [← matrix_linear_eq_lem_6870]; exact ht⟩
      have h_mem_hyp_2002 : ∑ k, t k • e k ∈ Submodule.span S.K (Set.range e) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      exact funext (Fintype.linearIndependent_iff.1 h_lin_indep_hyp_32 t
          (Submodule.disjoint_def.1 h_disjoint_hyp_38 _ hmem h_mem_hyp_2002))
    have := LinearMap.finrank_le_finrank_of_injective hφ
    simpa using this
  have h_step_hyp_11710 : ne ≠ 0 := by
    rintro rfl
    have hr : Set.range (Sum.elim (Sum.elim IsPolynomialRingsExistsPred342 h) e) = Set.range (Sum.elim IsPolynomialRingsExistsPred342 h) := by
      rw [Set.Sum.elim_range (Sum.elim IsPolynomialRingsExistsPred342 h) e]
      simp
    have h_mem_hyp_2460 : w₀ ∈ IsSubmoduleSubmoduleIffPred W f γ := by
      rw [← h_step_hyp_47808, ← hr, h_step_hyp_38166]
      exact h_step_hyp_1206
    rw [(submodule_iff_lem_206.1 h_mem_hyp_2460).2] at h_step_hyp_60164
    exact zero_ne_one h_step_hyp_60164
  obtain rfl : ne = 1 := by omega
  let b : (Fin nR ⊕ Fin matrix_linear_le_lem_2276) ⊕ Unit → Derivation ℚ S.K S.K := Sum.elim (Sum.elim IsPolynomialRingsExistsPred342 h) fun _ => e 0
  have h_step_hyp_19668 : b = Sum.elim (Sum.elim IsPolynomialRingsExistsPred342 h) e ∘ Sum.map id (fun _ => (0 : Fin 1)) := by
    funext x
    rcases x with x | _ <;> rfl
  have h_eq_hyp_2418 : Function.Injective (Sum.map id (fun _ : Unit =>
      (0 : Fin 1)) : (Fin nR ⊕ Fin matrix_linear_le_lem_2276) ⊕ Unit → _) :=
    Sum.map_injective.2 ⟨Function.injective_id, fun _ _ _ => rfl⟩
  have h_step_hyp_51164 : S.MatrixLinearNs220 (G^[15] g) b := by
    have : S.MatrixLinearNs220 (G (G^[14] g)) b := by
      rw [h_step_hyp_19668]
      exact ⟨fun x => h_step_hyp_21418.1 _, h_step_hyp_21418.2.1.comp _ h_eq_hyp_2418, fun x i => h_step_hyp_21418.2.2 _ i⟩
    rwa [hsucc] at this
  have hrange : Set.range b = Set.range (Sum.elim (Sum.elim IsPolynomialRingsExistsPred342 h) e) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rcases y with y | _
      exacts [⟨.inl y, rfl⟩, ⟨.inr 0, rfl⟩]
    · rintro ⟨y, rfl⟩
      rcases y with y | k
      · exact ⟨.inl y, rfl⟩
      · exact ⟨.inr (), by rw [Subsingleton.elim k 0]; rfl⟩
  obtain ⟨-, h_step_hyp_48354⟩ := finrank_card_lt_lem hi₀ hsurj hinj
  have h_le_hyp_9776 : Submodule.span S.K (Set.range h) ≤ IsSubmoduleSubmoduleIffPred W f γ :=
    h_step_hyp_47808 ▸ Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨.inr a, rfl⟩)
  obtain ⟨-, h_step_hyp_2978⟩ := finrank_card_le_of_submodule_lem hi₀ hinj h_le_hyp_9776
  have h_lin_indep_hyp_136 : LinearIndependent S.K h := by
    have := (linearIndependent_sum.1 h_step_hyp_21778.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  rw [← h_supp_subset_hyp_20, finrank_span_eq_card h_mem_hyp_98.2.1, Fintype.card_fin, Fintype.card_fin] at h_step_hyp_48354
  rw [finrank_span_eq_card h_lin_indep_hyp_136, Fintype.card_fin, Fintype.card_fin] at h_step_hyp_2978
  have h_disjoint_hyp_12 : Disjoint (logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f γ) (matrixLinearDef_312 f γ)) (Submodule.span S.K
      (Set.range h)) := by
    have := (linearIndependent_sum.1 h_step_hyp_21778.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, h_supp_subset_hyp_20] at this
  have h_le_hyp_7262 : IsSubmoduleSubmoduleIffPred W f γ ≤
      logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f γ) (matrixLinearDef_312 f γ) ⊔ Submodule.span S.K (Set.range h) := by
    intro x hx
    rw [← h_step_hyp_47808, Set.Sum.elim_range, Submodule.span_union, h_supp_subset_hyp_20] at hx
    exact hx
  have he0 : sumDef_378 f γ (e 0) ≠ 0 := fun h0 =>
    h_lin_indep_hyp_32.ne_zero 0 (Submodule.disjoint_def.1 h_disjoint_hyp_38 _ (submodule_iff_lem_206.2 ⟨h_step_hyp_45142 0, h0⟩)
      (Submodule.subset_span ⟨0, rfl⟩))
  refine ⟨nR, matrix_linear_le_lem_2276, b, h_step_hyp_48354, h_step_hyp_2978, combinatorics_graph_prop_lem_842 ?_ h_step_hyp_51164, ?_, ?_, ?_, he0, ?_, ?_⟩
  · exact (hG.core_arithmetic_le_lem_2330 (by norm_num : 15 ≤ 99) le_rfl).trans (hL.2 g)
  · rw [hrange, h_step_hyp_38166]
  · show IsSubmoduleMemPred (Submodule.span S.K (Set.range IsPolynomialRingsExistsPred342))
    rw [h_supp_subset_hyp_20]
    exact matrix_linear_prop_lem_2524 h_subset_hyp_210 hinv
  · intro x
    exact (submodule_iff_lem_206.1 (h_mem_hyp_218 x)).2
  · intro a x
    exact (matrix_linear_eq_lem_13696 h_subset_hyp_210 (matrix_linear_iff_of_submodule_lem_22.1 (h_mem_hyp_2870 a)).1 (h_mem_hyp_218 x)).trans
      ((matrix_linear_iff_of_submodule_lem_22.1 (h_mem_hyp_2870 a)).2 _ (h_mem_hyp_218 x))
  · exact det_ne_zero_of_fin_place_matrix_lem h_subset_hyp_210 h_le_hyp_9776 h_disjoint_hyp_12 h_le_hyp_7262 h_lin_indep_hyp_136 rfl

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
