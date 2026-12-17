module
public import Proofs.Derivation.DerivationMatrixDet3
import Proofs.Derivation.DerivationMatrixDet15
import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_4157 Module MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370
open aux_sym_5167.V.aux_sym_6479.aux_sym_66.System
open Fintype (card)

private theorem aux_le_lem_4107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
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

private theorem mvpoly_coeff_eq_lem_66 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, aux_sym_6714 h hb, he⟩

private theorem mvpoly_sum_lem_18 {ι : Type} [Fintype ι] : aux_sym_388 (card ι + 1) (∑ i,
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
        refine (aux_le_lem_4107 _ _).trans ?_
        rw [mvpoly_coeff_eq_lem_66]
        omega
    have h2 : card ι ≤ 2 ^ (card ι + 1) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact (key Finset.univ).trans (by rw [Finset.card_univ]; exact h2)

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [MvPolynomial.totalDegree_one]; omega, ?_⟩
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, MvPolynomial.support_monomial]
  simpa using Nat.one_le_two_pow

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 1 y (0 : K) := by
  refine ⟨X none, MvPolynomial.X_ne_zero _, ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩, by simp⟩
  rw [mvpoly_coeff_eq_lem_66]
  norm_num

private abbrev auxDef_4941 (S : AuxStruct121) (h : AlgebraicIndependent ℚ S.y) : AuxNs1828 where
  K := S.K
  τ := Fin S.m ⊕ Fin S.s
  y := S.y
  indep := h

private theorem sum_lem_166 {G : ℕ →
    ℕ} (hR : AuxNs32.aux_sym_309 G) {S : AuxStruct121} (h : AlgebraicIndependent ℚ S.y)
    {ℓ : ℕ} {ι : Type} [Fintype ι] (t : ι → S.K) (ht : ∀ i,
        aux_sym_9536 ℓ S.y (t i)) (hc : card ι + 1 ≤ ℓ) :
    aux_sym_9536 (G ℓ) S.y (∑ i, t i) :=
  (hR (auxDef_4941 S h) ℓ ι).1 t _ ht ⟨∑ i, X i, 1, aux_sym_6714 hc mvpoly_sum_lem_18, aux_sym_413 ℓ,
      by simp, by simp [MvPolynomial.aeval_X]⟩

private theorem sum_eq_lem_245 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem aux_sym_7553 {S : AuxStruct121} {g g' : ℕ} (h : g ≤ g') (hS : S.AuxNs32 g) : S.AuxNs32 g' :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => aux_sym_10705 h (hS.size.1 j),
    fun l => aux_sym_10705 h (hS.size.2.1 l), fun i => aux_sym_10705 h (hS.size.2.2 i)⟩

private theorem aux_sym_6036 {S : AuxStruct121} {g g' : ℕ} (h : g ≤ g') {κ : Type} {v : κ →
    Derivation ℚ S.K S.K}
    (aux_sym_6589 : S.AuxNs670 g v) : S.AuxNs670 g' v :=
  ⟨aux_sym_6589.1, aux_sym_6589.2.1, fun a i => aux_sym_10705 h (aux_sym_6589.2.2 a i)⟩

private theorem lin_indep_lem_56 (S : AuxStruct121) : LinearIndependent S.K S.D := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ S.K S.K => d (S.T j)) hc
  simp only [sum_eq_lem_245, S.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ,
    ite_true, Derivation.zero_apply] at h
  exact h

theorem aux_lem_31721 : auxDef_7295 := by
  intro h_step_33882 h_step_46061 _ G G' hL aux_sym_9614 hDL S g n r' v f γ hS aux_sym_6589 hn h_step_26153 hinv h_step_33313 hsurj hinj
  classical
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨hA, hR, -⟩ := aux_sym_9614
  set W := Submodule.span S.K (Set.range v) with h_step_33335
  have hind : AlgebraicIndependent ℚ S.y := hS.indep
  have hsucc : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have up : ∀ {i j : ℕ} {x : S.K}, i ≤ j → aux_sym_9536 (G^[i] g) S.y x → aux_sym_9536 (G^[j] g) S.y x :=
    fun h hx => aux_sym_10705 (hG.aux_sym_3857 h le_rfl) hx
  have hcard : ∀ {i k : ℕ}, 1 ≤ i → k ≤ g → k + 1 ≤ G^[i] g := by
    intro i k hi hk
    have := hG.aux_le_lem_9459 i g
    omega
  have add' : ∀ {i : ℕ} {a b : S.K}, aux_sym_9536 (G^[i] g) S.y a → aux_sym_9536 (G^[i] g) S.y b →
      aux_sym_9536 (G^[i + 1] g) S.y (a + b) := fun ha hb => by
    rw [← hsucc]; exact (hA (auxDef_4941 S hind) _ _ _ ha hb).1
  have mul' : ∀ {i : ℕ} {a b : S.K}, aux_sym_9536 (G^[i] g) S.y a → aux_sym_9536 (G^[i] g) S.y b →
      aux_sym_9536 (G^[i + 1] g) S.y (a * b) := fun ha hb => by
    rw [← hsucc]; exact (hA (auxDef_4941 S hind) _ _ _ ha hb).2.1
  have neg' : ∀ {i : ℕ} {a : S.K}, aux_sym_9536 (G^[i] g) S.y a → aux_sym_9536 (G^[i + 1] g) S.y (-a) :=
    fun ha => by rw [← hsucc]; exact (hA (auxDef_4941 S hind) _ _ _ ha ha).2.2.1
  have inv' : ∀ {i : ℕ} {a : S.K}, aux_sym_9536 (G^[i] g) S.y a → aux_sym_9536 (G^[i + 1] g) S.y a⁻¹ :=
    fun ha => by rw [← hsucc]; exact (hA (auxDef_4941 S hind) _ _ _ ha ha).2.2.2.1
  have sub' : ∀ {i : ℕ} {a b : S.K}, aux_sym_9536 (G^[i] g) S.y a → aux_sym_9536 (G^[i] g) S.y b →
      aux_sym_9536 (G^[i + 2] g) S.y (a - b) := fun ha hb => by
    rw [sub_eq_add_neg]; exact add' (up (Nat.le_succ _) ha) (neg' hb)
  have div' : ∀ {i : ℕ} {a b : S.K}, aux_sym_9536 (G^[i] g) S.y a → aux_sym_9536 (G^[i] g) S.y b →
      aux_sym_9536 (G^[i + 2] g) S.y (a / b) := fun ha hb => by
    rw [div_eq_mul_inv]; exact mul' (up (Nat.le_succ _) ha) (inv' hb)
  have sum' : ∀ {i k : ℕ} (t : Fin k → S.K), 1 ≤ i → k ≤ g → (∀ j, aux_sym_9536 (G^[i] g) S.y (t j)) →
      aux_sym_9536 (G^[i + 1] g) S.y (∑ j, t j) := fun t hi hk ht => by
    rw [← hsucc]; exact sum_lem_166 hR hind t ht (by simpa using hcard hi hk)
  have h_step_23334 : aux_sym_9536 (G^[1] g) S.y 0 :=
    aux_sym_10705 (by have := hG.aux_le_lem_9459 1 g; omega) (aux_lem_19447 S.y)
  have aux_sym_7970 : aux_sym_9536 (G^[2] g) S.y 1 := by
    have h := (hA (auxDef_4941 S hind) _ _ _ h_step_23334 h_step_23334).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [hsucc] at h
    simpa using h
  have h_step_22027 : ∀ j i, aux_sym_9536 (G^[2] g) S.y (S.D j (S.T i)) := fun j i => by
    rw [S.dual]
    split_ifs
    · exact aux_sym_7970
    · exact up (by norm_num) h_step_23334
  have h_step_39949 : S.AuxNs670 (G^[2] g) S.D :=
    ⟨fun a x hx => S.vertical a x hx, lin_indep_lem_56 S, h_step_22027⟩
  have h_step_40194 : ∀ i, S.AuxNs32 (G^[i] g) := fun i => aux_sym_7553 (hG.aux_sym_582 i g) hS
  have aux_sym_3543 : S.AuxNs670 (G^[2] g) v := aux_sym_6036 (hG.aux_sym_582 2 g) aux_sym_6589
  have expand : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → d = ∑ j, d (S.T j) • S.D j :=
    fun d hd => h_step_33882 S.K S.κ S.s S.T S.D S.basis ⟨fun i x hx => S.vertical i x hx, S.dual⟩ d hd
  obtain ⟨-, -, -, h_step_8279⟩ := hDL S g (Fin r') v hS aux_sym_6589
  obtain ⟨nu, u, h_step_43005, h_step_52801⟩ := h_step_8279 Empty (fun e => e.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with h_step_49860
  have hV2 : S.AuxNs670 (G^[2] g) V := aux_sym_6036 (hG.aux_sym_3857 (i :=
      1) (by norm_num) le_rfl) h_step_43005
  obtain ⟨-, -, hc3, -⟩ := hDL S (G^[2] g) _ V (h_step_40194 2) hV2
  have h_step_54662 : ∀ j, S.D j ∈ Submodule.span S.K (Set.range V) := fun j =>
    (h_step_52801 (S.D j)).2 ⟨fun x hx => S.vertical j x hx, fun m => m.elim⟩
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun S.K).1 (h_step_54662 j)
  have h_step_42749 : ∀ j a, aux_sym_9536 (G^[3] g) S.y (cf j a) := fun j a => by
    rw [← hsucc]; exact hc3 (cf j) (fun i => by rw [hcf j]; exact h_step_22027 j i) a
  obtain ⟨-, h_step_45697, -, -⟩ := hDL S (G^[2] g) _ v (h_step_40194 2) aux_sym_3543
  obtain ⟨-, h_step_18660, -, -⟩ := hDL S (G^[2] g) _ S.D (h_step_40194 2) h_step_39949
  have hf2 : ∀ i, aux_sym_9536 (G^[2] g) S.y (f i) := fun i => up (Nat.zero_le 2) (h_step_26153 i).1
  have h_step_49831 : ∀ i, aux_sym_9536 (G^[2] g) S.y (γ i) := fun i => up (Nat.zero_le 2) (h_step_26153 i).2
  have hvf : ∀ a i, aux_sym_9536 (G^[3] g) S.y (v a (f i)) := fun a i =>
      by rw [← hsucc]; exact h_step_45697 a _ (hf2 i)
  have h_step_54143 : ∀ a i, aux_sym_9536 (G^[3] g) S.y (v a (γ i)) := fun a i =>
      by rw [← hsucc]; exact h_step_45697 a _ (h_step_49831 i)
  have hDf : ∀ j i, aux_sym_9536 (G^[3] g) S.y (S.D j (f i)) := fun j i => by
    rw [← hsucc]; exact h_step_18660 j _ (hf2 i)
  have h_step_11607 : ∀ j i, aux_sym_9536 (G^[3] g) S.y (S.D j (γ i)) := fun j i => by
    rw [← hsucc]; exact h_step_18660 j _ (h_step_49831 i)
  have hq : ∀ (d : Derivation ℚ S.K S.K) i, aux_sym_9536 (G^[3] g) S.y (d (f i)) →
      aux_sym_9536 (G^[5] g) S.y (d (f i) / f i) := fun d i h => div' h (up (by norm_num) (hf2 i))
  have h_step_45824 : ∀ d : Derivation ℚ S.K S.K, (∀ i, aux_sym_9536 (G^[3] g) S.y (d (f i))) →
      aux_sym_9536 (G^[7] g) S.y (aux_sym_6468 f γ d) := fun d h =>
    sum' (fun i => γ i * (d (f i) / f i)) (by norm_num) hn fun i =>
        mul' (up (by norm_num) (h_step_49831 i)) (hq d i (h i))
  have h_step_12861 : ∀ j a, aux_sym_9536 (G^[9] g) S.y (derivationSumDef_16 f γ (S.D j) (v a)) := fun j a =>
    sum' (fun i => v a (γ i) * (S.D j (f i) / f i) - S.D j (γ i) *
        (v a (f i) / f i)) (by norm_num) hn fun i =>
      sub' (mul' (up (by norm_num) (h_step_54143 a i)) (hq _ i (hDf j i))) (mul' (up (by norm_num) (h_step_11607 j i))
          (hq _ i (hvf a i)))
  obtain ⟨aux_sym_10117, hBD⟩ : ∃ aux_sym_10117 : Fin S.s → Fin r' → S.K, ∀ j a,
      aux_sym_10117 j a = derivationSumDef_16 f γ (S.D j) (v a) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_step_37637, h_step_34061⟩ : ∃ h_step_37637 : Fin nu → Fin S.s → S.K, ∀ k j, h_step_37637 k j = cf j (.inr k) := ⟨_,
      fun _ _ => rfl⟩
  obtain ⟨h_step_13156, h_step_55728⟩ : ∃ h_step_13156 : Fin S.s → S.K, ∀ j, h_step_13156 j = aux_sym_6468 f γ (S.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_54265, h_step_54471⟩ : ∃ h_step_54265 : Fin r' × Fin r' → Fin S.s → S.K, ∀ p j,
      h_step_54265 p j = aux_sym_10117 j p.1 * aux_sym_6468 f γ (v p.2) - aux_sym_10117 j p.2 * aux_sym_6468 f γ (v p.1) := ⟨_, fun _ _ =>
          rfl⟩
  have h_step_25723 : ∀ k j, aux_sym_9536 (G^[12] g) S.y (h_step_37637 k j) := fun k j => by
    rw [h_step_34061]; exact up (by norm_num) (h_step_42749 j _)
  have h_step_24941 : ∀ j, aux_sym_9536 (G^[12] g) S.y (h_step_13156 j) := fun j => by
    rw [h_step_55728]; exact up (by norm_num) (h_step_45824 _ (hDf j))
  have h_step_25218 : ∀ p j, aux_sym_9536 (G^[12] g) S.y (h_step_54265 p j) := fun p j => by
    rw [h_step_54471, hBD, hBD]
    exact sub' (mul' (h_step_12861 j p.1) (up (by norm_num) (h_step_45824 _ (hvf p.2))))
      (mul' (h_step_12861 j p.2) (up (by norm_num) (h_step_45824 _ (hvf p.1))))

  have h_step_19731 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      d = ∑ a, (∑ j, cf j a * d (S.T j)) • V a := fun d hd => by
    conv_lhs => rw [expand d hd]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h_step_449 : ∀ d ∈ W, ∀ x ∈ S.κ, d x = 0 := fun d hd =>
    ((h_step_52801 d).1 (Submodule.span_mono
      (Set.range_subset_iff.2 fun a => ⟨Sum.inl a, rfl⟩ : Set.range v ⊆ Set.range V) hd)).1
  have h_step_29719 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ W ↔ ∀ k, ∑ j, h_step_37637 k j * d (S.T j) = 0) := by
    intro d hd
    simp only [h_step_34061]
    constructor
    · intro hW k
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (S.T j)) - Sum.elim c 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← h_step_19731 d hd, Fintype.sum_sum_type]
        simp [h_step_49860, hc]
      have := Fintype.linearIndependent_iff.1 h_step_43005.2.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [h_step_19731 d hd, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)) ?_
      simp [h]
  have h_step_44417 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      aux_sym_6468 f γ d = ∑ j, h_step_13156 j * d (S.T j) := by
    intro d hd
    conv_lhs => rw [expand d hd]
    rw [← eq_of_derivation_lem_357, map_sum]
    simp only [map_smul, eq_of_derivation_lem_357, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h_step_55728, mul_comm]
  have h_step_7464 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a,
      derivationLinearMapFinsetDef f γ d (v a) = ∑ j, aux_sym_10117 j a * d (S.T j) := by
    intro d hd a
    conv_lhs => rw [expand d hd]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, eq_of_derivation_lem_172, hBD, mul_comm]
  have h_step_35110 : ∀ c : Fin r' → S.K, aux_sym_6468 f γ (∑ a, c a • v a) = ∑ a, c a * aux_sym_6468 f γ (v a) :=
      fun c => by
    rw [← eq_of_derivation_lem_357, map_sum]
    simp only [map_smul, eq_of_derivation_lem_357, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := h_step_33313
  obtain ⟨w₀, h_step_1029, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have h_step_53262 : aux_sym_6468 f γ w₀ = 1 := by
    simp only [aux_sym_6468, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ a, aux_sym_6468 f γ (v a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 h_step_1029
    rw [← hc, h_step_35110] at h_step_53262
    simp [hcon] at h_step_53262
  have h_step_10114 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a b,
      ∑ j, h_step_54265 (a, b) j * d (S.T j) =
        derivationLinearMapFinsetDef f γ d (v a) * aux_sym_6468 f γ (v b) - derivationLinearMapFinsetDef f γ d (v b) * aux_sym_6468 f γ (v a) :=
            by
    intro d hd a b
    rw [h_step_7464 d hd a, h_step_7464 d hd b, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h_step_54471]; ring
  have h_step_3470 : ∀ d ∈ derivationSubmoduleLinearMapDef_2 W f γ, ((∀ x ∈ derivationSubmoduleLinearMapDef_2 W f γ, derivationLinearMapFinsetDef f γ d x = 0) ↔
      ∀ a b, derivationLinearMapFinsetDef f γ d (v a) * aux_sym_6468 f γ (v b) - derivationLinearMapFinsetDef f γ d (v b) *
          aux_sym_6468 f γ (v a) = 0) := by
    intro d _
    constructor
    · intro h a b
      have hx : aux_sym_6468 f γ (v b) • v a - aux_sym_6468 f γ (v a) • v b ∈ derivationSubmoduleLinearMapDef_2 W f γ := by
        refine iff_of_derivation_lem_19.2 ⟨W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩))
          (W.smul_mem _ (Submodule.subset_span ⟨b, rfl⟩)), ?_⟩
        rw [← eq_of_derivation_lem_357, map_sub, map_smul, map_smul, eq_of_derivation_lem_357, eq_of_derivation_lem_357,
            smul_eq_mul,
          smul_eq_mul]
        ring
      have := h _ hx
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    · intro h x hx
      obtain ⟨hxW, hx0⟩ := iff_of_derivation_lem_19.1 hx
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hxW
      rw [h_step_35110] at hx0
      have key : aux_sym_6468 f γ (v a₀) * derivationLinearMapFinsetDef f γ d (∑ a, c a • v a) = 0 := by
        rw [map_sum, Finset.mul_sum]
        calc ∑ a, aux_sym_6468 f γ (v a₀) * derivationLinearMapFinsetDef f γ d (c a • v a)
            = ∑ a, derivationLinearMapFinsetDef f γ d (v a₀) * (c a * aux_sym_6468 f γ (v a)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [map_smul, smul_eq_mul]
                linear_combination c a * h a a₀
          _ = 0 := by rw [← Finset.mul_sum, hx0, mul_zero]
      exact (mul_eq_zero.1 key).resolve_left ha₀
  have h_step_41025 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → (d ∈ derivationSubmoduleLinearMapDef_2 W f γ ↔
      (∀ k, ∑ j, h_step_37637 k j * d (S.T j) = 0) ∧ ∑ j, h_step_13156 j * d (S.T j) = 0) := fun d hd => by
    rw [iff_of_derivation_lem_19, h_step_29719 d hd, h_step_44417 d hd]
  have aux_sym_1768 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f γ) (derivationLinearMapFinsetDef f γ) ↔ ((∀ k, ∑ j, h_step_37637 k j * d (S.T j) = 0) ∧
        ∑ j, h_step_13156 j * d (S.T j) = 0) ∧ ∀ p, ∑ j, h_step_54265 p j * d (S.T j) = 0) := fun d hd => by
    rw [aux_sym_3634, ← h_step_41025 d hd]
    constructor
    · rintro ⟨hH, h⟩
      exact ⟨hH, fun ⟨a, b⟩ => by rw [h_step_10114 d hd]; exact (h_step_3470 d hH).1 h a b⟩
    · rintro ⟨hH, h⟩
      exact ⟨hH, (h_step_3470 d hH).2 fun a b => by rw [← h_step_10114 d hd]; exact h (a, b)⟩

  obtain ⟨-, -, -, h_step_34457⟩ := hDL S (G^[12] g) (Fin 0) (fun a => a.elim0) (h_step_40194 12)
    ⟨fun a => a.elim0, linearIndependent_empty_type, fun a => a.elim0⟩
  obtain ⟨nR, aux_sym_7431, h_step_40740, h_step_30586⟩ := h_step_34457 ((Fin nu ⊕ Unit) ⊕ (Fin r' × Fin r'))
    (Sum.elim (Sum.elim h_step_37637 fun _ => h_step_13156) h_step_54265)
    (by rintro ((k | _) | p) i; exacts [h_step_25723 k i, h_step_24941 i, h_step_25218 p i]) (fun _ a => a.elim0)
  have h_step_34383 : Submodule.span S.K (Set.range aux_sym_7431) = aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f γ) (derivationLinearMapFinsetDef f γ) := by
    have hr : Set.range (Sum.elim (fun a : Fin 0 => a.elim0) aux_sym_7431) = Set.range aux_sym_7431 := by
      rw [Set.Sum.elim_range]
      simp
    ext d
    rw [← hr, h_step_30586]
    constructor
    · rintro ⟨hd, h⟩
      exact (aux_sym_1768 d hd).2 ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · intro hd
      have h_step_37899 : ∀ x ∈ S.κ, d x = 0 := h_step_449 d (iff_of_derivation_lem_19.1 (aux_sym_3634.1 hd).1).1
      obtain ⟨⟨h1, h2⟩, h3⟩ := (aux_sym_1768 d h_step_37899).1 hd
      exact ⟨h_step_37899, by rintro ((k | _) | p); exacts [h1 k, h2, h3 p]⟩
  have h_step_1129 : S.AuxNs670 (G^[13] g) aux_sym_7431 := by
    have hli : LinearIndependent S.K aux_sym_7431 := by
      have := (linearIndependent_sum.1 h_step_40740.2.1).2.1
      rwa [Sum.elim_comp_inr] at this
    have : S.AuxNs670 (G (G^[12] g)) aux_sym_7431 := ⟨fun a => h_step_40740.1 (.inr a), hli, fun a i =>
        h_step_40740.2.2 (.inr a) i⟩
    rwa [hsucc] at this
  have h_step_37276 : ∀ a, aux_sym_7431 a ∈ aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f γ) (derivationLinearMapFinsetDef f γ) := fun a =>
    h_step_34383 ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨-, -, -, h_step_19595⟩ := hDL S (G^[13] g) _ aux_sym_7431 (h_step_40194 13) h_step_1129
  obtain ⟨aux_sym_10119, h, h_step_19268, h_step_48716⟩ := h_step_19595 (Fin nu ⊕ Unit) (Sum.elim h_step_37637 fun _ => h_step_13156)
    (by rintro (k | _) i; exacts [up (by norm_num) (h_step_25723 k i), up (by norm_num) (h_step_24941 i)])
    (by
      intro m a
      have := (h_step_41025 (aux_sym_7431 a) (h_step_1129.1 a)).1 (aux_sym_3634.1 (h_step_37276 a)).1
      rcases m with k | _
      exacts [this.1 k, this.2])
  have h_step_42296 : Submodule.span S.K (Set.range (Sum.elim aux_sym_7431 h)) = derivationSubmoduleLinearMapDef_2 W f γ := by
    ext d
    rw [h_step_48716]
    constructor
    · rintro ⟨hd, hm⟩
      exact (h_step_41025 d hd).2 ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · intro hd
      have h_step_37899 := h_step_449 d (iff_of_derivation_lem_19.1 hd).1
      obtain ⟨h1, h2⟩ := (h_step_41025 d h_step_37899).1 hd
      exact ⟨h_step_37899, by rintro (k | _); exacts [h1 k, h2]⟩
  have hF0 : S.AuxNs670 (G^[14] g) (Sum.elim aux_sym_7431 h) := by
    rwa [hsucc] at h_step_19268
  have h_step_2448 : ∀ x, Sum.elim aux_sym_7431 h x ∈ derivationSubmoduleLinearMapDef_2 W f γ := fun x =>
      h_step_42296 ▸ Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨-, -, -, h_step_52425⟩ := hDL S (G^[14] g) _ (Sum.elim aux_sym_7431 h) (h_step_40194 14) hF0
  obtain ⟨ne, e, h_step_18933, h_step_11538⟩ := h_step_52425 (Fin nu) h_step_37637 (fun k i => up (by norm_num) (h_step_25723 k i))
    (fun k x => (h_step_29719 _ (hF0.1 x)).1 (iff_of_derivation_lem_19.1 (h_step_2448 x)).1 k)
  have h_step_33703 : Submodule.span S.K (Set.range (Sum.elim (Sum.elim aux_sym_7431 h) e)) = W := by
    ext d
    rw [h_step_11538]
    exact ⟨fun ⟨hd, hm⟩ => (h_step_29719 d hd).2 hm, fun hd => ⟨h_step_449 d hd, (h_step_29719 d (h_step_449 d hd)).1 hd⟩⟩
  have h_step_44175 : Disjoint (derivationSubmoduleLinearMapDef_2 W f γ) (Submodule.span S.K (Set.range e)) := by
    have := (linearIndependent_sum.1 h_step_18933.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, h_step_42296] at this
  have h_step_8297 : LinearIndependent S.K e := by
    have := (linearIndependent_sum.1 h_step_18933.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  have h_step_39866 : ∀ k, e k ∈ W := fun k => h_step_33703 ▸ Submodule.subset_span ⟨.inr k, rfl⟩
  have hne1 : ne ≤ 1 := by
    let φ : (Fin ne → S.K) →ₗ[S.K] S.K := derivationLinearMapDef_2 f γ ∘ₗ Fintype.linearCombination S.K e
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro t ht
      have hmem : ∑ k, t k • e k ∈ derivationSubmoduleLinearMapDef_2 W f γ :=
        iff_of_derivation_lem_19.2 ⟨W.sum_mem fun k _ => W.smul_mem _ (h_step_39866 k), by
          rw [← eq_of_derivation_lem_357]; exact ht⟩
      have h_step_25680 : ∑ k, t k • e k ∈ Submodule.span S.K (Set.range e) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      exact funext (Fintype.linearIndependent_iff.1 h_step_8297 t
          (Submodule.disjoint_def.1 h_step_44175 _ hmem h_step_25680))
    have := LinearMap.finrank_le_finrank_of_injective hφ
    simpa using this
  have h_step_10306 : ne ≠ 0 := by
    rintro rfl
    have hr : Set.range (Sum.elim (Sum.elim aux_sym_7431 h) e) = Set.range (Sum.elim aux_sym_7431 h) := by
      rw [Set.Sum.elim_range (Sum.elim aux_sym_7431 h) e]
      simp
    have h_step_31716 : w₀ ∈ derivationSubmoduleLinearMapDef_2 W f γ := by
      rw [← h_step_42296, ← hr, h_step_33703]
      exact h_step_1029
    rw [(iff_of_derivation_lem_19.1 h_step_31716).2] at h_step_53262
    exact zero_ne_one h_step_53262
  obtain rfl : ne = 1 := by omega
  let b : (Fin nR ⊕ Fin aux_sym_10119) ⊕ Unit → Derivation ℚ S.K S.K := Sum.elim (Sum.elim aux_sym_7431 h) fun _ => e 0
  have h_step_17418 : b = Sum.elim (Sum.elim aux_sym_7431 h) e ∘ Sum.map id (fun _ => (0 : Fin 1)) := by
    funext x
    rcases x with x | _ <;> rfl
  have h_step_13798 : Function.Injective (Sum.map id (fun _ : Unit =>
      (0 : Fin 1)) : (Fin nR ⊕ Fin aux_sym_10119) ⊕ Unit → _) :=
    Sum.map_injective.2 ⟨Function.injective_id, fun _ _ _ => rfl⟩
  have h_step_45308 : S.AuxNs670 (G^[15] g) b := by
    have : S.AuxNs670 (G (G^[14] g)) b := by
      rw [h_step_17418]
      exact ⟨fun x => h_step_18933.1 _, h_step_18933.2.1.comp _ h_step_13798, fun x i => h_step_18933.2.2 _ i⟩
    rwa [hsucc] at this
  have hrange : Set.range b = Set.range (Sum.elim (Sum.elim aux_sym_7431 h) e) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rcases y with y | _
      exacts [⟨.inl y, rfl⟩, ⟨.inr 0, rfl⟩]
    · rintro ⟨y, rfl⟩
      rcases y with y | k
      · exact ⟨.inl y, rfl⟩
      · exact ⟨.inr (), by rw [Subsingleton.elim k 0]; rfl⟩
  obtain ⟨-, h_step_42775⟩ := finrank_card_lt_lem hi₀ hsurj hinj
  have h_step_34840 : Submodule.span S.K (Set.range h) ≤ derivationSubmoduleLinearMapDef_2 W f γ :=
    h_step_42296 ▸ Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨.inr a, rfl⟩)
  obtain ⟨-, h_step_2584⟩ := finrank_card_le_of_derivation_lem hi₀ hinj h_step_34840
  have h_step_50773 : LinearIndependent S.K h := by
    have := (linearIndependent_sum.1 h_step_19268.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  rw [← h_step_34383, finrank_span_eq_card h_step_1129.2.1, Fintype.card_fin, Fintype.card_fin] at h_step_42775
  rw [finrank_span_eq_card h_step_50773, Fintype.card_fin, Fintype.card_fin] at h_step_2584
  have h_step_11861 : Disjoint (aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f γ) (derivationLinearMapFinsetDef f γ)) (Submodule.span S.K
      (Set.range h)) := by
    have := (linearIndependent_sum.1 h_step_19268.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, h_step_34383] at this
  have h_step_26029 : derivationSubmoduleLinearMapDef_2 W f γ ≤
      aux_decl_52 (derivationSubmoduleLinearMapDef_2 W f γ) (derivationLinearMapFinsetDef f γ) ⊔ Submodule.span S.K (Set.range h) := by
    intro x hx
    rw [← h_step_42296, Set.Sum.elim_range, Submodule.span_union, h_step_34383] at hx
    exact hx
  have he0 : aux_sym_6468 f γ (e 0) ≠ 0 := fun h0 =>
    h_step_8297.ne_zero 0 (Submodule.disjoint_def.1 h_step_44175 _ (iff_of_derivation_lem_19.2 ⟨h_step_39866 0, h0⟩)
      (Submodule.subset_span ⟨0, rfl⟩))
  refine ⟨nR, aux_sym_10119, b, h_step_42775, h_step_2584, aux_sym_6036 ?_ h_step_45308, ?_, ?_, ?_, he0, ?_, ?_⟩
  · exact (hG.aux_sym_3857 (by norm_num : 15 ≤ 99) le_rfl).trans (hL.2 g)
  · rw [hrange, h_step_33703]
  · show derivationSubmoduleDef (Submodule.span S.K (Set.range aux_sym_7431))
    rw [h_step_34383]
    exact aux_lem_32671 h_step_46061 hinv
  · intro x
    exact (iff_of_derivation_lem_19.1 (h_step_2448 x)).2
  · intro a x
    exact (eq_of_derivation_lem_788 h_step_46061 (aux_sym_3634.1 (h_step_37276 a)).1 (h_step_2448 x)).trans
      ((aux_sym_3634.1 (h_step_37276 a)).2 _ (h_step_2448 x))
  · exact det_ne_zero_lem h_step_46061 h_step_34840 h_step_11861 h_step_26029 h_step_50773 rfl

end aux_sym_5167.V.AuxNs1934.aux_sym_66
