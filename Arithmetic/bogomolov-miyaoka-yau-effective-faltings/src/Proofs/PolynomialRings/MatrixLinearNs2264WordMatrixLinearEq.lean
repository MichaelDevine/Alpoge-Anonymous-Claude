module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264 (abs_sum_exists_of_deg_lem power_2 IsSumEqZeroPred26)

section Word
variable {K : Type} [Field K] [CharZero K]

private theorem matrix_linear_eq_lem_2640 {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    abs_sum_exists_of_deg_lem u x = u 0 (abs_sum_exists_of_deg_lem (fun j => u j.succ) x) := by
  simp [abs_sum_exists_of_deg_lem, List.ofFn_succ, List.prod_cons, Module.End.mul_apply]

private theorem polynomial_rings_eq_lem_7422 {m : ℕ} (u : Fin m → Derivation ℚ K K) {c : K} (hc : ∀ j, u j c = 0)
    (x : K) :
    abs_sum_exists_of_deg_lem u (c * x) = c * abs_sum_exists_of_deg_lem u x := by
  induction m with
  | zero => simp [abs_sum_exists_of_deg_lem]
  | succ m ih =>
    rw [matrix_linear_eq_lem_2640, matrix_linear_eq_lem_2640, ih (fun j => u j.succ) (fun j => hc _), Derivation.leibniz, hc 0]
    simp

private theorem sum_eq_zero_lem_172 {r m : ℕ} (v : Fin r → Derivation ℚ K K) (a : Fin m → Fin r)
    {τ : Type} [Fintype τ] (c x : τ → K) (hc : ∀ l b, v b (c l) = 0) (h : ∑ l, c l * x l = 0) :
    ∑ l, c l * abs_sum_exists_of_deg_lem (v ∘ a) (x l) = 0 := by
  have h' := congrArg (abs_sum_exists_of_deg_lem (v ∘ a)) h
  rw [map_sum, map_zero] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun l _ => (polynomial_rings_eq_lem_7422 (v ∘ a) (fun j => hc l (a j)) (x l)).symm

omit [CharZero K] in
private theorem polynomial_rings_eq_zero_of_sum_lem_4 {R : Type} [CommRing R] [Algebra R K] {n k : ℕ} {t : Fin n → K}
    (ht : AlgebraicIndependent R t) (c : (Fin n → Fin k) → R)
    (h : ∑ l, algebraMap R K (c l) * power_2 t l = 0) : c = 0 := by
  classical
  let f : (Fin n → Fin k) → (Fin n →₀ ℕ) := fun l =>
    Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
  have hf : Function.Injective f := by
    intro l l' e
    funext j
    exact Fin.ext (by simpa [f] using DFunLike.congr_fun e j)
  let P : MvPolynomial (Fin n) R := ∑ l, MvPolynomial.monomial (f l) (c l)
  have hP : MvPolynomial.aeval t P = 0 := by
    rw [← h]
    simp only [P, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, power_2]
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.1 ht (hP.trans (map_zero _).symm)
  funext l
  have e := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (f l)) hP0
  simpa only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hf.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using e

end Word

private theorem polynomial_rings_nonempty_of_ncard_lem {α : Type} {S : Set α} (hS : S.Finite) {n : ℕ}
    (h : n ≤ S.ncard) :
    Nonempty (Fin n ↪ S) := by
  have : Finite S := hS
  have := Fintype.ofFinite S
  refine Function.Embedding.nonempty_of_card_le ?_
  rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]


private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : AlgOfSize a y x) (hab : a ≤ b) : AlgOfSize b y x := by
  obtain ⟨H, h_ne_zero_hyp_280, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  exact ⟨H, h_ne_zero_hyp_280, ⟨IsPolyCoeffNatDegLePred6.trans hab, hsum.trans (Nat.pow_le_pow_right two_pos hab)⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

private theorem polynomial_rings_le_lem_1326 {X : ComplexAnalyticNs64} {a b : ℕ} (h : X.PolynomialRingsNs10 a) (hab : a ≤ b) : X.PolynomialRingsNs10 b := by
  have h' : Sized2 a X.toPolynomialRingsNs44 X.y X.c X.w := h
  exact ⟨h'.indep, h'.base, h'.top, h'.card_le.trans hab, fun j => artin_galois_prop_lem_3028 (h'.size.1 j) hab,
    fun l => artin_galois_prop_lem_3028 (h'.size.2.1 l) hab, fun i => artin_galois_prop_lem_3028 (h'.size.2.2 i) hab⟩

private theorem polynomial_rings_le_lem_1600 (expansion : SumStruct56) (X : ComplexAnalyticNs64) {g r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) : r ≤ X.s := by
  classical
  have h_mem_hyp_2074 : Set.range v ≤ Submodule.span X.K
      ((Finset.univ.image X.D : Finset (Derivation ℚ X.K X.K)) : Set (Derivation ℚ X.K X.K)) := by
    rintro _ ⟨a, rfl⟩
    rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ (v a) (core_arithmetic_eq_lem_15176.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span' v core_arithmetic_eq_lem_15176.2.1 _ h_mem_hyp_2074
  rw [Cardinal.mk_fin] at h
  have h' : (Finset.univ.image X.D).card ≤ X.s := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin X.s))) (f := X.D)
  have h2 : (r : Cardinal) ≤ (X.s : Cardinal) :=
    h.trans (Nat.cast_le.2 (le_trans (Fintype.card_coe _).le h'))
  exact_mod_cast h2

private theorem polynomial_rings_mem_of_sum_lem (X : ComplexAnalyticNs64) {r k : ℕ} (hrs : r ≤ X.s) {σ : Type} [Finite σ]
    (Z : σ → X.K) (hrel : ∀ i : Fin (r + 1) → Fin X.s, ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧
      (∀ l, c l ∈ Set.range Z) ∧ ∑ l, c l * power_2 (X.T ∘ i) l = 0) :
    ∃ t : Fin (X.s - r) → X.K, AlgebraicIndependent X.κ t ∧ ∀ j, t j ∈ Set.range Z := by
  classical
  obtain ⟨u, hu⟩ := (AlgebraicIndependent.matroid X.κ X.K).exists_isBasis (Set.range Z)
  obtain ⟨hui, h_step_hyp_54954, h_step_hyp_22734⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hu
  have h_finite_hyp_180 : u.Finite := (Set.finite_range Z).subset h_step_hyp_54954
  by_cases hcard : X.s - r ≤ u.ncard
  · obtain ⟨e⟩ := polynomial_rings_nonempty_of_ncard_lem h_finite_hyp_180 hcard
    exact ⟨fun j => (e j : X.K), hui.comp e e.injective, fun j => h_step_hyp_54954 (e j).2⟩
  exfalso
  push Not at hcard
  have halg : Algebra.IsAlgebraic (Algebra.adjoin X.κ (u ∪ Set.range X.T)) X.K := by
    have hT := X.basis.isAlgebraic
    exact ⟨fun a => (hT.isAlgebraic a).adjoin_of_forall_isAlgebraic
      (fun x hx => absurd (Set.subset_union_right hx.1) hx.2)⟩
  obtain ⟨B, huB, h_subset_hyp_154, hB⟩ :=
    exists_isTranscendenceBasis_between u (u ∪ Set.range X.T) Set.subset_union_left hui
  have h_card_le_hyp_118 : Cardinal.mk B = X.s := by
    rw [hB.cardinalMk_eq_trdeg, ← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have h_supp_finite_hyp_4 : B.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (h_card_le_hyp_118 ▸ Cardinal.natCast_lt_aleph0)
  have h_le_hyp_1628 : B.ncard = X.s := by
    rw [← Nat.card_coe_set_eq, Nat.card, h_card_le_hyp_118, Cardinal.toNat_natCast]
  have hdiff : r + 1 ≤ (B \ u).ncard := by
    rw [Set.ncard_sdiff huB h_finite_hyp_180, h_le_hyp_1628]
    omega
  obtain ⟨e⟩ := polynomial_rings_nonempty_of_ncard_lem (S := B \ u) h_supp_finite_hyp_4.sdiff hdiff
  have hT : ∀ j, ∃ i, X.T i = (e j : X.K) := fun j => by
    obtain ⟨h1, h2⟩ := (e j).2
    rcases h_subset_hyp_154 h1 with h | ⟨i, hi⟩
    · exact absurd h h2
    · exact ⟨i, hi⟩
  choose i hi using hT
  let F : Fin (r + 1) ⊕ u → B := Sum.elim (fun j => ⟨e j, (e j).2.1⟩) (Set.inclusion huB)
  have hF : Function.Injective F := by
    rintro (j | x) (j' | x') h <;> have h' := congrArg Subtype.val h <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr, Set.coe_inclusion] at h'
    · exact congrArg Sum.inl (e.injective (Subtype.ext h'))
    · exact absurd (show (e j : X.K) ∈ u from h' ▸ x'.2) (e j).2.2
    · exact absurd (show (e j' : X.K) ∈ u from h'.symm ▸ x.2) (e j').2.2
    · exact congrArg Sum.inr (Subtype.ext h')
  have hind : AlgebraicIndependent X.κ (Sum.elim (X.T ∘ i) (fun x : u => (x : X.K))) := by
    have h := hB.1.comp F hF
    convert h using 1
    funext p
    rcases p with j | x
    · simp [F, hi]
    · simp [F]
  have ht := (AlgebraicIndependent.sumElim_iff.1 hind).2
  generalize hR : Set.range (fun x : u => (x : X.K)) = R at ht
  have h_step_hyp_18228 : R = u := hR ▸ Subtype.range_coe
  subst h_step_hyp_18228
  have ht' := ht.subalgebraAlgebraicClosure
  obtain ⟨c, hc0, h_eq_hyp_2230, h_step_hyp_54984⟩ := hrel i
  have hmem : ∀ l, c l ∈ Subalgebra.algebraicClosure (Algebra.adjoin X.κ R) X.K :=
    fun l => h_step_hyp_22734 _ (h_eq_hyp_2230 l)
  apply hc0
  have h0 := polynomial_rings_eq_zero_of_sum_lem_4 ht' (fun l => ⟨c l, hmem l⟩) h_step_hyp_54984
  funext l
  exact congrArg Subtype.val (congrFun h0 l)


private theorem polynomial_rings_prop_lem_1024 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_10160 : IsMatrixLinearEqZeroPred20 G)
    (short : MatrixDetStruct34) (X : ComplexAnalyticNs64) {r g k : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (hX : X.PolynomialRingsNs10 g) (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) (hk : k ≤ g) (hrs : r ≤ X.s) (i : Fin (r + 1) → Fin X.s)
    (hi : ¬ IsSumEqZeroPred26 v (power_2 (k := k) (X.T ∘ i))) :
    ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧
      ∑ l, c l * power_2 (X.T ∘ i) l = 0 ∧ ∀ l, AlgOfSize (G^[7] g) X.y (c l) := by
  classical
  set x : (Fin (r + 1) → Fin k) → X.K := power_2 (k := k) (X.T ∘ i) with h_step_hyp_6264
  let P : ((Fin (r + 1) → Fin k) → X.K) → Prop := fun c =>
    c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧ ∑ l, c l * x l = 0
  have hex : ∃ n, ∃ c, P c ∧ (Finset.univ.filter fun l => c l ≠ 0).card = n := by
    unfold IsSumEqZeroPred26 at hi
    push Not at hi
    obtain ⟨c, hcc, hcs, hc0⟩ := hi
    exact ⟨_, c, ⟨hc0, hcc, hcs⟩, rfl⟩
  obtain ⟨c, ⟨hc0, hcc, hcs⟩, hcard⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ c', P c' → Nat.find hex ≤ (Finset.univ.filter fun l => c' l ≠ 0).card :=
    fun c' hc' => Nat.find_min' hex ⟨c', hc', rfl⟩
  obtain ⟨l₀, h_step_hyp_41146⟩ := Function.ne_iff.1 hc0
  have hl₀ : c l₀ ≠ 0 := h_step_hyp_41146
  set d : (Fin (r + 1) → Fin k) → X.K := fun l => c l * (c l₀)⁻¹ with hd
  have hdc : ∀ l b, v b (d l) = 0 := fun l b => by
    simp [hd, Derivation.leibniz, Derivation.leibniz_inv, hcc]
  have core_arithmetic_exists_lem_828 : d l₀ = 1 := mul_inv_cancel₀ hl₀
  have hds : ∑ l, d l * x l = 0 := by
    have e : ∑ l, d l * x l = (∑ l, c l * x l) * (c l₀)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by simp only [hd]; ring
    rw [e, hcs, zero_mul]
  have h_mem_hyp_4368 : ∀ l, d l ≠ 0 ↔ c l ≠ 0 := fun l => by simp [hd, hl₀]
  let p : (Fin (r + 1) → Fin k) → Prop := fun l => d l ≠ 0 ∧ l ≠ l₀
  let x' : {l // p l} → X.K := fun l => x l
  have hind : IsSumEqZeroPred26 v x' := by
    intro e artin_galois_eq_lem_7246 core_arithmetic_eq_lem_4516
    by_contra coeff_ne_zero_of_val_lem
    let e' : (Fin (r + 1) → Fin k) → X.K := fun l => if h : p l then e ⟨l, h⟩ else 0
    have hsum : ∑ l, e' l * x l = ∑ l : {l // p l}, e l * x' l := by
      rw [← Fintype.sum_subtype_add_sum_subtype p (fun l => e' l * x l)]
      have h2 : ∑ l : {l // ¬ p l}, e' l * x l = 0 :=
        Finset.sum_eq_zero fun l _ => by simp [e', l.2]
      rw [h2, add_zero]
      exact Finset.sum_congr rfl fun l _ => by simp [e', l.2, x']
    have hP : P e' := by
      refine ⟨?_, fun l b => ?_, hsum.trans core_arithmetic_eq_lem_4516⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 coeff_ne_zero_of_val_lem
        intro h0
        apply hl
        have := congrFun h0 l.1
        simpa [e', l.2] using this
      · by_cases h : p l
        · simp only [e', h, dite_true]
          exact artin_galois_eq_lem_7246 _ b
        · simp only [e', h, dite_false, map_zero]
    have hlt : (Finset.univ.filter fun l => e' l ≠ 0).card < Nat.find hex := by
      calc (Finset.univ.filter fun l => e' l ≠ 0).card
          ≤ ((Finset.univ.filter fun l => c l ≠ 0).erase l₀).card := by
            refine Finset.card_le_card fun l hl => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hp : p l := by
              by_contra h
              exact hl (by simp [e', h])
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp.2, (h_mem_hyp_4368 l).1 hp.1⟩
        _ < (Finset.univ.filter fun l => c l ≠ 0).card :=
            Finset.card_erase_lt_of_mem (by simp [hl₀])
        _ = Nat.find hex := hcard
    exact absurd (artin_galois_exists_of_submodule_matrix_lem e' hP) (not_le.2 hlt)
  obtain ⟨m, a, hm, diff_det_eq_of_matrix_lem_6⟩ := short X.K r {l // p l} v x' hind
  set W : Matrix {l // p l} {l // p l} X.K := Matrix.of fun b l => abs_sum_exists_of_deg_lem (v ∘ a b) (x' l) with hW
  set u : {l // p l} → X.K := fun b => abs_sum_exists_of_deg_lem (v ∘ a b) (x l₀) with hu
  have h_step_hyp_20072 : W.mulVec (fun l : {l // p l} => d l) = -u := by
    funext b
    have h := sum_eq_zero_lem_172 v (a b) d x hdc hds
    rw [← Fintype.sum_subtype_add_sum_subtype p] at h
    have h2 : ∑ l : {l // ¬ p l}, d l * abs_sum_exists_of_deg_lem (v ∘ a b) (x l) = u b := by
      rw [Fintype.sum_eq_single ⟨l₀, fun h => h.2 rfl⟩]
      · simp [core_arithmetic_exists_lem_828, u]
      · intro l hl
        have h0 : d l = 0 := by
          by_contra h0
          exact l.2 ⟨h0, fun e => hl (Subtype.ext e)⟩
        simp [h0]
    rw [h2] at h
    simp only [Matrix.mulVec, dotProduct, hW, Matrix.of_apply, Pi.neg_apply]
    have h3 : ∑ l : {l // p l}, abs_sum_exists_of_deg_lem (v ∘ a b) (x' l) * d l =
        ∑ l : {l // p l}, d l * abs_sum_exists_of_deg_lem (v ∘ a b) (x l) := Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h3]
    exact eq_neg_of_add_eq_zero_left h
  have h_exists_hyp_20 : (fun l : {l // p l} => d l) = (W.det)⁻¹ • Matrix.cramer W (-u) := by
    apply Matrix.mulVec_injective_of_det_ne_zero diff_det_eq_of_matrix_lem_6
    rw [h_step_hyp_20072, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ diff_det_eq_of_matrix_lem_6, one_smul]
  have hXs : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hX
  let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk X.K (Fin X.m ⊕ Fin X.s) X.y hXs.indep
  have polynomial_rings_prop_lem_952 : ∀ n, G (G^[n] g) = G^[n + 1] g := fun n => (Function.iterate_succ_apply' G n g).symm
  have up : ∀ {n n' : ℕ} {z : X.K}, AlgOfSize (G^[n] g) X.y z → n ≤ n' →
      AlgOfSize (G^[n'] g) X.y z :=
    fun h hn => artin_galois_prop_lem_3028 h (hG.core_arithmetic_le_lem_2330 hn le_rfl)
  have hsg : X.s ≤ g := le_trans (Nat.le_add_left _ _) hXs.card_le
  have h_card_le_hyp_136 : Fintype.card (Fin (r + 1) → Fin k) ≤ G g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc k ^ (r + 1) ≤ (g + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have h_card_hyp : Fintype.card {l // p l} ≤ G g :=
    (Fintype.card_subtype_le p).trans h_card_le_hyp_136
  have IsPolyCoeffNatDegLePred6 : (r + 1) * k ≤ G g :=
    calc (r + 1) * k ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (g + 2) ^ (g + 2) := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hT : ∀ j, AlgOfSize (G^[1] g) X.y (X.T j) :=
    fun j => artin_galois_prop_lem_3028 (hXs.size.2.2 j) (hG.core_arithmetic_le_lem_262 1 g)
  have hx : ∀ l, AlgOfSize (G^[2] g) X.y (x l) := by
    intro l
    rw [← polynomial_rings_prop_lem_952 1]
    refine (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G^[1] g) (Fin (r + 1))).1 (X.T ∘ i) (x l) (fun j => hT (i j)) ?_
    let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
    refine ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨by simp, by simpa using Nat.one_le_two_pow⟩,
      by simp, ?_⟩
    · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (l j).2.le]
        _ = (r + 1) * k := by simp
        _ ≤ G^[1] g := IsPolyCoeffNatDegLePred6
    · simp only [MvPolynomial.support_monomial, one_ne_zero, reduceIte, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [f, h_step_hyp_6264, power_2]
  have h_step_hyp_38392 : ∀ (b : {l // p l}) (l : Fin (r + 1) → Fin k),
      AlgOfSize (G^[3] g) X.y (abs_sum_exists_of_deg_lem (v ∘ a b) (x l)) := by
    intro b l
    rw [← polynomial_rings_prop_lem_952 2]
    refine h_step_hyp_10160 X (G^[2] g) (m b) (v ∘ a b) (x l) (polynomial_rings_le_lem_1326 hX (hG.core_arithmetic_le_lem_262 2 g)) ?_ ?_ (hx l)
    · exact ((hm b).le.trans h_card_hyp).trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)
    · exact fun j => ⟨core_arithmetic_eq_lem_15176.1 _, fun t => artin_galois_prop_lem_3028 (core_arithmetic_eq_lem_15176.2.2 _ t) (hG.core_arithmetic_le_lem_262 2 g)⟩
  have hneg : ∀ b, AlgOfSize (G^[4] g) X.y ((-u) b) := by
    intro b
    rw [← polynomial_rings_prop_lem_952 3]
    exact (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G^[3] g) _ _ (h_step_hyp_38392 b l₀) (h_step_hyp_38392 b l₀)).2.2.1
  have h_card_le_hyp_80 : Fintype.card {l // p l} ≤ G^[4] g :=
    h_card_hyp.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)
  have h_matrix_eq_hyp_32 : AlgOfSize (G^[5] g) X.y W.det := by
    rw [← polynomial_rings_prop_lem_952 4]
    exact (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G^[4] g) {l // p l}).2 W h_card_le_hyp_80 fun b l =>
      up (n' := 4) (h_step_hyp_38392 b l) (by norm_num)
  have h_det_eq_hyp_18 : ∀ l, AlgOfSize (G^[5] g) X.y (W.updateCol l (-u)).det := by
    intro l
    rw [← polynomial_rings_prop_lem_952 4]
    refine (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G^[4] g) {l // p l}).2 _ h_card_le_hyp_80 fun b l' => ?_
    by_cases h : l' = l
    · subst h; simpa using hneg b
    · rw [Matrix.updateCol_ne h]
      exact up (n' := 4) (h_step_hyp_38392 b l') (by norm_num)
  have hinv : AlgOfSize (G^[6] g) X.y (W.det)⁻¹ := by
    rw [← polynomial_rings_prop_lem_952 5]
    exact (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G^[5] g) _ _ h_matrix_eq_hyp_32 h_matrix_eq_hyp_32).2.2.2.1
  have hint : ∀ n : ℤ, n.natAbs ≤ 1 → AlgOfSize (G^[7] g) X.y (n : X.K) := by
    intro n hn
    have h := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G^[2] g) _ _ (hx l₀) (hx l₀)).2.2.2.2.2 n (hn.trans Nat.one_le_two_pow)
    rw [polynomial_rings_prop_lem_952 2] at h
    exact up h (by norm_num)
  refine ⟨d, fun h => by simpa [core_arithmetic_exists_lem_828] using congrFun h l₀, hdc, hds, fun l => ?_⟩
  by_cases hl : p l
  · have e : d l = (W.det)⁻¹ * (W.updateCol ⟨l, hl⟩ (-u)).det := by
      have := congrFun h_exists_hyp_20 ⟨l, hl⟩
      rw [Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul] at this
      exact this
    rw [e, ← polynomial_rings_prop_lem_952 6]
    exact (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G^[6] g) _ _ hinv (up (n' := 6) (h_det_eq_hyp_18 _) (by norm_num))).2.1
  · by_cases h0 : l = l₀
    · subst h0
      simpa [core_arithmetic_exists_lem_828] using hint 1 le_rfl
    · have : d l = 0 := by
        by_contra h
        exact hl ⟨h, h0⟩
      simpa [this] using hint 0 (by simp)


theorem polynomial_rings_exists_lem_224 : IsMatrixLinearEqPred1804 := by
  intro expansion short G G' hlift witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_10160 X r g k v hX core_arithmetic_eq_lem_15176 hk
  by_cases h : ∃ i : Fin (r + 1) → Fin X.s, IsSumEqZeroPred26 v (power_2 (k := k) (X.T ∘ i))
  · exact Or.inr h
  left
  push Not at h
  have hrs := polynomial_rings_le_lem_1600 expansion X core_arithmetic_eq_lem_15176
  choose c hc0 hcc hcs hcz using fun i =>
    polynomial_rings_prop_lem_1024 hlift.1 witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_10160 short X hX core_arithmetic_eq_lem_15176 hk hrs i (h i)
  let Z : (Fin (r + 1) → Fin X.s) × (Fin (r + 1) → Fin k) → X.K := fun p => c p.1 p.2
  obtain ⟨t, ht, h_le_hyp_6272⟩ := polynomial_rings_mem_of_sum_lem X hrs Z
    (fun i => ⟨c i, hc0 i, fun l => ⟨(i, l), rfl⟩, hcs i⟩)
  refine ⟨X.s - r, t, Nat.sub_add_cancel hrs, ht, fun j => ?_, fun a j => ?_⟩
  · obtain ⟨⟨i, l⟩, e⟩ := h_le_hyp_6272 j
    rw [← e]
    exact artin_galois_prop_lem_3028 (hcz i l) (hlift.le le_rfl (by norm_num))
  · obtain ⟨⟨i, l⟩, e⟩ := h_le_hyp_6272 j
    rw [← e]
    exact hcc i l a


end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
