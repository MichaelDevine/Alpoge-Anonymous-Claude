module
public import Proofs.Derivation.DerivationMvpolyMatrix
import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479.AuxNs370 aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_6479.AuxNs5464 (aux_sym_133 aux_decl_196 derivationSumDef_11)

section Word
variable {K : Type} [Field K] [CharZero K]

private theorem eq_of_derivation_lem_135 {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    aux_sym_133 u x = u 0 (aux_sym_133 (fun j => u j.succ) x) := by
  simp [aux_sym_133, List.ofFn_succ, List.prod_cons, Module.End.mul_apply]

private theorem eq_of_derivation_lem_805 {m : ℕ} (u : Fin m → Derivation ℚ K K) {c : K} (hc : ∀ j, u j c = 0)
    (x : K) :
    aux_sym_133 u (c * x) = c * aux_sym_133 u x := by
  induction m with
  | zero => simp [aux_sym_133]
  | succ m ih =>
    rw [eq_of_derivation_lem_135, eq_of_derivation_lem_135, ih (fun j => u j.succ) (fun j => hc _), Derivation.leibniz, hc 0]
    simp

private theorem sum_eq_zero_of_derivation_lem {r m : ℕ} (v : Fin r → Derivation ℚ K K) (a : Fin m → Fin r)
    {τ : Type} [Fintype τ] (c x : τ → K) (hc : ∀ l b, v b (c l) = 0) (h : ∑ l, c l * x l = 0) :
    ∑ l, c l * aux_sym_133 (v ∘ a) (x l) = 0 := by
  have h' := congrArg (aux_sym_133 (v ∘ a)) h
  rw [map_sum, map_zero] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun l _ => (eq_of_derivation_lem_805 (v ∘ a) (fun j => hc l (a j)) (x l)).symm

omit [CharZero K] in
private theorem eq_zero_of_alg_hom_sum_lem {R : Type} [CommRing R] [Algebra R K] {n k : ℕ} {t : Fin n → K}
    (ht : AlgebraicIndependent R t) (c : (Fin n → Fin k) → R)
    (h : ∑ l, algebraMap R K (c l) * aux_decl_196 t l = 0) : c = 0 := by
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
    simp [f, aux_decl_196]
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.1 ht (hP.trans (map_zero _).symm)
  funext l
  have e := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (f l)) hP0
  simpa only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hf.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using e

end Word

private theorem aux_nonempty_lem_49 {α : Type} {S : Set α} (hS : S.Finite) {n : ℕ}
    (h : n ≤ S.ncard) :
    Nonempty (Fin n ↪ S) := by
  have : Finite S := hS
  have := Fintype.ofFinite S
  refine Function.Embedding.nonempty_of_card_le ?_
  rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]


private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : aux_sym_9536 a y x) (hab : a ≤ b) : aux_sym_9536 b y x := by
  obtain ⟨H, h_step_8519, ⟨aux_sym_8921, hsum⟩, aux_sym_398⟩ := h
  exact ⟨H, h_step_8519, ⟨aux_sym_8921.trans hab, hsum.trans (Nat.pow_le_pow_right two_pos hab)⟩, aux_sym_398⟩

private theorem aux_sym_7553 {X : AuxStruct121} {a b : ℕ} (h : X.AuxNs32 a) (hab : a ≤ b) : X.AuxNs32 b := by
  have h' : AuxNs302 a X.toAuxStruct16 X.y X.c X.w := h
  exact ⟨h'.indep, h'.base, h'.top, h'.card_le.trans hab, fun j => aux_sym_10705 (h'.size.1 j) hab,
    fun l => aux_sym_10705 (h'.size.2.1 l) hab, fun i => aux_sym_10705 (h'.size.2.2 i) hab⟩

private theorem le_of_derivation_lem_119 (expansion : intermediateFieldDerivationSumDef_2) (X : AuxStruct121) {g r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (aux_sym_6589 : X.AuxNs670 g v) : r ≤ X.s := by
  classical
  have h_step_26873 : Set.range v ≤ Submodule.span X.K
      ((Finset.univ.image X.D : Finset (Derivation ℚ X.K X.K)) : Set (Derivation ℚ X.K X.K)) := by
    rintro _ ⟨a, rfl⟩
    rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ (v a) (aux_sym_6589.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span' v aux_sym_6589.2.1 _ h_step_26873
  rw [Cardinal.mk_fin] at h
  have h' : (Finset.univ.image X.D).card ≤ X.s := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin X.s))) (f := X.D)
  have h2 : (r : Cardinal) ≤ (X.s : Cardinal) :=
    h.trans (Nat.cast_le.2 (le_trans (Fintype.card_coe _).le h'))
  exact_mod_cast h2

private theorem mem_of_sum_lem_7 (X : AuxStruct121) {r k : ℕ} (hrs : r ≤ X.s) {σ : Type} [Finite σ]
    (Z : σ → X.K) (hrel : ∀ i : Fin (r + 1) → Fin X.s, ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧
      (∀ l, c l ∈ Set.range Z) ∧ ∑ l, c l * aux_decl_196 (X.T ∘ i) l = 0) :
    ∃ t : Fin (X.s - r) → X.K, AlgebraicIndependent X.κ t ∧ ∀ j, t j ∈ Set.range Z := by
  classical
  obtain ⟨u, hu⟩ := (AlgebraicIndependent.matroid X.κ X.K).exists_isBasis (Set.range Z)
  obtain ⟨hui, h_step_48654, h_step_20108⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hu
  have h_step_43130 : u.Finite := (Set.finite_range Z).subset h_step_48654
  by_cases hcard : X.s - r ≤ u.ncard
  · obtain ⟨e⟩ := aux_nonempty_lem_49 h_step_43130 hcard
    exact ⟨fun j => (e j : X.K), hui.comp e e.injective, fun j => h_step_48654 (e j).2⟩
  exfalso
  push Not at hcard
  have halg : Algebra.IsAlgebraic (Algebra.adjoin X.κ (u ∪ Set.range X.T)) X.K := by
    have hT := X.basis.isAlgebraic
    exact ⟨fun a => (hT.isAlgebraic a).adjoin_of_forall_isAlgebraic
      (fun x hx => absurd (Set.subset_union_right hx.1) hx.2)⟩
  obtain ⟨B, huB, h_step_30557, hB⟩ :=
    exists_isTranscendenceBasis_between u (u ∪ Set.range X.T) Set.subset_union_left hui
  have h_step_17621 : Cardinal.mk B = X.s := by
    rw [hB.cardinalMk_eq_trdeg, ← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have h_step_19817 : B.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (h_step_17621 ▸ Cardinal.natCast_lt_aleph0)
  have h_step_6099 : B.ncard = X.s := by
    rw [← Nat.card_coe_set_eq, Nat.card, h_step_17621, Cardinal.toNat_natCast]
  have hdiff : r + 1 ≤ (B \ u).ncard := by
    rw [Set.ncard_sdiff huB h_step_43130, h_step_6099]
    omega
  obtain ⟨e⟩ := aux_nonempty_lem_49 (S := B \ u) h_step_19817.sdiff hdiff
  have hT : ∀ j, ∃ i, X.T i = (e j : X.K) := fun j => by
    obtain ⟨h1, h2⟩ := (e j).2
    rcases h_step_30557 h1 with h | ⟨i, hi⟩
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
  have h_step_16104 : R = u := hR ▸ Subtype.range_coe
  subst h_step_16104
  have ht' := ht.subalgebraAlgebraicClosure
  obtain ⟨c, hc0, h_step_12891, h_step_48676⟩ := hrel i
  have hmem : ∀ l, c l ∈ Subalgebra.algebraicClosure (Algebra.adjoin X.κ R) X.K :=
    fun l => h_step_20108 _ (h_step_12891 l)
  apply hc0
  have h0 := eq_zero_of_alg_hom_sum_lem ht' (fun l => ⟨c l, hmem l⟩) h_step_48676
  funext l
  exact congrArg Subtype.val (congrFun h0 l)


private theorem sum_ne_zero_of_derivation_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) (h_step_8948 : derivationDef_59 G)
    (short : derivationMatrixDetDef_12) (X : AuxStruct121) {r g k : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (hX : X.AuxNs32 g) (aux_sym_6589 : X.AuxNs670 g v) (hk : k ≤ g) (hrs : r ≤ X.s) (i : Fin (r + 1) → Fin X.s)
    (hi : ¬ derivationSumDef_11 v (aux_decl_196 (k := k) (X.T ∘ i))) :
    ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧
      ∑ l, c l * aux_decl_196 (X.T ∘ i) l = 0 ∧ ∀ l, aux_sym_9536 (G^[7] g) X.y (c l) := by
  classical
  set x : (Fin (r + 1) → Fin k) → X.K := aux_decl_196 (k := k) (X.T ∘ i) with h_step_5469
  let P : ((Fin (r + 1) → Fin k) → X.K) → Prop := fun c =>
    c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧ ∑ l, c l * x l = 0
  have hex : ∃ n, ∃ c, P c ∧ (Finset.univ.filter fun l => c l ≠ 0).card = n := by
    unfold derivationSumDef_11 at hi
    push Not at hi
    obtain ⟨c, hcc, hcs, hc0⟩ := hi
    exact ⟨_, c, ⟨hc0, hcc, hcs⟩, rfl⟩
  obtain ⟨c, ⟨hc0, hcc, hcs⟩, hcard⟩ := Nat.find_spec hex
  have aux_sym_2099 : ∀ c', P c' → Nat.find hex ≤ (Finset.univ.filter fun l => c' l ≠ 0).card :=
    fun c' hc' => Nat.find_min' hex ⟨c', hc', rfl⟩
  obtain ⟨l₀, h_step_36321⟩ := Function.ne_iff.1 hc0
  have hl₀ : c l₀ ≠ 0 := h_step_36321
  set d : (Fin (r + 1) → Fin k) → X.K := fun l => c l * (c l₀)⁻¹ with hd
  have hdc : ∀ l b, v b (d l) = 0 := fun l b => by
    simp [hd, Derivation.leibniz, Derivation.leibniz_inv, hcc]
  have aux_sym_6653 : d l₀ = 1 := mul_inv_cancel₀ hl₀
  have hds : ∑ l, d l * x l = 0 := by
    have e : ∑ l, d l * x l = (∑ l, c l * x l) * (c l₀)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by simp only [hd]; ring
    rw [e, hcs, zero_mul]
  have h_step_55943 : ∀ l, d l ≠ 0 ↔ c l ≠ 0 := fun l => by simp [hd, hl₀]
  let p : (Fin (r + 1) → Fin k) → Prop := fun l => d l ≠ 0 ∧ l ≠ l₀
  let x' : {l // p l} → X.K := fun l => x l
  have hind : derivationSumDef_11 v x' := by
    intro e aux_sym_7728 aux_sym_2136
    by_contra aux_sym_8036
    let e' : (Fin (r + 1) → Fin k) → X.K := fun l => if h : p l then e ⟨l, h⟩ else 0
    have hsum : ∑ l, e' l * x l = ∑ l : {l // p l}, e l * x' l := by
      rw [← Fintype.sum_subtype_add_sum_subtype p (fun l => e' l * x l)]
      have h2 : ∑ l : {l // ¬ p l}, e' l * x l = 0 :=
        Finset.sum_eq_zero fun l _ => by simp [e', l.2]
      rw [h2, add_zero]
      exact Finset.sum_congr rfl fun l _ => by simp [e', l.2, x']
    have hP : P e' := by
      refine ⟨?_, fun l b => ?_, hsum.trans aux_sym_2136⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 aux_sym_8036
        intro h0
        apply hl
        have := congrFun h0 l.1
        simpa [e', l.2] using this
      · by_cases h : p l
        · simp only [e', h, dite_true]
          exact aux_sym_7728 _ b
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
            exact ⟨hp.2, (h_step_55943 l).1 hp.1⟩
        _ < (Finset.univ.filter fun l => c l ≠ 0).card :=
            Finset.card_erase_lt_of_mem (by simp [hl₀])
        _ = Nat.find hex := hcard
    exact absurd (aux_sym_2099 e' hP) (not_le.2 hlt)
  obtain ⟨m, a, hm, aux_sym_6395⟩ := short X.K r {l // p l} v x' hind
  set W : Matrix {l // p l} {l // p l} X.K := Matrix.of fun b l => aux_sym_133 (v ∘ a b) (x' l) with hW
  set u : {l // p l} → X.K := fun b => aux_sym_133 (v ∘ a b) (x l₀) with hu
  have h_step_17762 : W.mulVec (fun l : {l // p l} => d l) = -u := by
    funext b
    have h := sum_eq_zero_of_derivation_lem v (a b) d x hdc hds
    rw [← Fintype.sum_subtype_add_sum_subtype p] at h
    have h2 : ∑ l : {l // ¬ p l}, d l * aux_sym_133 (v ∘ a b) (x l) = u b := by
      rw [Fintype.sum_eq_single ⟨l₀, fun h => h.2 rfl⟩]
      · simp [aux_sym_6653, u]
      · intro l hl
        have h0 : d l = 0 := by
          by_contra h0
          exact l.2 ⟨h0, fun e => hl (Subtype.ext e)⟩
        simp [h0]
    rw [h2] at h
    simp only [Matrix.mulVec, dotProduct, hW, Matrix.of_apply, Pi.neg_apply]
    have h3 : ∑ l : {l // p l}, aux_sym_133 (v ∘ a b) (x' l) * d l =
        ∑ l : {l // p l}, d l * aux_sym_133 (v ∘ a b) (x l) := Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h3]
    exact eq_neg_of_add_eq_zero_left h
  have h_step_2799 : (fun l : {l // p l} => d l) = (W.det)⁻¹ • Matrix.cramer W (-u) := by
    apply Matrix.mulVec_injective_of_det_ne_zero aux_sym_6395
    rw [h_step_17762, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ aux_sym_6395, one_smul]
  have hXs : AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hX
  let E : AuxNs1828 := AuxNs1828.mk X.K (Fin X.m ⊕ Fin X.s) X.y hXs.indep
  have aux_sym_5190 : ∀ n, G (G^[n] g) = G^[n + 1] g := fun n => (Function.iterate_succ_apply' G n g).symm
  have up : ∀ {n n' : ℕ} {z : X.K}, aux_sym_9536 (G^[n] g) X.y z → n ≤ n' →
      aux_sym_9536 (G^[n'] g) X.y z :=
    fun h hn => aux_sym_10705 h (hG.aux_sym_3857 hn le_rfl)
  have hsg : X.s ≤ g := le_trans (Nat.le_add_left _ _) hXs.card_le
  have h_step_19443 : Fintype.card (Fin (r + 1) → Fin k) ≤ G g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc k ^ (r + 1) ≤ (g + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have h_step_164 : Fintype.card {l // p l} ≤ G g :=
    (Fintype.card_subtype_le p).trans h_step_19443
  have aux_sym_8921 : (r + 1) * k ≤ G g :=
    calc (r + 1) * k ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (g + 2) ^ (g + 2) := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hT : ∀ j, aux_sym_9536 (G^[1] g) X.y (X.T j) :=
    fun j => aux_sym_10705 (hXs.size.2.2 j) (hG.aux_sym_582 1 g)
  have hx : ∀ l, aux_sym_9536 (G^[2] g) X.y (x l) := by
    intro l
    rw [← aux_sym_5190 1]
    refine (aux_sym_8186.2.1 E (G^[1] g) (Fin (r + 1))).1 (X.T ∘ i) (x l) (fun j => hT (i j)) ?_
    let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
    refine ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨by simp, by simpa using Nat.one_le_two_pow⟩,
      by simp, ?_⟩
    · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (l j).2.le]
        _ = (r + 1) * k := by simp
        _ ≤ G^[1] g := aux_sym_8921
    · simp only [MvPolynomial.support_monomial, one_ne_zero, reduceIte, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [f, h_step_5469, aux_decl_196]
  have h_step_33896 : ∀ (b : {l // p l}) (l : Fin (r + 1) → Fin k),
      aux_sym_9536 (G^[3] g) X.y (aux_sym_133 (v ∘ a b) (x l)) := by
    intro b l
    rw [← aux_sym_5190 2]
    refine h_step_8948 X (G^[2] g) (m b) (v ∘ a b) (x l) (aux_sym_7553 hX (hG.aux_sym_582 2 g)) ?_ ?_ (hx l)
    · exact ((hm b).le.trans h_step_164).trans (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl)
    · exact fun j => ⟨aux_sym_6589.1 _, fun t => aux_sym_10705 (aux_sym_6589.2.2 _ t) (hG.aux_sym_582 2 g)⟩
  have hneg : ∀ b, aux_sym_9536 (G^[4] g) X.y ((-u) b) := by
    intro b
    rw [← aux_sym_5190 3]
    exact (aux_sym_8186.1 E (G^[3] g) _ _ (h_step_33896 b l₀) (h_step_33896 b l₀)).2.2.1
  have h_step_11852 : Fintype.card {l // p l} ≤ G^[4] g :=
    h_step_164.trans (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl)
  have h_step_53622 : aux_sym_9536 (G^[5] g) X.y W.det := by
    rw [← aux_sym_5190 4]
    exact (aux_sym_8186.2.1 E (G^[4] g) {l // p l}).2 W h_step_11852 fun b l =>
      up (n' := 4) (h_step_33896 b l) (by norm_num)
  have h_step_43057 : ∀ l, aux_sym_9536 (G^[5] g) X.y (W.updateCol l (-u)).det := by
    intro l
    rw [← aux_sym_5190 4]
    refine (aux_sym_8186.2.1 E (G^[4] g) {l // p l}).2 _ h_step_11852 fun b l' => ?_
    by_cases h : l' = l
    · subst h; simpa using hneg b
    · rw [Matrix.updateCol_ne h]
      exact up (n' := 4) (h_step_33896 b l') (by norm_num)
  have hinv : aux_sym_9536 (G^[6] g) X.y (W.det)⁻¹ := by
    rw [← aux_sym_5190 5]
    exact (aux_sym_8186.1 E (G^[5] g) _ _ h_step_53622 h_step_53622).2.2.2.1
  have hint : ∀ n : ℤ, n.natAbs ≤ 1 → aux_sym_9536 (G^[7] g) X.y (n : X.K) := by
    intro n hn
    have h := (aux_sym_8186.1 E (G^[2] g) _ _ (hx l₀) (hx l₀)).2.2.2.2.2 n (hn.trans Nat.one_le_two_pow)
    rw [aux_sym_5190 2] at h
    exact up h (by norm_num)
  refine ⟨d, fun h => by simpa [aux_sym_6653] using congrFun h l₀, hdc, hds, fun l => ?_⟩
  by_cases hl : p l
  · have e : d l = (W.det)⁻¹ * (W.updateCol ⟨l, hl⟩ (-u)).det := by
      have := congrFun h_step_2799 ⟨l, hl⟩
      rw [Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul] at this
      exact this
    rw [e, ← aux_sym_5190 6]
    exact (aux_sym_8186.1 E (G^[6] g) _ _ hinv (up (n' := 6) (h_step_43057 _) (by norm_num))).2.1
  · by_cases h0 : l = l₀
    · subst h0
      simpa [aux_sym_6653] using hint 1 le_rfl
    · have : d l = 0 := by
        by_contra h
        exact hl ⟨h, h0⟩
      simpa [this] using hint 0 (by simp)


theorem aux_lem_8305 : auxDef_12782 := by
  intro expansion short G G' hlift aux_sym_8186 h_step_8948 X r g k v hX aux_sym_6589 hk
  by_cases h : ∃ i : Fin (r + 1) → Fin X.s, derivationSumDef_11 v (aux_decl_196 (k := k) (X.T ∘ i))
  · exact Or.inr h
  left
  push Not at h
  have hrs := le_of_derivation_lem_119 expansion X aux_sym_6589
  choose c hc0 hcc hcs hcz using fun i =>
    sum_ne_zero_of_derivation_lem hlift.1 aux_sym_8186 h_step_8948 short X hX aux_sym_6589 hk hrs i (h i)
  let Z : (Fin (r + 1) → Fin X.s) × (Fin (r + 1) → Fin k) → X.K := fun p => c p.1 p.2
  obtain ⟨t, ht, h_step_22590⟩ := mem_of_sum_lem_7 X hrs Z
    (fun i => ⟨c i, hc0 i, fun l => ⟨(i, l), rfl⟩, hcs i⟩)
  refine ⟨X.s - r, t, Nat.sub_add_cancel hrs, ht, fun j => ?_, fun a j => ?_⟩
  · obtain ⟨⟨i, l⟩, e⟩ := h_step_22590 j
    rw [← e]
    exact aux_sym_10705 (hcz i l) (hlift.le le_rfl (by norm_num))
  · obtain ⟨⟨i, l⟩, e⟩ := h_step_22590 j
    rw [← e]
    exact hcc i l a


end aux_sym_5167.V.AuxNs1934.AuxNs5464
