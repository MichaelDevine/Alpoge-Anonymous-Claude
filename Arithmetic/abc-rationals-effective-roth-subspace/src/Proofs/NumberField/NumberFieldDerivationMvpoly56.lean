import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly140
import Proofs.MvPolynomial.MvpolyPolyMatrix146
import Proofs.Derivation.DerivationMvpolyRingHom9
import Proofs.Computability.ComputableLe8

section

noncomputable section
namespace aux_sym_4781.AuxNs3157.AuxNs47
open aux_sym_5167 aux_sym_5167.V _root_.aux_sym_4157 MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3157.AuxNs210
open Fintype (card)

namespace AuxNs1589

def mvpolyDef_73 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem aeval_eq_of_mvpoly_lem_14 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (mvpolyDef_73 Q) := by
  unfold subst mvpolyDef_73
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem coeff_aeval_eq_of_mvpoly_lem {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ)
    (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((mvpolyDef_73 Q).coeff m) := by
  rw [aeval_eq_of_mvpoly_lem_14, coeff_map]
  rfl

theorem coeff_eq_of_mvpoly_lem_63 {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem finsupp_eq_lem_142 {S₁ S₂ : Type} (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

theorem mvpoly_coeff_le_lem_14 {R S₁ S₂ : Type} [CommSemiring R]
    (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, coeff_eq_of_mvpoly_lem_63] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [finsupp_eq_lem_142] at hle
  change γ.degree ≤ _
  omega

theorem coeff_eq_zero_of_mvpoly_lem_9 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (mvpolyDef_73 Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree :=
        le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [mvpolyDef_73, AuxNs210.AuxNs3435.coeff_eq_of_mvpoly_lem_63] using key

theorem coeff_of_mvpoly_lem_15 {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : aux_sym_388 g Q)
    (m : ι →₀ ℕ) : aux_sym_388 g ((mvpolyDef_73 Q).coeff m) :=
  AuxNs210.AuxNs3435.coeff_of_mvpoly_lem_27 (AuxNs210.AuxNs3435.aux_sym_10023 hQ _) m

def mvpolyMatrixFinsetDef_3 {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem sum_eq_of_finset_lem_127 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem det_aeval_ne_zero_of_mvpoly_lem {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : mvpolyFinsetAevalDef_14 T q x) :
        aeval x (mvpolyMatrixFinsetDef_3 T q).det ≠ 0 := by
  intro aux_sym_6395
  set M := (mvpolyMatrixFinsetDef_3 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← aux_sym_6395, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_eq_of_finset_lem_127 T _ fun l hl => by simp [w, hl]]
    have h_step_41242 := congrFun aux_sym_6589 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, mvpolyMatrixFinsetDef_3, Matrix.of_apply,
      Pi.zero_apply] at h_step_41242
    rw [← h_step_41242]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine aux_sym_10642 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

theorem derivation_eq_lem_7 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} →
      Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F), ∀ k j : {i // i ∉ T}, D k (q j) = if k =
          j then (mvpolyMatrixFinsetDef_3 T q).det else 0 := by
  refine ⟨fun k => ∑ l, (mvpolyMatrixFinsetDef_3 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (mvpolyMatrixFinsetDef_3 T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (mvpolyMatrixFinsetDef_3 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [mvpolyMatrixFinsetDef_3, mul_comm] using h
  · simpa [mvpolyMatrixFinsetDef_3, mul_comm, hkj, Ne.symm hkj] using h

theorem aeval_eval_of_mvpoly_lem {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) =
        aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

def aux_sym_203 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem aux_injective_lem_295 {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (aux_sym_203 : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [aux_sym_203] using DFunLike.congr_fun h j)

def mvpolySumDef_14 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (aux_sym_203 β) (a β)

theorem coeff_eq_lem_15 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (mvpolySumDef_14 a).coeff (aux_sym_203 β) = a β := by
  classical
  rw [mvpolySumDef_14, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (aux_injective_lem_295 h) hβ'
  · simp

theorem aux_sym_8830 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (mvpolySumDef_14 a).coeff α = 0 ∨ ∃ β, (mvpolySumDef_14 a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), aux_sym_203 β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, coeff_eq_lem_15 a β⟩
  · refine .inl ?_
    rw [mvpolySumDef_14, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim

theorem mvpoly_card_le_lem_5 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (mvpolySumDef_14 a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (aux_sym_203 β) j = ∑ j, (β j : ℕ) := by simp [aux_sym_203]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp

theorem aeval_sum_eq_lem_7 {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A]
    [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (mvpolySumDef_14 a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [mvpolySumDef_14, aeval_monomial, Finsupp.prod_fintype, aux_sym_203, Algebra.smul_def]

theorem aux_ne_zero_lem_1163 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : mvpolySumDef_14 a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := coeff_eq_lem_15 a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)

def aux_sym_147 {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

def mvpolyFinsetOptionDef_10 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, aux_sym_147 T ρ l j ^ (β j : ℕ)

theorem card_option_of_mvpoly_lem {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, aux_sym_388 g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    aux_sym_388 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (mvpolyFinsetOptionDef_10 T ρ l β) := by
  have hgen : ∀ j, aux_sym_388 g (aux_sym_147 T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact AuxNs210.AuxNs3435.aux_sym_6714 hg (AuxNs210.AuxNs3435.mvpoly_lem_226 _)
  have := AuxNs210.AuxNs3435.prod_of_mvpoly_lem_2 Finset.univ
      (fun j => aux_sym_147 T ρ l j ^ (β j : ℕ)) fun j _ =>
    AuxNs210.AuxNs3435.aux_sym_6714 (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (AuxNs210.AuxNs3435.aux_lem_9332 (hgen j) (β j : ℕ))
  simpa [mvpolyFinsetOptionDef_10] using this

theorem option_prod_eq_of_mvpoly_lem_2 {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (mvpolyFinsetOptionDef_10 T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, mvpolyFinsetOptionDef_10, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [aux_sym_147]

theorem aux_ne_zero_lem_853 {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F]
    (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0)
    (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (aux_sym_203 m)
  have aux_sym_5181 : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_5181
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have h_step_2717 : m = aux_sym_203 fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [aux_sym_203]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [h_step_2717]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem aux_sym_2091 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht]

theorem card_option_of_number_field_lem {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F]
    (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ)
    (hx : mvpolyFinsetAevalDef_14 T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (mvpolyFinsetOptionDef_10 T ρ l β) = 0) :
    mvpolyDef_267 (card ({i // i ∉ T} ⊕ Option T) * D) r
        fun o : Option T => o.elim (x l) fun t =>
        x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := mvpolySumDef_14 a with h_step_33335
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [h_step_33335, aeval_sum_eq_lem_7, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [option_prod_eq_of_mvpoly_lem_2]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have aux_sym_8036 : W' ≠ 0 := fun h => aux_ne_zero_lem_1163 ha
      ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, aux_sym_2099⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 aux_sym_8036)
  obtain ⟨aux_sym_10287, h_step_21353⟩ := derivation_eq_lem_7 T q
  have key := AuxNs3157.AuxNs210.AuxNs32.aux_lem_6784 (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (mvpolyMatrixFinsetDef_3 T q).det aux_sym_10287 (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (det_aeval_ne_zero_of_mvpoly_lem T q x hx) h_step_21353
    (by rw [hW', aeval_eval_of_mvpoly_lem]; exact hW)
        (fun β' hβ' => aux_sym_2099 β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (mvpoly_coeff_le_lem_14 W β).trans (mvpoly_card_le_lem_5 a)
  · rw [hW', coeff_eq_of_mvpoly_lem_63]
    rcases aux_sym_8830 a (Finsupp.sumElim β α) with h | ⟨β', h⟩
    · rw [h, aux_sym_2091]; exact hr0
    · rw [h]; exact hr β'
  · rw [coeff_map] at key
    change aeval x (rename e (W'.coeff β)) = 0 at key
    rw [aeval_rename] at key
    have aux_sym_2202 : (fun o : Option T => o.elim (x l) fun t => x t) = x ∘ e := by
      funext o
      cases o <;> rfl
    rw [← coe_aeval_eq_eval, aux_sym_2202]
    exact key

end AuxNs1589
open AuxNs1589 in
theorem aux_lem_30167 : AuxNs1589 := by
  classical
  intro G G' hL hK g F π ι _ _ _ _ p T ρ x hcard hρ hx l
  have hG := hL.1
  have hg1 : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have aux_sym_5952 : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set aux_sym_2291 := card ({i // i ∉ T} ⊕ Option T) with h_step_15598
  set D := (aux_sym_2291 * g + 1) ^ card ι with hD
  set n := aux_sym_2291 * (D * g) with hn
  have aux_sym_7917 : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), aux_sym_388 n (mvpolyFinsetOptionDef_10 T ρ l β) :=
    fun β => card_option_of_mvpoly_lem T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (mvpolyDef_73 (mvpolyFinsetOptionDef_10 T ρ l β)).coeff m with hA
  have h_step_22857 : ∀ m β, aeval p (A m β) = (subst p (mvpolyFinsetOptionDef_10 T ρ l β)).coeff m :=
    fun m β => (coeff_aeval_eq_of_mvpoly_lem _ _ _).symm
  have h_step_40890 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (aux_sym_2291 * g + 1) * (D + 1) := by
      calc n + 1 ≤ aux_sym_2291 * (D * g) + (aux_sym_2291 * g + D + 1) := by omega
        _ = (aux_sym_2291 * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((aux_sym_2291 * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ aux_sym_2291 := by rw [aux_sym_5952, pow_succ']
  obtain ⟨a₀, ha₀, h_step_24555⟩ := aux_ne_zero_lem_853 (fun β => subst p (mvpolyFinsetOptionDef_10 T ρ l β)) n
    (fun β m i hi => by rw [coeff_aeval_eq_of_mvpoly_lem, coeff_eq_zero_of_mvpoly_lem_9 _ m i ((aux_sym_7917 β).1.trans_lt hi),
                          map_zero])
    h_step_40890
  have hex : ∃ a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F, a ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * a β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι F => P.coeff m) h_step_24555
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι F).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_step_22857, mul_comm]
  set g₁ := (D + 1) ^ aux_sym_2291 + n with hg₁
  obtain ⟨a, ha, h_step_43670, h_step_17762⟩ := hK g₁ F π (ι →₀ ℕ) _ p A
    (by simp only [Fintype.card_fun, Fintype.card_fin, hg₁]; convert Nat.le_add_right _ n using 2)
    (fun m β => AuxNs210.AuxNs3435.aux_sym_6714 (by omega) (coeff_of_mvpoly_lem_15 (aux_sym_7917 β) m)) hex
  have hsum : ∑ β, a β • subst p (mvpolyFinsetOptionDef_10 T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← h_step_17762 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_step_22857, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => aux_sym_6339 (p k))
  obtain ⟨H, h_step_8519, h_step_22732, h_step_34958, h_step_10615⟩ :=
    card_option_of_number_field_lem p T ρ x l a _ hx ha h_step_43670 (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have h_step_44932 : aux_sym_2291 ≤ G^[1] g := by
    rw [aux_sym_5952]
    exact hG.aux_sym_266 (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.aux_sym_32 (hG.aux_sym_266 (hG.aux_sym_351 h_step_44932 (hG.aux_sym_582 1 g)) (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.aux_sym_266 h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.aux_sym_266 (hG.aux_sym_32 h5 (hG.up h_step_44932 (by norm_num)))
      (hG.aux_sym_351 (hG.up h_step_44932 (by norm_num)) (hG.aux_sym_351 h4 (hG.aux_sym_582 4 g)))
  have h_step_21305 : G g₁ ≤ G' g := hL.le (hG.aux_le_lem_6 h7) (by norm_num)
  have aux_sym_8921 : aux_sym_2291 * D ≤ G' g := hL.le (hG.aux_sym_351 (hG.up h_step_44932 (by norm_num)) h4) (by norm_num)
  exact ⟨H, h_step_8519, h_step_22732.trans aux_sym_8921,
    fun α => (h_step_34958 α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_21305) hr0), h_step_10615⟩

end aux_sym_4781.AuxNs3157.AuxNs47
