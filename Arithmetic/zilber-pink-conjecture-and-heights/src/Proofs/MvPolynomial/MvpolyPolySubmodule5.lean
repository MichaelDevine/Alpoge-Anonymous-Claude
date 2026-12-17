module
public import Proofs.NumberField.NumberFieldMvpolyFinrank63

@[expose] public section

noncomputable section
open MvPolynomial

namespace aux_sym_5167.AuxNs333

variable {σ κ K : Type} [Field K] [Fintype κ]

private def AuxNs6207 (c : κ → MvPolynomial σ K) (d : ℕ) (p : MvPolynomial σ K) : Prop :=
  ∃ H : κ → MvPolynomial σ K, (∀ i, (H i).totalDegree ≤ d) ∧ p = ∑ i, c i * H i

variable {c : κ → MvPolynomial σ K}

private lemma AuxNs6207.aux_sym_256 (d : ℕ) : AuxNs6207 c d 0 :=
  ⟨0, fun _ => by simp, by simp⟩

private lemma AuxNs6207.add {d : ℕ} {p q : MvPolynomial σ K} (hp : AuxNs6207 c d p)
    (hq : AuxNs6207 c d q) : AuxNs6207 c d (p + q) := by
  obtain ⟨H, hH, rfl⟩ := hp
  obtain ⟨H', h_step_47210, rfl⟩ := hq
  exact ⟨H + H', fun i => (totalDegree_add _ _).trans (max_le (hH i) (h_step_47210 i)), by
    simp [mul_add, Finset.sum_add_distrib]⟩

private lemma AuxNs6207.mono {d e : ℕ} {p : MvPolynomial σ K} (hp : AuxNs6207 c d p) (hde : d ≤ e) :
    AuxNs6207 c e p := by
  obtain ⟨H, hH, rfl⟩ := hp
  exact ⟨H, fun i => (hH i).trans hde, rfl⟩

private lemma AuxNs6207.aux_lem_454 {d e : ℕ} {p r : MvPolynomial σ K} (hp : AuxNs6207 c d p)
    (hr : r.totalDegree ≤ e) : AuxNs6207 c (e + d) (r * p) := by
  obtain ⟨H, hH, rfl⟩ := hp
  refine ⟨fun i => r * H i, fun i => (totalDegree_mul _ _).trans (add_le_add hr (hH i)), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma AuxNs6207.aux_sym_39 {ι : Type} {d : ℕ} (s : Finset ι) (p : ι → MvPolynomial σ K)
    (hp : ∀ j ∈ s, AuxNs6207 c d (p j)) : AuxNs6207 c d (∑ j ∈ s, p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs6207.aux_sym_256 d
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hp j (Finset.mem_insert_self _ _)).add (ih fun k hk => hp k (Finset.mem_insert_of_mem hk))

private lemma AuxNs6207.aux_lem_199 {G : ℕ} {a b : MvPolynomial σ K} (hab : AuxNs6207 c 0 (a - b))
    (ha : a.totalDegree ≤ G) (hb : b.totalDegree ≤ G) (e : ℕ) :
    AuxNs6207 c (e * G) (a ^ e - b ^ e) := by
  induction e with
  | zero => simpa using AuxNs6207.aux_sym_256 0
  | succ e ih =>
    have hae : (a ^ e).totalDegree ≤ e * G :=
      (totalDegree_pow a e).trans (Nat.mul_le_mul_left e ha)
    have h1 := (hab.aux_lem_454 hae).mono (show e * G + 0 ≤ (e + 1) * G by nlinarith)
    have h2 := (ih.aux_lem_454 hb).mono (show G + e * G ≤ (e + 1) * G by nlinarith)
    have := h1.add h2
    convert this using 1
    ring

private lemma AuxNs6207.sum_prod_mem_of_mvpoly_lem_3 {ι : Type} {G : ℕ} {a b : ι → MvPolynomial σ K}
    (hab : ∀ j, AuxNs6207 c 0 (a j - b j)) (ha : ∀ j, (a j).totalDegree ≤ G)
    (hb : ∀ j, (b j).totalDegree ≤ G) (e : ι → ℕ) (s : Finset ι) :
    AuxNs6207 c ((∑ j ∈ s, e j) * G) (∏ j ∈ s, a j ^ e j - ∏ j ∈ s, b j ^ e j) := by
  classical
  have aux_sym_8921 : ∀ (x : ι → MvPolynomial σ K), (∀ j, (x j).totalDegree ≤ G) → ∀ t : Finset ι,
      (∏ j ∈ t, x j ^ e j).totalDegree ≤ (∑ j ∈ t, e j) * G := by
    intro x hx t
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hx j))
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs6207.aux_sym_256 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 := ((AuxNs6207.aux_lem_199 (hab j) (ha j) (hb j) (e j)).aux_lem_454 (aux_sym_8921 a ha s)).mono
      (show (∑ k ∈ s, e k) * G + e j * G ≤ (e j + ∑ k ∈ s, e k) * G by nlinarith)
    have h2 := (ih.aux_lem_454 ((totalDegree_pow (b j) (e j)).trans (Nat.mul_le_mul_left _ (hb j)))).mono
      (show e j * G + (∑ k ∈ s, e k) * G ≤ (e j + ∑ k ∈ s, e k) * G by nlinarith)
    have := h1.add h2
    convert this using 1
    ring

private lemma AuxNs6207.aeval_of_mvpoly_lem_2 {ι : Type} [Fintype ι] {G : ℕ} {a b : ι → MvPolynomial σ K}
    (hab : ∀ j, AuxNs6207 c 0 (a j - b j)) (ha : ∀ j, (a j).totalDegree ≤ G)
    (hb : ∀ j, (b j).totalDegree ≤ G) (q : MvPolynomial ι K) :
    AuxNs6207 c (q.totalDegree * G) (aeval a q - aeval b q) := by
  simp only [aeval_def, eval₂_eq', ← Finset.sum_sub_distrib, ← mul_sub]
  refine AuxNs6207.aux_sym_39 _ _ fun d hd => ?_
  have h_step_49406 : (∑ j, d j) ≤ q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have := ((AuxNs6207.sum_prod_mem_of_mvpoly_lem_3 hab ha hb d Finset.univ).aux_lem_454
    (totalDegree_C (q.coeff d)).le).mono (show 0 + (∑ j, d j) * G ≤ q.totalDegree * G by
      simpa using Nat.mul_le_mul_right G h_step_49406)
  simpa [MvPolynomial.algebraMap_eq] using this


private def mvpolyOptionDef_8 {ι : Type} (f : κ → MvPolynomial ι K) : κ → MvPolynomial (Option ι) K :=
  fun i => X none * rename some (f i)

omit [Fintype κ] in
private lemma poly_eq_of_mvpoly_lem_24 {ι : Type} (p : MvPolynomial ι K) :
    optionEquivLeft K ι (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp, optionEquivLeft_X_some]

private lemma mvpoly_sum_le_of_poly_lem {ι : Type} {n g E : ℕ} (f : κ → MvPolynomial ι K)
    (ψ : Fin n → MvPolynomial (Option ι) K) (ℓ : Fin n → MvPolynomial ι K)
    (hψ : ∀ j, (ψ j).totalDegree ≤ g + 1) (hℓ : ∀ j, (ℓ j).totalDegree ≤ 1)
    (h_step_350 : ∀ j, AuxNs6207 (mvpolyOptionDef_8 f) 0 (ψ j - rename some (ℓ j)))
    (m : Polynomial (MvPolynomial (Fin n) K)) (hm : m.Monic)
    (aux_sym_8921 : ∀ k ≤ m.natDegree, (m.coeff k).totalDegree + k ≤ E)
    (aux_sym_5102 : m.eval₂ (aeval ψ).toRingHom (X none) = 0) :
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ E * (g + 1)) ∧ ∑ i, h i * f i = 1 := by
  have hb : ∀ j, (rename some (ℓ j) : MvPolynomial (Option ι) K).totalDegree ≤ g + 1 :=
    fun j => (totalDegree_rename_le _ _).trans ((hℓ j).trans (by omega))
  have hdiff : AuxNs6207 (mvpolyOptionDef_8 f) (E * (g + 1)) (m.eval₂ (aeval ψ).toRingHom (X none) -
      m.eval₂ (aeval fun j => rename some (ℓ j)).toRingHom (X none)) := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    refine AuxNs6207.aux_sym_39 _ _ fun k hk => ?_
    have hk' : k ≤ m.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← sub_mul]
    have hX : ((X none : MvPolynomial (Option ι) K) ^ k).totalDegree ≤ k :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    have := (AuxNs6207.aeval_of_mvpoly_lem_2 h_step_350 hψ hb (m.coeff k)).aux_lem_454 hX
    have hbound : k + (m.coeff k).totalDegree * (g + 1) ≤ E * (g + 1) := by nlinarith [aux_sym_8921 k hk']
    have h2 := this.mono hbound
    rw [mul_comm (X none ^ k)] at h2
    exact h2
  rw [aux_sym_5102, zero_sub] at hdiff
  obtain ⟨H, hH, hsum⟩ := hdiff
  have hL : optionEquivLeft K ι (m.eval₂ (aeval fun j => rename some (ℓ j)).toRingHom (X none)) =
      m.map (aeval ℓ).toRingHom := by
    have := Polynomial.hom_eval₂ m (aeval fun j => rename some (ℓ j)).toRingHom
      (optionEquivLeft K ι).toRingEquiv.toRingHom (X none)
    refine this.trans ?_
    rw [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, optionEquivLeft_X_none]
    have hcomp : ((optionEquivLeft K ι : MvPolynomial (Option ι) K →+* _).comp
        (aeval fun j => rename some (ℓ j)).toRingHom) =
        (Polynomial.C : MvPolynomial ι K →+* _).comp (aeval ℓ : MvPolynomial (Fin n) K →ₐ[K] _).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · simp [optionEquivLeft_C]
      · simp [poly_eq_of_mvpoly_lem_24]
    rw [hcomp]
    rfl
  have key := congrArg (fun p => (optionEquivLeft K ι p).coeff m.natDegree) hsum
  simp only [map_neg, hL, Polynomial.coeff_neg, Polynomial.coeff_map, hm.coeff_natDegree, map_one, map_sum,
    map_mul, mvpolyOptionDef_8, optionEquivLeft_X_none, poly_eq_of_mvpoly_lem_24, Polynomial.finsetSum_coeff] at key
  cases hN : m.natDegree with
  | zero =>
    rw [hN] at key
    simp at key
  | succ N =>
    rw [hN] at key
    simp only [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at key
    refine ⟨fun i => -((optionEquivLeft K ι (H i)).coeff N), fun i => ?_, ?_⟩
    · rw [totalDegree_neg]
      exact (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (hH i)
    · simp only [neg_mul, Finset.sum_neg_distrib]
      rw [← neg_eq_iff_eq_neg.mpr key.symm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma sum_eq_lem_214 {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι K)
    (hf : ∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) :
    ∃ c : κ → MvPolynomial ι K, ∑ i, c i * f i = 1 := by
  rw [← Ideal.mem_span_range_iff_exists_fun]
  by_contra h1
  have hI : Ideal.span (Set.range f) ≠ ⊤ := fun h => h1 (h ▸ Submodule.mem_top)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let _ := Ideal.Quotient.field m
  have : Module.Finite K (MvPolynomial ι K ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  let φ : (MvPolynomial ι K ⧸ m) →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨i, hi⟩ := hf (fun l => φ (Ideal.Quotient.mk m (X l)))
  apply hi
  have : ∀ p : MvPolynomial ι K, aeval (fun l => φ (Ideal.Quotient.mk m (X l))) p = φ (Ideal.Quotient.mkₐ K m p) := by
    intro p
    rw [← AlgHom.comp_apply]
    congr 1
    ext l
    simp
  rw [this, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.subset_span ⟨i, rfl⟩)), map_zero]

private lemma mvpoly_option_eq_of_sum_lem {K ι κ : Type} [Field K] [Fintype κ] (f u : κ → MvPolynomial ι K)
    (hu : ∑ i, u i * f i = 1) :
    Algebra.adjoin K (Set.range (Sum.elim (fun l => X (some l)) (fun i => X none * rename some (f i)) :
      ι ⊕ κ → MvPolynomial (Option ι) K)) = ⊤ := by
  set S := Algebra.adjoin K (Set.range (Sum.elim (fun l => X (some l)) (fun i => X none * rename some (f i)) :
      ι ⊕ κ → MvPolynomial (Option ι) K))
  have h_step_55918 : ∀ p : MvPolynomial ι K, rename some p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa using S.algebraMap_mem a
    | add p q hp hq => simpa using S.add_mem hp hq
    | mul_X p l hp =>
      rw [map_mul, rename_X]
      exact S.mul_mem hp (Algebra.subset_adjoin ⟨Sum.inl l, rfl⟩)
  rw [eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff, Set.range_subset_iff]
  intro o
  cases o with
  | some l => exact Algebra.subset_adjoin ⟨Sum.inl l, rfl⟩
  | none =>
    have : (X none : MvPolynomial (Option ι) K) = ∑ i, rename some (u i) * (X none * rename some (f i)) := by
      calc (X none : MvPolynomial (Option ι) K) = X none * rename some (∑ i, u i * f i) := by simp [hu]
        _ = _ := by rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [this]
    exact S.sum_mem fun i _ => S.mul_mem (h_step_55918 _) (Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩)

private lemma card_eq_of_mvpoly_lem {K σ : Type} [Field K] [Fintype σ] {n : ℕ}
    {ψ : Fin n → MvPolynomial σ K} (hψ : AlgebraicIndependent K ψ)
    (hint : Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) (MvPolynomial σ K)) :
    n = Fintype.card σ := by
  have h1 : IsTranscendenceBasis K ψ := hψ.isTranscendenceBasis_iff_isAlgebraic.mpr inferInstance
  have h2 : IsTranscendenceBasis K (X : σ → MvPolynomial σ K) := by
    refine (algebraicIndependent_X σ K).isTranscendenceBasis_iff_isAlgebraic.mpr ?_
    exact ⟨fun x => by
      exact isAlgebraic_algebraMap (R := Algebra.adjoin K (Set.range (X : σ → MvPolynomial σ K)))
        (⟨x, by rw [adjoin_range_X]; trivial⟩)⟩
  have := h1.cardinalMk_eq h2
  simpa using this

private lemma mvpoly_poly_eq_zero_lem_24 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {n : ℕ}
    {ψ : Fin n → A} (hψ : AlgebraicIndependent K ψ) {z : A}
    (hz : IsIntegral (Algebra.adjoin K (Set.range ψ)) z) {W : Polynomial (MvPolynomial (Fin n) K)}
    (hW : W.eval₂ (aeval ψ).toRingHom z = 0) :
    ∃ m : Polynomial (MvPolynomial (Fin n) K), m.Monic ∧ m ∣ W ∧ m.eval₂ (aeval ψ).toRingHom z = 0 := by
  let _ : Algebra (MvPolynomial (Fin n) K) A := (aeval ψ).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) A) := hψ
  have : Module.IsTorsionFree (MvPolynomial (Fin n) K) A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hz' : IsIntegral (MvPolynomial (Fin n) K) z := by
    obtain ⟨p, hp, hpz⟩ := hz
    refine ⟨p.map hψ.aevalEquiv.symm.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpz using 2
    ext b
    change aeval ψ (hψ.aevalEquiv.symm b) = (b : A)
    rw [← hψ.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  exact ⟨minpoly _ z, minpoly.monic hz', minpoly.isIntegrallyClosed_dvd hz' hW, minpoly.aeval _ z⟩

private def aux_decl_143 {ι : Type} (f : κ → MvPolynomial ι K) : ι ⊕ κ → MvPolynomial (Option ι) K :=
  Sum.elim (fun l => X (some l)) (mvpolyOptionDef_8 f)

private lemma mvpoly_le_of_submodule_option_lem {ι : Type} [Fintype ι] {g : ℕ} (f : κ → MvPolynomial ι K)
    (hf : ∀ i, (f i).totalDegree ≤ g) {p : MvPolynomial (Option ι) K}
    (hp : p ∈ Submodule.span K (Set.range (aux_decl_143 f))) :
    p.totalDegree ≤ g + 1 ∧ ∃ ℓ : MvPolynomial ι K, ℓ.totalDegree ≤ 1 ∧
      AuxNs6207 (mvpolyOptionDef_8 f) 0 (p - rename some ℓ) := by
  refine ⟨?_, ?_⟩
  · have hle : Submodule.span K (Set.range (aux_decl_143 f)) ≤ restrictTotalDegree (Option ι) K (g + 1) := by
      rw [Submodule.span_le, Set.range_subset_iff]
      rintro (l | i)
      · rw [SetLike.mem_coe, mem_restrictTotalDegree]
        simp [aux_decl_143, totalDegree_X]
      · rw [SetLike.mem_coe, mem_restrictTotalDegree]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, add_comm]
        exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans (hf i)) 1
    exact (mem_restrictTotalDegree _ _ _).mp (hle hp)
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hp
    refine ⟨∑ l, a (Sum.inl l) • X l, ?_, fun i => C (a (Sum.inr i)), fun i => by simp, ?_⟩
    · exact (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun l _ => (totalDegree_smul_le _ _).trans (by simp [totalDegree_X]))
    · rw [Fintype.sum_sum_type]
      simp only [aux_decl_143, Sum.elim_inl, Sum.elim_inr, map_sum, map_smul, rename_X, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_C_mul, mul_comm]

theorem aux_lem_33523 : auxDef_4709 := by
  intro h_step_48183 h_step_30612 K ι κ _ _ _ _ g f hf aux_sym_6647
  classical
  obtain ⟨u, hu⟩ := sum_eq_lem_214 f aux_sym_6647
  obtain ⟨n, ψ, hind, h_step_26873, hint⟩ := h_step_48183 K (MvPolynomial (Option ι) K) (ι ⊕ κ) (aux_decl_143 f)
    (mvpoly_option_eq_of_sum_lem f u hu)
  have hn : n = Fintype.card (Option ι) := card_eq_of_mvpoly_lem hind hint
  choose h_step_6487 ℓ hℓ h_step_350 using fun j => mvpoly_le_of_submodule_option_lem f hf (h_step_26873 j)
  let e : Option ι ≃ Fin n := Fintype.equivFinOfCardEq hn.symm
  obtain ⟨W, h_step_30850, h_step_16, h_step_8023⟩ := h_step_30612 K (Option ι) (g + 1)
    (fun o => o.elim (X none) fun o' => ψ (e o')) (Nat.succ_pos g) (by
      rintro (_ | o)
      · simp [totalDegree_X]
      · exact h_step_6487 _)
  set E := (Fintype.card (Option ι) + 1) * (g + 1) ^ Fintype.card (Option ι) with hE
  set W₂ := rename (Option.map e) W with hW₂
  have h_step_5543 : W₂ ≠ 0 := fun h => h_step_30850 (rename_injective _ (Option.map_injective e.injective) (by
    rw [← hW₂, h, map_zero]))
  have h_step_25361 : W₂.totalDegree ≤ E := (totalDegree_rename_le _ _).trans h_step_16
  have h_step_35734 : aeval (fun o : Option (Fin n) => o.elim (X none) ψ) W₂ = 0 := by
    have hcomp : ((fun o : Option (Fin n) => o.elim (X none) ψ) ∘ Option.map e) =
        fun o => o.elim (X none) fun o' => ψ (e o') := by
      funext o
      cases o <;> rfl
    rw [hW₂, aeval_rename, hcomp]
    exact h_step_8023
  have heval : ∀ p : MvPolynomial (Option (Fin n)) K,
      (optionEquivLeft K (Fin n) p).eval₂ (aeval ψ).toRingHom (X none) =
        aeval (fun o : Option (Fin n) => o.elim (X none) ψ) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [optionEquivLeft_C]
    | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
    | mul_X p o hp =>
      rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
      cases o with
      | none => rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
      | some j =>
        rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X]
        exact congrArg _ (aeval_X ψ j)
  obtain ⟨m, hm, hdvd, aux_sym_5102⟩ := mvpoly_poly_eq_zero_lem_24 hind (hint.isIntegral (X none))
    ((heval W₂).trans h_step_35734)
  have h_step_14490 : ∀ k ≤ m.natDegree, (m.coeff k).totalDegree + k ≤ E := by
    set m' := (optionEquivLeft K (Fin n)).symm m with hm'
    have h_step_35372 : m'.totalDegree ≤ W₂.totalDegree := by
      obtain ⟨q, hq⟩ := hdvd
      have h_step_15630 : W₂ = m' * (optionEquivLeft K (Fin n)).symm q := by
        rw [hm', ← map_mul, ← hq, AlgEquiv.symm_apply_apply]
      have aux_sym_2439 : (optionEquivLeft K (Fin n)).symm q ≠ 0 := fun h => h_step_5543 (by rw [h_step_15630, h, mul_zero])
      have hm0 : m' ≠ 0 := fun h => h_step_5543 (by rw [h_step_15630, h, zero_mul])
      rw [h_step_15630, totalDegree_mul_of_isDomain hm0 aux_sym_2439]
      omega
    have hcoe : optionEquivLeft K (Fin n) m' = m := AlgEquiv.apply_symm_apply _ _
    intro k hk
    have aux_sym_1276 := natDegree_optionEquivLeft K m'
    rw [hcoe] at aux_sym_1276
    have aux_sym_9143 : k ≤ m'.totalDegree := (hk.trans_eq aux_sym_1276).trans (degreeOf_le_totalDegree _ _)
    have := totalDegree_coeff_optionEquivLeft_add_le K (Fin n) m' k aux_sym_9143
    rw [hcoe] at this
    omega
  obtain ⟨h, hh, hsum⟩ := mvpoly_sum_le_of_poly_lem f ψ ℓ h_step_6487 hℓ h_step_350 m hm h_step_14490 aux_sym_5102
  refine ⟨h, fun i => (hh i).trans (le_of_eq ?_), hsum⟩
  simp only [hE, auxDef_1055, Fintype.card_option]
  ring

end aux_sym_5167.AuxNs333
