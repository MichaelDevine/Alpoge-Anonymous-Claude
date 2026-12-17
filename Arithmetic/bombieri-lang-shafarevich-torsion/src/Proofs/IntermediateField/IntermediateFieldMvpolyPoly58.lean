import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix24
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq3
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly42
import Proofs.NumberField.NumberFieldMvpolySubmoduleDefs
import Proofs.Galois.GaloisIntermediateFieldValuationExists
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.W
open MvPolynomial IntermediateField AuxNs aux_sym_10004.AuxNs3998
open aux_sym_10583 (aux_sym_138 aux_sym_79 aux_sym_407)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

abbrev aux_decl_224 (κ : Type) [Field κ] [Algebra κ Ω] (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid κ Ω).closure s
theorem aux_sym_6566 {s : Set Ω} {a : Ω} : a ∈ aux_decl_224 κ s ↔ IsAlgebraic (adjoin κ s) a := by
  rw [isAlgebraic_adjoin_iff, aux_decl_224, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem aux_lem_26977 {s t : Set Ω} (h : s ⊆ aux_decl_224 κ t) : aux_decl_224 κ s ⊆ aux_decl_224 κ t := Matroid.closure_subset_closure_of_subset_closure h
theorem aux_lem_12645 {s : Set Ω} {a : Ω} (h : a ∈ adjoin κ s) : a ∈ aux_decl_224 κ s := aux_sym_6566.2 (isAlgebraic_algebraMap (⟨a, h⟩ : adjoin κ s))
theorem aux_lem_17425 (s : Set Ω) : s ⊆ aux_decl_224 κ s := fun _ h => aux_lem_12645 (subset_adjoin _ _ h)
theorem aux_lem_22276 {a : Ω} : a ∈ aux_decl_224 κ ∅ ↔ IsAlgebraic κ a := by
  rw [aux_sym_6566, adjoin_empty]
  exact ⟨fun h => h.restrictScalars κ, fun h => h.tower_top _⟩
theorem aux_sym_105 {a b c d e : Ω} (hc : c ∉ aux_decl_224 κ ∅) (hd : d ∉ aux_decl_224 κ {c}) (h : {e, d, c} ⊆ aux_decl_224 κ {a, b}) : e ∈ aux_decl_224 κ {d, c} :=
  by_contra fun n => by
    have := ((Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)).trans ((Matroid.eRk_le_encard _ _).trans
      (Set.encard_insert_le _ _))
    rw [Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, n⟩, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hd⟩,
      ← insert_empty_eq c, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hc⟩, Matroid.eRk_empty, Set.encard_singleton] at this
    exact absurd this (by decide)
theorem aux_lem_7875 {s : Set Ω} : aux_sym_79 κ s = 1 ↔ ∃ u ∈ adjoin κ s, Transcendental κ u ∧ s ⊆ aux_decl_224 κ {u} := by
  have k : ∀ u a : adjoin κ s, IsAlgebraic (Algebra.adjoin κ (Set.range fun _ : Unit => u)) a ↔ a.1 ∈ aux_decl_224 κ {u.1} := fun u a => by
    have e := (Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective
    rw [aux_sym_6566, isAlgebraic_adjoin_iff, Set.range_const, show Algebra.adjoin κ {u.1} = (Algebra.adjoin κ {u}).map (adjoin κ s).val by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl]
    exact (isAlgebraic_ringHom_iff_of_comp_eq ((Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective)
      (adjoin κ s).val Subtype.val_injective (by ext; rfl)).symm
  have t : ∀ u : adjoin κ s, AlgebraicIndependent κ (fun _ : Unit => u) ↔ Transcendental κ u.1 := fun u =>
    algebraicIndependent_unique_type_iff.trans (transcendental_algebraMap_iff (A := Ω) Subtype.val_injective).symm
  constructor
  · intro h
    obtain ⟨ι, v, aux_sym_6589⟩ := exists_isTranscendenceBasis' κ (adjoin κ s)
    obtain ⟨e⟩ := Cardinal.eq.1 ((aux_sym_6589.cardinalMk_eq_trdeg.trans h).trans Cardinal.mk_unit.symm)
    have w := (isTranscendenceBasis_equiv e.symm).2 aux_sym_6589
    exact ⟨_, (v (e.symm ())).2, (t _).1 w.1, fun a ha => (k _ ⟨a, subset_adjoin _ _ ha⟩).1 (w.isAlgebraic.isAlgebraic _)⟩
  · rintro ⟨u, hu, h1, h2⟩
    exact ((((t ⟨u, hu⟩).2 h1).isTranscendenceBasis_iff_isAlgebraic.2
      ⟨fun a => (k _ a).2 (aux_lem_26977 h2 (aux_lem_12645 a.2))⟩).cardinalMk_eq_trdeg).symm.trans Cardinal.mk_unit

theorem conj [IsAlgClosed Ω] {a b : Ω} (h : ∀ p : Polynomial κ, Polynomial.aeval a p = 0 ↔ Polynomial.aeval b p = 0) :
    ∃ σ : Ω ≃ₐ[κ] Ω, σ a = b := by
  have e : ∀ (c : Ω) (P : MvPolynomial Unit κ), aeval (fun _ => c) P = Polynomial.aeval c (aeval (fun _ => Polynomial.X) P) :=
    fun c P => by rw [comp_aeval_apply]; simp
  exact (aux_sym_10583.D.aux_decl_416 (y := fun _ : Unit => a) (y' := fun _ => b) (Ideal.ext fun P => by
    simp only [aux_sym_407, RingHom.mem_ker, e, h])).imp fun σ h => congrFun h ()
theorem of_alg_hom_lem_146 [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : (Set.range fun σ : Ω ≃ₐ[κ] Ω => σ a).Finite) : IsAlgebraic κ a :=
  by_contra fun n => Set.infinite_range_of_injective (f := fun c : κ => a + algebraMap κ Ω c)
    (fun _ _ e => (algebraMap κ Ω).injective (add_left_cancel e)) (h.subset (by
      rintro _ ⟨c, rfl⟩
      have m : Transcendental κ (a + algebraMap κ Ω c) := fun e => n (by simpa using e.sub (isAlgebraic_algebraMap c))
      exact conj fun p => ⟨fun e => by simp [_root_.transcendental_iff.1 n p e], fun e => by simp [_root_.transcendental_iff.1 m p e]⟩))
theorem aux_sym_35 [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : ∀ σ : Ω ≃ₐ[κ] Ω, σ a = a) : a ∈ (algebraMap κ Ω).range := by
  classical
  have i := (of_alg_hom_lem_146 ((Set.finite_singleton a).subset (by rintro _ ⟨σ, rfl⟩; exact h σ))).isIntegral
  refine minpoly.natDegree_eq_one_iff.1 (le_antisymm ?_ (minpoly.natDegree_pos i))
  rw [← Polynomial.card_rootSet_eq_natDegree (K := Ω) (minpoly.irreducible i).separable (IsAlgClosed.splits _)]
  have k : ∀ b : (minpoly κ a).rootSet Ω, b.1 = a := fun b => by
    have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible i) (Polynomial.aeval_eq_zero_of_mem_rootSet b.2) (minpoly.monic i)
    obtain ⟨σ, hσ⟩ := conj (κ := κ) (a := a) (b := b) fun p => by rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← e]
    exact hσ.symm.trans (h σ)
  exact Fintype.card_le_one_iff.2 fun b c => Subtype.ext ((k b).trans (k c).symm)

variable (κ) in
def AuxNs4042 (x : Fin 3 → Ω) : Prop := ∀ A : aux_sym_7951 κ 2, AuxNs781 A → aeval x A ≠ 0
variable {x y : Fin 3 → Ω} {f : aux_sym_328 κ 2} {q q' A : aux_sym_7951 Ω 2} {b : ℕ}
theorem AuxNs4042.aux_lem_22866 (h : AlgebraicIndependent κ x) : AuxNs4042 κ x := fun _ a => (map_ne_zero_iff _ h).2 a.1
theorem AuxNs4042.aux_sym_82 (h : AuxNs4042 κ x) (i) : x i ≠ 0 := by simpa using h _ (AuxNs781.mvpoly_eq_lem_164 (isHomogeneous_X κ i) (X_ne_zero i)).1
theorem AuxNs4042.smul (h : AuxNs4042 κ x) {c : Ω} (hc : c ≠ 0) : AuxNs4042 κ (c • x) := fun A a => by
  rw [aeval_eq_lem_68 a.2]; exact mul_ne_zero (pow_ne_zero _ hc) (h A a)
theorem aux_subset_lem_108 (h : x 0 ≠ 0) : aux_sym_138 x ⊆ aux_decl_224 κ {x 1 / x 0, x 2 / x 0} := by
  have m : ∀ i, x i / x 0 ∈ adjoin κ {x 1 / x 0, x 2 / x 0} := fun i => by
    fin_cases i
    · exact (div_self h).symm ▸ one_mem _
    · exact subset_adjoin _ _ (.inl rfl)
    · exact subset_adjoin _ _ (.inr rfl)
  rintro _ ⟨i, j, rfl⟩
  exact aux_lem_12645 (div_div_div_cancel_right₀ h (x i) (x j) ▸ div_mem (m i) (m j))
theorem AuxNs4042.aux_subset_lem_11 (h : AuxNs4042 κ x) (u : Ω) : ¬ aux_sym_138 x ⊆ aux_decl_224 κ {u} := fun c => by
  have ind : AlgebraicIndependent κ fun i : Fin 2 => x i.succ / x 0 := algebraicIndependent_iff.2 fun P e => by
    obtain ⟨G, g1, g2⟩ := mvpoly_aeval_eq_lem_129 (rename Fin.succ P) 0 le_rfl
    have aux_sym_6713 : G = 0 := by_contra fun n => h.smul (inv_ne_zero (h.aux_sym_82 0)) G (AuxNs781.mvpoly_eq_lem_164 g1 n).1 (by
      rw [g2 _ _ (inv_mul_cancel₀ (h.aux_sym_82 0)), aeval_rename, ← e]
      exact congrArg (aeval · P) (funext fun i => (div_eq_inv_mul _ _).symm))
    have := g2 _ (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) rfl
    rwa [aux_sym_6713, map_zero, aeval_rename, show (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) ∘ Fin.succ = X from rfl,
      aeval_X_left_apply, eq_comm] at this
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range
    (by rintro _ ⟨i, rfl⟩; exact c ⟨_, _, rfl⟩)).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [ind.injective.encard_range, Set.encard_singleton] at this
  simp at this
theorem aux_lem_3786 {Ω' σ : Type} [Field Ω'] (j : Ω →+* Ω') {A : MvPolynomial σ Ω} (h : AuxNs781 A) :
    AuxNs781 (MvPolynomial.map j A) ∧ (MvPolynomial.map j A).totalDegree = A.totalDegree :=
  AuxNs781.mvpoly_eq_lem_164 (h.2.map j) ((map_ne_zero_iff _ (map_injective j j.injective)).2 h.1)
abbrev aux_decl_78 (σ : Ω →ₐ[κ] Ω) : aux_sym_7951 Ω 2 →+* aux_sym_7951 Ω 2 := MvPolynomial.map (σ : Ω →+* Ω)
theorem eq_of_alg_hom_lem_134 (σ : Ω →ₐ[κ] Ω) (f : aux_sym_328 κ 2) (r : aux_sym_7951 Ω 2) : aux_decl_78 σ (up Ω f r) = up Ω f (aux_decl_78 σ r) := by
  simp only [up, map_bind₁, MvPolynomial.map_map, AlgHom.comp_algebraMap]
theorem prime_of_alg_hom_lem_2 {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : Prime q) : Prime (aux_decl_78 σ q) :=
  (MulEquiv.prime_iff (mapEquiv _ (RingEquiv.ofBijective (σ : Ω →+* Ω) hσ))).2 h
theorem of_alg_hom_lem_199 {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : auxDef_76 f b q) : auxDef_76 f b (aux_decl_78 σ q) :=
  ⟨prime_of_alg_hom_lem_2 hσ h.1, (aux_lem_3786 _ h.2.1).1, fun i => (h.2.2 i).elim fun r ⟨a, c, d⟩ =>
    ⟨_, (aux_lem_3786 _ a).1, (aux_lem_3786 _ a).2.trans_le c, eq_of_alg_hom_lem_134 σ _ r ▸ _root_.map_dvd (aux_decl_78 σ) d⟩⟩
theorem aux_eq_lem_10600 (h : Associated q q') (α β) : q'.coeff α / q'.coeff β = q.coeff α / q.coeff β := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [e, mul_comm, coeff_C_mul, coeff_C_mul, mul_div_mul_left _ _ hc.ne_zero]
theorem ne_zero_of_alg_hom_lem_5 (σ : Ω →ₐ[κ] Ω) (h0 : q ≠ 0) (h : ∀ c ∈ aux_decl_138 q, σ c = c) : ∃ c, c ≠ 0 ∧ aux_decl_78 σ q = C c * q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h0
  have n := (_root_.map_ne_zero σ).2 hβ
  refine ⟨σ (q.coeff β) / q.coeff β, div_ne_zero n hβ, MvPolynomial.ext _ _ fun α => ?_⟩
  have := h _ ⟨α, β, rfl⟩
  rw [map_div₀, div_eq_iff n] at this
  rw [coeff_map, coeff_C_mul]
  exact this.trans (by ring)
variable (κ) in
def aux_sym_7622 (s : Set Ω) (A : aux_sym_7951 Ω 2) : Prop := ∀ σ : Ω →ₐ[κ] Ω, (∀ a ∈ s, σ a = a) → ∃ c, c ≠ 0 ∧ aux_decl_78 σ A = C c * A
theorem aux_lem_10481 {s : Set Ω} (h0 : q ≠ 0) (h : aux_decl_138 q ⊆ s) : aux_sym_7622 κ s q := fun σ e => ne_zero_of_alg_hom_lem_5 σ h0 fun c hc => e c (h hc)
theorem eval_eq_of_alg_hom_lem (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → Ω) (q : aux_sym_7951 Ω 2) : eval (σ ∘ y) (aux_decl_78 σ q) = σ (eval y q) :=
  (map_eval (σ : Ω →+* Ω) y q).symm

variable [IsAlgClosed κ]
variable (Ω) in
def aux_sym_10091 {N : ℕ} (f : aux_sym_328 κ N) : aux_sym_328 Ω N where
  F i := MvPolynomial.map (algebraMap κ Ω) (f.F i)
  d := f.d
  d_pos := f.d_pos
  hom i := (f.hom i).map (algebraMap κ Ω)
  aux_sym_8135 y h := by_contra fun c => f.aux_ne_zero_lem_715 c (funext fun i => by rw [aux_sym_328.aux_sym_387, aeval_def, ← eval_map, h, Pi.zero_apply])
theorem aux_eq_lem_6475 (f : aux_sym_328 κ 2) (y : Fin 3 → Ω) : (aux_sym_10091 Ω f).aux_sym_387 y = f.aux_sym_387 y := funext fun i => aeval_map_algebraMap Ω y (f.F i)
theorem mvpoly_alg_hom_eq_lem_35 (f : aux_sym_328 κ 2) : (aux_sym_10091 Ω f).aux_sym_211 = MvPolynomial.map (algebraMap κ Ω) f.aux_sym_211 := by
  rw [aux_sym_328.aux_sym_211, aux_sym_328.aux_sym_211, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem aux_eq_lem_1156 (f : aux_sym_328 κ 2) (y : Fin 3 → Ω) (r : aux_sym_7951 Ω 2) : eval y (up Ω f r) = eval (f.aux_sym_387 y) r :=
  ((aux_sym_10091 Ω f).aeval_eq_lem_87 y r).trans (by rw [aux_eq_lem_6475]; rfl)
theorem aux_eq_lem_13959 (f g : aux_sym_328 κ 2) (r : aux_sym_7951 Ω 2) : up Ω (f.auxDef_36 g) r = up Ω f (up Ω g r) :=
  (congrArg (bind₁ · r) (funext fun _ => map_bind₁ _ _ _)).trans ((aux_sym_10091 Ω f).aux_eq_lem_10283 (aux_sym_10091 Ω g) r)
omit [IsAlgClosed κ] in
theorem aux_lem_32589 (f : aux_sym_328 κ 2) (r : aux_sym_7951 Ω 2) : up Ω (f.pow 0) r = r := by simp [up, aux_sym_328.pow, aux_sym_328.aux_sym_62]
theorem AuxNs4042.aux_sym_387 (h : AuxNs4042 κ x) (f : aux_sym_328 κ 2) : AuxNs4042 κ (f.aux_sym_387 x) := fun A a => f.aeval_eq_lem_87 x A ▸ h _ (f.mvpoly_eq_lem_14 a).1
theorem AuxNs4042.aux_lem_14118 (h : AuxNs4042 κ (f.aux_sym_387 x)) : AuxNs4042 κ x := fun A a e => by
  obtain ⟨U, u, V, d⟩ := f.aux_lem_240 a
  exact h U u (by rw [← f.aeval_eq_lem_87, d, map_mul, e, zero_mul])
variable [CharZero κ]
theorem AuxNs4042.aux_sym_211 (h : AuxNs4042 κ x) (f : aux_sym_328 κ 2) : eval x (aux_sym_10091 Ω f).aux_sym_211 ≠ 0 := by
  rw [mvpoly_alg_hom_eq_lem_35, eval_map]
  exact h _ (AuxNs781.mvpoly_eq_lem_164 f.aux_lem_28674 f.aux_sym_3190).1
variable [IsAlgClosed Ω]
omit [IsAlgClosed κ] in
theorem aux_sym_1126 (s : Set Ω) (h : AuxNs781 q) (hA : AuxNs781 A) (c : IsRelPrime q A) (hs : aux_sym_7622 κ s q) (hs' : aux_sym_7622 κ s A)
    (e : eval y q = 0) (e' : eval y A = 0) : aux_sym_138 y ⊆ aux_decl_224 κ s := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  rintro _ ⟨i, j, rfl⟩
  by_cases n : y j = 0
  · exact aux_lem_12645 (by rw [n, div_zero]; exact zero_mem _)
  refine aux_sym_6566.2 (of_alg_hom_lem_146 (((aux_eq_zero_lem_2169 h hA c j).image (· i)).subset ?_))
  rintro _ ⟨σ, rfl⟩
  have k : ∀ G : aux_sym_7951 Ω 2, AuxNs781 G → aux_sym_7622 κ s G → eval y G = 0 →
      eval ((σ.restrictScalars κ).toAlgHom ∘ ((y j)⁻¹ • y)) G = 0 := fun G g a e => by
    obtain ⟨c, c0, d⟩ := a (σ.restrictScalars κ).toAlgHom fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
    have := eval_eq_of_alg_hom_lem (σ.restrictScalars κ).toAlgHom ((y j)⁻¹ • y) G
    rw [d, map_mul, eval_C, show eval ((y j)⁻¹ • y) G = 0 from (aeval_eq_lem_68 g.2 _ _).trans (mul_eq_zero_of_right _ e),
      map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left c0
  exact ⟨_, ⟨by simp [n], k q h hs e, k A hA hs' e'⟩,
    by simp [div_eq_inv_mul]⟩

theorem aux_sym_2025 (d2 : 2 ≤ f.d) (b : ℕ) (h : AuxNs4042 κ x) : ∃ G : aux_sym_7951 Ω 2, G ≠ 0 ∧ ∀ q, auxDef_76 f b q → eval x q = 0 → q ∣ G := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨g, hg⟩ : ∃ g, g = f.pow (b * b * b) := ⟨_, rfl⟩
  have fin : {z : Fin 3 → Ω | g.aux_sym_387 z = g.aux_sym_387 x}.Finite := by
    choose p p1 p2 using fun i => g.aux_lem_32796 (X i)
    refine (Set.Finite.pi' fun i => ((p i).map (aeval (g.aux_sym_387 x)).toRingHom).roots.finite_toSet).subset fun z hz i =>
      (Polynomial.mem_roots ((p1 i).map _).ne_zero).2 ?_
    have := congrArg (aeval z).toRingHom (p2 i)
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← hz, ← this]
    congr 1
    · exact RingHom.ext fun A => (g.aeval_eq_lem_87 z A).symm
    · exact (aeval_X _ _).symm
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3 → Ω), ∀ z, z ∈ S ↔ ∃ w, g.aux_sym_387 w = g.aux_sym_387 x ∧ (w 0)⁻¹ • w = z :=
    ⟨(fin.image _).toFinset, fun z => Set.Finite.mem_toFinset _⟩
  have aux_sym_6909 : ∀ w, g.aux_sym_387 w = g.aux_sym_387 x → AuxNs4042 κ w := fun w e => .aux_lem_14118 (f := g) (e ▸ h.aux_sym_387 g)
  have key : ∀ q, auxDef_76 f b q → eval x q = 0 → ∀ q', auxDef_76 f b q' → (∀ z ∈ S, eval z q = 0 → eval z q' = 0) → q ∣ q' := by
    intro q m e q' m' sub
    have dg : ∀ q : aux_sym_7951 Ω 2, auxDef_76 f b q → q.totalDegree ≤ b := fun q m => (m.2.2 0).elim fun r ⟨a, c, d⟩ =>
      (totalDegree_le_of_dvd_of_isDomain (aux_lem_32589 f r ▸ d) a.1).trans c
    obtain ⟨P', a'⟩ := C.aux_sym_9066 m.2.1 m.1
    obtain ⟨r, r1, r2, aux_sym_1252⟩ := m.2.2 (b * b * b)
    obtain ⟨H, h1, h2, h3⟩ := aux_lem_9106 ((aux_sym_10091 Ω g).aux_sym_387 P'.y) r r1.1 (((aux_sym_10091 Ω g).aeval_eq_lem_87 _ _).symm.trans
      ((P'.aux_iff_lem_739 ((aux_sym_10091 Ω g).aux_lem_10327 r1.2)).2 (a'.dvd.trans (hg ▸ aux_sym_1252))))
    obtain ⟨P, a⟩ := C.aux_sym_9066 (r1.aux_sym_339 h2) h1
    obtain ⟨o⟩ := C.aux_lem_6010 (aux_sym_10091 Ω g) (P' := P') (P := P) (((P'.aux_iff_lem_739 ((aux_sym_10091 Ω g).aux_lem_10327
      (r1.aux_sym_339 h2).2)).1 (((aux_sym_10091 Ω g).aeval_eq_lem_87 _ _).trans h3)).trans (_root_.map_dvd _ a.symm.dvd))
    have z0 : ∀ {G G' : aux_sym_7951 Ω 2} {z}, G ∣ G' → eval z G = 0 → eval z G' = 0 := fun d e =>
      zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval _) d)
    obtain ⟨v, aux_sym_6589⟩ := P'.aux_lem_24376 (fun c => h.aux_sym_82 0 (congrFun c 0)) (z0 a'.symm.dvd e)
    have le := o.aux_sym_5565 (aux_sym_81 o.φ v) (S.filter fun z => eval z q = 0) fun w hw => by
      obtain ⟨z, hz⟩ := w.aux_lem_30106 P'.aux_ne_zero_lem_382
      obtain ⟨c, hc⟩ := (hw ▸ o.aux_decl_415 hz).aux_lem_392 (o.aux_decl_415 aux_sym_6589)
      obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c g.d_pos
      rw [aux_eq_lem_6475, aux_eq_lem_6475, ← g.aux_eq_lem_140] at hc
      have p := aux_sym_6909 _ hc.symm
      have n := inv_ne_zero (p.aux_sym_82 0)
      have ce : w.AuxNs4442 P'.y (((t • z) 0)⁻¹ • t • z) := by
        obtain ⟨-, c, hc⟩ := hz
        refine ⟨fun e => (p.smul n).aux_sym_82 0 (congrFun e 0), (((t • z) 0)⁻¹ * t) • c, fun i => ?_⟩
        convert (hc i).smul (((t • z) 0)⁻¹ * t) using 1
        simp [Algebra.smul_def, mul_sub, mul_assoc]
      refine ⟨_, Finset.mem_filter.2 ⟨(hS _).2 ⟨_, hc.symm, rfl⟩, (ce.aux_iff_lem_1017 m.2.1.2).1 ((aux_sym_9762.aux_iff_lem_1017 m.2.1.2).2 ?_)⟩, ce,
        (p.smul n).aux_sym_211 g⟩
      rw [(P'.aux_iff_lem_739 m.2.1.2).2 a'.dvd]
      exact w.aux_sym_9741 _
    have e1 := o.aux_sym_10668
    have e2 : P.e ≤ b := (totalDegree_le_of_dvd_of_isDomain (a.dvd.trans h2) r1.1).trans r2
    have aux_sym_7858 : P'.e ≤ b := (totalDegree_le_of_dvd_of_isDomain a'.dvd m.1.ne_zero).trans (dg q m)
    have aux_sym_755 : b * b * b < (aux_sym_10091 Ω g).d := by rw [hg]; exact (Nat.lt_pow_self d2).trans_eq (f.aux_eq_lem_5288 _).symm
    have one : ∀ z : S.filter fun z => eval z q = 0, z.1 0 = 1 := fun z => by
      obtain ⟨w, a, c⟩ := (hS _).1 (Finset.mem_filter.1 z.2).1
      exact c ▸ inv_mul_cancel₀ ((aux_sym_6909 w a).aux_sym_82 0)
    refine a'.symm.dvd.trans (P'.of_finset_card_lem_2 m'.2.1.2 Finset.univ (fun z : S.filter fun z => eval z q = 0 => z.1) ?_
      (fun z c => one_ne_zero ((one z).symm.trans (congrFun c 0))) (fun i j n c e => n (Subtype.ext ?_))
      (fun z _ => z0 a'.symm.dvd (Finset.mem_filter.1 z.2).2) fun z _ => (Finset.mem_filter.1 z.2).elim (sub _))
    · rw [Finset.card_univ, Fintype.card_coe]
      refine (Nat.mul_le_mul (dg q' m') aux_sym_7858).trans_lt (lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (a := b) ?_) le)
      exact aux_sym_755.trans_le ((Nat.le_mul_of_pos_right _ P'.aux_sym_1729).trans (e1.ge.trans (Nat.mul_le_mul_left _ e2)))
    · rw [e, show c = 1 by simpa [one] using (congrFun e 0).symm, one_smul]
  have ch : ∀ Z : Finset (Fin 3 → Ω), ∃ G : aux_sym_7951 Ω 2, G ≠ 0 ∧ ∀ q, auxDef_76 f b q → eval x q = 0 →
      (S.filter fun z => eval z q = 0) = Z → q ∣ G := fun Z => by
    by_cases e : ∃ q', auxDef_76 f b q' ∧ (S.filter fun z => eval z q' = 0) = Z
    · obtain ⟨q', m', e⟩ := e
      exact ⟨q', m'.1.ne_zero, fun q m a c => key q m a q' m' fun z hz d =>
        (Finset.mem_filter.1 ((c.trans e.symm).subset (Finset.mem_filter.2 ⟨hz, d⟩))).2⟩
    · exact ⟨1, one_ne_zero, fun q m _ c => absurd ⟨q, m, c⟩ e⟩
  choose G g1 g2 using ch
  exact ⟨∏ Z ∈ S.powerset, G Z, Finset.prod_ne_zero_iff.2 fun Z _ => g1 Z, fun q m a => (g2 _ q m a rfl).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powerset.2 (Finset.filter_subset _ _)))⟩

theorem aux_lem_11051 : auxDef_8510 := fun _ _ _ _ _ _ _ _ _ d b _ h => aux_sym_2025 d b (.aux_lem_22866 h)

end
end aux_sym_10004.W
