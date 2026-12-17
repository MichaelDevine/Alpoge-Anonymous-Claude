module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open MvPolynomial

section AuxNs6858

variable {σ τ : Type}

private theorem aux_sym_10023 {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) {f : σ → τ}
    (hf : Function.Injective f) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem aux_sym_10705 {g g' : ℕ} {K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x :=
  let ⟨H, aux_sym_8036, hb, hz⟩ := h
  ⟨H, aux_sym_8036, aux_sym_6714 hb hg, hz⟩

private theorem aux_lem_27872 {g : ℕ} {K : Type} [CommRing K] {y : τ → K} {f : σ → τ}
    (hf : Function.Injective f) {x : K} (h : aux_sym_9536 g (y ∘ f) x) : aux_sym_9536 g y x := by
  obtain ⟨H, aux_sym_8036, hb, hz⟩ := h
  refine ⟨rename (Option.map f) H, ?_, aux_sym_10023 hb (Option.map_injective hf), ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective _ (Option.map_injective hf))).mpr aux_sym_8036
  · have : (fun o : Option τ ↦ o.elim x y) ∘ Option.map f = fun o ↦ o.elim x (y ∘ f) := by
      funext o
      cases o <;> rfl
    rw [aeval_rename, this]
    exact hz

private theorem aux_lem_8304 {g : ℕ} {K : Type} [Field K] [CharZero K]
    {z : τ → K} (h : aux_sym_6190 g z) : ¬ AlgebraicIndependent ℚ z := by
  obtain ⟨H, aux_sym_8036, -, hz⟩ := h
  intro hi
  apply aux_sym_8036
  apply map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ))
  rw [map_zero]
  apply hi
  rw [aeval_map_algebraMap, hz, map_zero]

private theorem aux_sym_6781 {g : ℕ} {K : Type} [Field K] [CharZero K] {y : τ → K}
    {x : K} (hy : AlgebraicIndependent ℚ y) (h : aux_sym_9536 g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hx
  exact aux_lem_8304 h (AlgebraicIndependent.option_iff.mpr ⟨hy, hx⟩)

end AuxNs6858

section AuxNs6835

variable {K : Type} [Field K] [CharZero K]

private def aux_sym_10108 {M : IntermediateField ℚ K} {E : Type} [Field E] [Algebra E K]
    (L : IntermediateField E K) (h : ∀ a ∈ M, a ∈ L) : M →+* L where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [CharZero K] in
private theorem aux_sym_9668 {A B : Type} [Field A] [Field B] [Algebra A K] [Algebra B K]
    (f : A →+* B) (hf : ∀ a, algebraMap B K (f a) = algebraMap A K a) {x : K}
    (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  let := f.toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq fun a ↦ (hf a).symm
  exact hx.tower_top B

omit [CharZero K] in
private theorem of_ring_hom_alg_hom_lem_39 {A B : Type} [Field A] [Field B] [Algebra A K]
    [Algebra B K] (f : A →+* B) (hf : ∀ a, algebraMap B K (f a) = algebraMap A K a)
    (halg : ∀ b : B, IsAlgebraic A (algebraMap B K b)) {ι : Type} {x : ι → K}
    (hx : AlgebraicIndependent A x) : AlgebraicIndependent B x := by
  let := f.toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq fun a ↦ (hf a).symm
  have : Algebra.IsAlgebraic A B := ⟨fun b ↦
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A B K) (algebraMap B K).injective).mp
      (halg b)⟩
  exact hx.extendScalars B

private theorem aux_sym_2550 {M : IntermediateField ℚ K} {s : Set K}
    (hs : ∀ a ∈ s, IsAlgebraic M a) {a : K} (ha : a ∈ IntermediateField.adjoin ℚ s) :
    IsAlgebraic M a := by
  have : IntermediateField.adjoin ℚ s ≤ (algebraicClosure M K).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun b hb ↦ mem_algebraicClosure_iff.mpr (hs b hb)
  exact mem_algebraicClosure_iff.mp (this ha)

private theorem aux_lem_9076 {α γ ι : Type} {a : α → K} {c : γ → K}
    {t : ι → K} (hind : AlgebraicIndependent ℚ (Sum.elim a t)) (ha : ∀ i, a i ∈ gen c)
    (hc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (c j))
    (hK : ∀ z : K, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim a t))) z) :
    IsTranscendenceBasis (gen c) t := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← IntermediateField.isAlgebraic_adjoin_iff_top]
  constructor
  · have hswap : Sum.elim a t ∘ Sum.swap = Sum.elim t a := by
      funext i
      cases i <;> rfl
    have h₁ := (AlgebraicIndependent.sumElim_iff.mp
      (hswap ▸ hind.comp _ (Function.LeftInverse.injective Sum.swap_swap))).2
    refine of_ring_hom_alg_hom_lem_39
      (aux_sym_10108 (M := IntermediateField.adjoin ℚ (Set.range a)) (gen c) fun z hz ↦ ?_)
      (fun _ ↦ rfl)
      (fun b ↦ aux_sym_2550 ?_ b.2)
      (IntermediateField.algebraicIndependent_adjoin_iff.mpr h₁)
    · exact (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ha i) :
        IntermediateField.adjoin ℚ (Set.range a) ≤ gen c) hz
    · rintro _ ⟨j, rfl⟩
      exact hc j
  · refine ⟨fun z ↦ aux_sym_9668 (aux_sym_10108
      (M := IntermediateField.adjoin ℚ (Set.range (Sum.elim a t)))
      (IntermediateField.adjoin (gen c) (Set.range t)) fun b hb ↦ ?_) (fun _ ↦ rfl) (hK z)⟩
    refine (IntermediateField.adjoin_le_iff.mpr ?_ :
      IntermediateField.adjoin ℚ (Set.range (Sum.elim a t)) ≤
        (IntermediateField.adjoin (gen c) (Set.range t)).restrictScalars ℚ) hb
    rintro _ ⟨i | i, rfl⟩
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact (IntermediateField.adjoin (gen c) (Set.range t)).algebraMap_mem ⟨a i, ha i⟩
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin (gen c) (Set.range t) ⟨i, rfl⟩

end AuxNs6835

section Jacobian

variable {F : Type} [Field F]

private theorem mvpoly_sum_eq_lem_22 {α β : Type} [Fintype α] [Fintype β] (f : α → β) (w v : β → F)
    (P : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f P)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, rename_X, pderiv_mul, pderiv_X, map_add, aeval_X, aeval_rename, mul_add,
      Finset.sum_add_distrib, Pi.single_apply, apply_ite (aeval _), map_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Function.comp_apply]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hp]

private theorem aeval_of_mvpoly_lem_41 {γ σ : Type} (c : γ → F) (t : σ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j ↦ C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p b hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases b <;> simp

private theorem mvpoly_aeval_lem_16 {γ σ : Type} (c : γ → F) (t : σ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) (l : σ) :
    aeval t (pderiv l (aeval (Sum.elim (fun j ↦ C (c j)) X) P : MvPolynomial σ F)) =
      aeval (Sum.elim c t) (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p b hp =>
    cases b <;>
    · simp only [map_mul, map_add, aeval_X, Sum.elim_inl, Sum.elim_inr, pderiv_mul, pderiv_C,
        pderiv_X, Pi.single_apply, mul_zero, add_zero, hp, aeval_of_mvpoly_lem_41, Sum.inr.injEq,
        reduceCtorEq, ite_false]
      try split_ifs
      all_goals simp

end Jacobian

section Joined

variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

private def mvpolyDef_31 (S : AuxNs343 σ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) :
    S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ :=
  Sum.elim (fun j ↦ rename Sum.inl (S.H j))
    (Sum.elim (fun i ↦ rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (S.R i))
      fun k ↦ rename Sum.inr (ρ k))

private def aux_sym_7483 (S : AuxNs343 σ) : Finset (S.γ ⊕ (σ ⊕ ν)) := S.U.disjSum (S.T.disjSum ∅)

private def auxDef_11058 (S : AuxNs343 σ) : S.U ⊕ S.T ≃ aux_sym_7483 (ν := ν) S where
  toFun := Sum.elim (fun j ↦ ⟨.inl j, by simp [aux_sym_7483]⟩)
    fun i ↦ ⟨.inr (.inl i), by simp [aux_sym_7483]⟩
  invFun
    | ⟨.inl j, h⟩ => .inl ⟨j, by simpa [aux_sym_7483] using h⟩
    | ⟨.inr (.inl i), h⟩ => .inr ⟨i, by simpa [aux_sym_7483] using h⟩
    | ⟨.inr (.inr _), h⟩ => absurd h (by simp [aux_sym_7483])
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _ | _, h⟩ <;> first | rfl | simp [aux_sym_7483] at h

private theorem of_mvpoly_lem_187 {F : Type} [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ}
    {S : AuxNs343 σ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {c : S.γ → F} (hx : AuxNs332 ρ x v)
    (hS : S.aux_sym_6738 c (x ∘ .inl)) : mvpolyFinsetAevalDef_14 (aux_sym_7483 S) (mvpolyDef_31 S ρ) (Sum.elim c x) := by
  obtain ⟨⟨hH, h_step_7637⟩, hR, h_step_46201⟩ := hS
  have hf : Sum.elim c x ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) = Sum.elim c (x ∘ .inl) := by
    funext b
    cases b <;> rfl
  refine ⟨?_, fun u hu aux_sym_5181 ↦ ?_⟩
  · rintro (j | i | k) hi
    · rw [mvpolyDef_31, Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact hH j (by simpa [aux_sym_7483] using hi)
    · rw [mvpolyDef_31, Sum.elim_inr, Sum.elim_inl, aeval_rename, hf, ← aeval_of_mvpoly_lem_41]
      exact hR i (by simpa [aux_sym_7483] using hi)
    · rw [mvpolyDef_31, Sum.elim_inr, Sum.elim_inr, aeval_rename, Sum.elim_comp_inr]
      exact hx.1 k
  have hc : u ∘ Sum.inl = 0 := by
    refine h_step_7637 _ (fun l hl ↦ hu _ (by simpa [aux_sym_7483] using hl)) fun j hj ↦ ?_
    have := aux_sym_5181 (.inl j) (by simpa [aux_sym_7483] using hj)
    rwa [mvpolyDef_31, Sum.elim_inl, mvpoly_sum_eq_lem_22, Sum.elim_comp_inl] at this
  have hs : u ∘ Sum.inr ∘ Sum.inl = 0 := by
    refine h_step_46201 _ (fun l hl ↦ hu _ (by simpa [aux_sym_7483] using hl)) fun i hi ↦ ?_
    have := aux_sym_5181 (.inr (.inl i)) (by simpa [aux_sym_7483] using hi)
    rw [mvpolyDef_31, Sum.elim_inr, Sum.elim_inl, mvpoly_sum_eq_lem_22, hf,
      Fintype.sum_sum_type] at this
    have hc' : ∀ a, u (.inl a) = 0 := fun a ↦ congrFun hc a
    simpa [mvpoly_aeval_lem_16, hc'] using this
  have hn : u ∘ Sum.inr ∘ Sum.inr = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hx.2.1 (funext fun k ↦ ?_)
    have := aux_sym_5181 (.inr (.inr k)) (by simp [aux_sym_7483])
    rw [mvpolyDef_31, Sum.elim_inr, Sum.elim_inr, mvpoly_sum_eq_lem_22, Sum.elim_comp_inr,
      Fintype.sum_sum_type] at this
    have hs' : ∀ i, u (.inr (.inl i)) = 0 := fun i ↦ congrFun hs i
    simpa [Matrix.mulVec, dotProduct, hs', mul_comm] using this
  funext l
  rcases l with j | i | k
  exacts [congrFun hc j, congrFun hs i, congrFun hn k]

end Joined

private theorem aux_le_lem_1032 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (2 * g) ≤ G' g ∧ 5 * g ≤ G' g := by
  obtain ⟨⟨hmono, aux_sym_5406⟩, aux_sym_6565⟩ := h
  have hsq : ∀ b, 5 * b + 1 ≤ G b := fun b ↦ by
    have h₁ : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₂ : 5 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith [Nat.le_mul_self b]
    exact h₂.trans (h₁.trans (aux_sym_5406 b))
  have h_step_25556 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun b ↦ (by linarith [hsq b] : b ≤ G b).trans (ih (G b))
  have h₁ : G (G g) ≤ G' g := (h_step_25556 97 (G (G g))).trans (aux_sym_6565 g)
  have h₂ : G g ≤ G (G g) := hmono (by linarith [hsq g])
  exact ⟨(hmono (by linarith [hsq g])).trans h₁, by linarith [hsq g]⟩

theorem aux_lem_13489 : AuxNs6691 := by
  intro h_step_13557 h_step_51950 h_step_17875 G G' hGG' hL g σ ν F _ _ _ _ _ _ ρ S x v c hcard hρ hS hx h_step_31185
  have h_step_31211 : AuxNs32.AuxNs454 G := hL.2.2.2.2.2.2.2.2.2.1
  obtain ⟨aux_sym_7917, h_step_17517⟩ := aux_le_lem_1032 hGG' g
  have h₀ := of_mvpoly_lem_187 hx h_step_31185
  obtain ⟨K, _, _, w, htop, aux_sym_2720, aux_sym_6647, hind⟩ := h_step_51950 _ F _ _ _ h₀
  have hw := h_step_17875 _ K F _ _ w _ aux_sym_2720 aux_sym_6647 h₀
  have h_step_32231 : AuxNs3351 (w ∘ Sum.inl) c := fun f hf ↦ by
    have := aux_sym_2720 (rename Sum.inl f) (by rwa [aeval_rename])
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have hwc : mvpolyFinsetAevalDef_14 S.U S.H (w ∘ Sum.inl) := h_step_17875 _ K F _ _ _ _ h_step_32231 (fun j hj ↦ by
    have := aux_sym_6647 (.inl j) (by simpa [aux_sym_7483] using hj)
    rwa [mvpolyDef_31, Sum.elim_inl, aeval_rename] at this) h_step_31185.1
  set y := S.aux_decl_202 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)
  have hfy : (fun t : aux_sym_7483 (ν := ν) S ↦ w t) ∘ auxDef_11058 S = y := by
    funext i
    cases i <;> rfl
  have hy : AlgebraicIndependent ℚ y := hfy ▸ hind.comp _ (auxDef_11058 (ν := ν) S).injective
  have hsize : ∀ l, aux_sym_9536 (G' g) y (w l) := fun l ↦ by
    have h_step_10088 : Fintype.card (S.γ ⊕ (σ ⊕ ν)) ≤ 2 * g := by
      rw [Fintype.card_sum]
      have := hS.1
      omega
    have hb : ∀ i ∉ aux_sym_7483 (ν := ν) S, aux_sym_388 (2 * g) (mvpolyDef_31 S ρ i) := by
      rintro (j | i | k) -
      · exact aux_sym_6714 (aux_sym_10023 (hS.2.1 j) Sum.inl_injective) (by omega)
      · exact aux_sym_6714 (aux_sym_10023 (hS.2.2 i) (Sum.inl_injective.sumElim
          (Sum.inr_injective.comp Sum.inl_injective) fun _ _ ↦ Sum.inl_ne_inr)) (by omega)
      · exact aux_sym_6714 (aux_sym_10023 (hρ k) Sum.inr_injective) (by omega)
    have h := h_step_31211 (2 * g) _ K _ _ w h_step_10088 hb hw l
    have hsymm : y ∘ (auxDef_11058 (ν := ν) S).symm = fun t : aux_sym_7483 (ν := ν) S ↦ w t := by
      rw [← hfy, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rw [← hsymm] at h
    exact aux_sym_10705 (aux_lem_27872 (auxDef_11058 (ν := ν) S).symm.injective h) aux_sym_7917
  have hbasis : IsTranscendenceBasis (gen (w ∘ Sum.inl))
      fun i : S.T ↦ ((w ∘ Sum.inr) ∘ Sum.inl) i := by
    refine aux_lem_9076 (a := fun j : S.U ↦ (w ∘ Sum.inl) j) hy
      (fun i ↦ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩) (fun j ↦ ?_) fun z ↦ ?_
    · have hyU : AlgebraicIndependent ℚ (y ∘ Sum.inl) := hy.comp Sum.inl Sum.inl_injective
      exact aux_sym_6781 hyU (h_step_31211 g S.γ K S.U S.H _ hS.1 (fun j _ ↦ hS.2.1 j) hwc j)
    · refine aux_sym_2550 (s := Set.range w) ?_
        (show z ∈ gen w from htop ▸ IntermediateField.mem_top)
      rintro _ ⟨l, rfl⟩
      exact aux_sym_6781 hy (hsize l)
  replace hbasis := (isTranscendenceBasis_equiv S.T.equivFin.symm).mpr hbasis
  obtain ⟨D, h_step_20501, h_step_35907⟩ := h_step_13557 K _ _ _ hbasis
  have hfg : (⊤ : IntermediateField (gen (w ∘ Sum.inl)) K).FG := by
    refine ⟨(Set.finite_range w).toFinset, eq_top_iff.mpr fun z _ ↦ ?_⟩
    have hz : z ∈ gen w := htop ▸ IntermediateField.mem_top
    rw [Set.Finite.coe_toFinset]
    refine (IntermediateField.adjoin_le_iff.mpr fun b hb ↦ ?_ :
      gen w ≤ (IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w)).restrictScalars ℚ) hz
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ hb
  let X : AuxStruct16 :=
    { K := K
      κ := gen (w ∘ Sum.inl)
      fld_2344 := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
      fg := hfg
      s := S.T.card
      T := _
      basis := hbasis
      D := D
      vertical := h_step_20501
      dual := h_step_35907 }
  refine ⟨X, w ∘ Sum.inl, w ∘ Sum.inr, S.T.equivFin.symm, fun _ ↦ rfl,
    ⟨hy, rfl, ?_, ?_, fun j ↦ hsize _, fun l ↦ hsize _, fun i ↦ hsize _⟩, ?_, fun i ↦ ?_⟩
  · rw [Sum.elim_comp_inl_inr]
    exact htop
  · have h₁ := S.U.card_le_univ
    have h₂ := S.T.card_le_univ
    have h₃ := hS.1
    rw [Fintype.card_sum] at hcard
    change Fintype.card (S.U ⊕ S.T) + Fintype.card S.γ + Fintype.card (σ ⊕ ν) + S.T.card ≤ G' g
    simp only [Fintype.card_sum, Fintype.card_coe]
    omega
  · rw [Sum.elim_comp_inl_inr]
    exact aux_sym_2720
  · have := aux_sym_6647 (.inr (.inr i)) (by simp [aux_sym_7483])
    rwa [mvpolyDef_31, Sum.elim_inr, Sum.elim_inr, aeval_rename] at this

end aux_sym_5167.V.aux_sym_7037.Field
