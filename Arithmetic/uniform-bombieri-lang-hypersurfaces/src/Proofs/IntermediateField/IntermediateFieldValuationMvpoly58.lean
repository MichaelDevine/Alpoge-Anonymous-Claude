import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep3
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly31
set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2661.S
open MvPolynomial Set IntermediateField GT aux_sym_9017
open aux_sym_10583 (aux_sym_9734)
variable {k F L K σ ρ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [Algebra k K] [IsScalarTower k F L] {j : K →ₐ[k] L} {O : ValuationSubring L}
omit [Algebra k F] [IsScalarTower k F L] in
theorem of_lin_indep_alg_hom_lem_5 (G : ∀ (ι : Type) [Fintype ι] (a : ι → F) (f : ι → K), LinearIndependent k f → O.valuation (∑ l, a l • j (f l)) = aux_sym_9734 O (algebraMap F L ∘ a)) (m : ∀ a, j a ∈ O)
    {x : σ → K} (aux_sym_5436 : AlgebraicIndependent k x) {y : σ → L} (h : ∀ s, O.valuation (y s - j (x s)) < 1) : AlgebraicIndependent F y := algebraicIndependent_iff.2 fun P e => by_contra fun n => by
  have g := G P.support (fun α => P.coeff α) _ (((basisMonomials σ k).linearIndependent.map' (aeval x).toLinearMap (LinearMap.ker_eq_bot.2 aux_sym_5436)).comp Subtype.val Subtype.val_injective)
  obtain ⟨α, hα⟩ := support_nonempty.2 n
  have p : 0 < aux_sym_9734 O (algebraMap F L ∘ fun α : P.support => P.coeff α) :=
    (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 (mem_support_iff.1 hα)))).trans_le (aux_le_lem_10472 O (algebraMap F L ∘ fun α : P.support => P.coeff α) ⟨α, hα⟩)
  have e' : ∑ α : P.support, P.coeff α • aeval y (monomial α.1 (1 : k)) = 0 := by
    rw [Finset.sum_coe_sort P.support fun α => P.coeff α • aeval y (monomial α (1 : k)), ← e]
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, map_one, one_mul, Algebra.smul_def]
  rw [← Valuation.map_neg, ← zero_sub, ← e', ← Finset.sum_sub_distrib] at g
  refine (O.valuation.map_sum_lt p.ne' fun α _ => ?_).ne g
  rw [← smul_sub, Algebra.smul_def, map_mul]
  refine (mul_le_mul' (aux_le_lem_10472 O (algebraMap F L ∘ fun α : P.support => P.coeff α) α) le_rfl).trans_lt (mul_lt_of_lt_one_right p ?_)
  have := AuxStruct38.aux_sym_3679 (fun c => j.commutes c ▸ m _) (y := fun s => j (x s)) (fun s => m _) h (monomial α.1 1)
  rwa [← comp_aeval_apply] at this
theorem aux_sym_205 [Fintype ρ] (u : ∀ a ≠ 0, O.valuation (j a) = 1) (m : ∀ a, j a ∈ O) (β : ρ → K) {a b : ρ → k} {a' b' : ρ → F} (ha : ∀ l, O.valuation (algebraMap F L (a' l - algebraMap k F (a l))) < 1)
    (hb : ∀ l, O.valuation (algebraMap F L (b' l - algebraMap k F (b l))) < 1) (n : ∑ l, b l • β l ≠ 0) :
    O.valuation ((∑ l, a' l • j (β l)) / (∑ l, b' l • j (β l)) - j ((∑ l, a l • β l) / ∑ l, b l • β l)) < 1 := by
  have s : ∀ {c : ρ → k} {c' : ρ → F}, (∀ l, O.valuation (algebraMap F L (c' l - algebraMap k F (c l))) < 1) → O.valuation (∑ l, c' l • j (β l) - j (∑ l, c l • β l)) < 1 := fun {c _} h => by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine O.valuation.map_sum_lt one_ne_zero fun l _ => ?_
    rw [map_smul, ← algebraMap_smul F (c l), ← sub_smul, Algebra.smul_def]
    exact AuxStruct38.small (h l) (m _)
  have d := (O.valuation.map_eq_of_sub_lt ((s hb).trans_eq (u _ n).symm)).trans (u _ n)
  have d0 : ∑ l, b' l • j (β l) ≠ 0 := fun e => by simp [e] at d
  have := O.valuation.map_sub_lt (s ha) (AuxStruct38.small (s hb) (m ((∑ l, a l • β l) / ∑ l, b l • β l)))
  rwa [sub_mul, ← map_mul j, mul_div_cancel₀ _ n, sub_sub_sub_cancel_right, ← mul_div_cancel₀ (∑ l, a' l • j (β l)) d0, ← mul_sub, map_mul, d, one_mul] at this
theorem aux_exists_lem_236 (fg : AuxNs15 k K) {x : σ → K} (aux_sym_5436 : AlgebraicIndependent k x) : ∃ (κ : Type) (_ : Fintype κ) (z : κ → K), IsTranscendenceBasis k (Sum.elim x z) := by
  obtain ⟨s, hs⟩ := AuxStruct38.intermediate_field_lem_45 (Ω := adjoin k (range x)) fg
  obtain ⟨Y, hY⟩ := AuxStruct38.aux_decl_33 (k := adjoin k (range x)) (Subtype.val : s → K) (by rw [Subtype.range_coe_subtype]; exact hs)
  let x' : σ → adjoin k (range x) := fun i => ⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have g : adjoin k (range x') = ⊤ := AuxStruct38.gen x
  have a : AlgebraicIndependent k x' := .of_comp (adjoin k (range x)).val aux_sym_5436
  have b := a.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, g.ge mem_top⟩ : adjoin k (range x')))⟩
  have t := AuxStruct38.aux_decl_19 b hY
  rw [show algebraMap (adjoin k (range x)) K ∘ x' = x from _root_.funext fun _ => rfl] at t
  exact ⟨Y, Fintype.ofFinite Y, _, t⟩
theorem aux_lem_26704 (hk : ∀ c, algebraMap k L c ∈ O) {x : ρ → L} {i : σ} {y : σ → L} {i' : ρ} (d : ∀ P : MvPolynomial ρ k, P ≠ 0 → i' ∉ P.vars → O.valuation (aeval x P) = 1) (f : σ → ρ)
    (inj : f.Injective) (m : ∀ s, x (f s) ∈ O) (h : ∀ s, O.valuation (y s - x (f s)) < 1) {P : MvPolynomial σ k} (n : P ≠ 0) (q : i ∉ P.vars) (e : f i = i' := by rfl) :
    O.valuation (aeval y P) = 1 := by
  have b := d (rename f P) ((map_ne_zero_iff _ (rename_injective _ inj)).2 n) fun y => by
    obtain ⟨s, y, e'⟩ := mem_vars_rename _ _ y
    exact q (inj (e'.trans e.symm) ▸ y)
  rw [aeval_rename] at b
  exact (O.valuation.map_eq_of_sub_lt ((AuxStruct38.aux_sym_3679 hk (y := x ∘ f) m h P).trans_eq b.symm)).trans b
theorem of_option_lem_29 {v : Option σ → K} (top : adjoin k (range v) = ⊤) (a : AlgebraicIndependent k (v ∘ some)) (n : ¬ AlgebraicIndependent k v) : IsTranscendenceBasis k (v ∘ some) := by
  have e : (fun o : Option σ => o.elim (v none) (v ∘ some)) = v := _root_.funext fun o => by cases o <;> rfl
  have l : adjoin k (range v) ≤ (algebraicClosure (adjoin k (range (v ∘ some))) K).restrictScalars k := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
    cases o with
    | none => exact mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (not_not.1 fun q => n (e ▸ AlgebraicIndependent.option_iff.2 ⟨a, q⟩)))
    | some s => exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin k (range (v ∘ some)))))
  exact a.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun x => mem_algebraicClosure_iff.1 (l (top.ge mem_top))⟩)

theorem aux_lem_90 (aux_sym_3308 : auxDef_9282) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_5818 : auxDef_7142) (sub : auxDef_6731) (aux_sym_4565 : ringHomAlgHomDef_62) [CharZero k] [IsAlgClosed k] (fg : AuxNs15 k K) (fr : aux_sym_311 F j) {π R : Type} [Finite π] [Fintype σ] [Field R] [Algebra F R]
    [Algebra R L] [Algebra k R] [IsScalarTower F R L] [IsScalarTower k R L] [IsScalarTower k F R] {p : π → k} {η : π → F} (top : adjoin k (range η) = ⊤)
    (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0) {w : Option σ → K} {v : Option σ → R} (aux_sym_6888 : adjoin F (range v) = ⊤)
    (c : ∀ O : ValuationSubring L, (∀ a ≠ 0, O.valuation (j a) = 1) → (∀ a, j a ∈ O) → (∀ l, O.valuation (algebraMap F L (η l - algebraMap k F (p l))) < 1) →
      ∀ o, O.valuation (algebraMap R L (v o) - j (w o)) < 1)
    (aux_sym_5436 : AlgebraicIndependent k (w ∘ some)) (aux_sym_2268 : ¬ AlgebraicIndependent F v) (gt : auxDef_13048 k (adjoin k (range w))) : auxDef_13048 F R := by
  classical
  have N : ∀ O : ValuationSubring L, (∀ a ≠ 0, O.valuation (j a) = 1) → (∀ a, j a ∈ O) → (∀ o, O.valuation (algebraMap R L (v o) - j (w o)) < 1) →
      ∀ P : MvPolynomial (Option σ) k, O.valuation (algebraMap R L (aeval v P)) < 1 ↔ aeval w P = 0 := fun O u m h P => by
    have := AuxStruct38.aux_sym_3679 (fun c => j.commutes c ▸ m _) (x := algebraMap R L ∘ v) (y := fun s => j (w s)) (fun s => m _) h P
    rw [← comp_aeval_apply, aeval_algebraMap_apply] at this
    exact ⟨fun l => by_contra fun n => l.ne ((O.valuation.map_eq_of_sub_lt (this.trans_eq (u _ n).symm)).trans (u _ n)), fun e => by rwa [e, map_zero, sub_zero] at this⟩
  by_cases eq : ∀ i, η i = algebraMap k F (p i)
  · have t : ∀ a ≠ (0 : L), (⊤ : ValuationSubring L).valuation a = 1 := fun a n => AuxStruct38.aux_decl_215 n trivial trivial
    have u := fun a (n : a ≠ 0) => t (j a) ((map_ne_zero j).2 n)
    obtain ⟨i, hi⟩ := AuxStruct38.lift w v fun P => Iff.trans ⟨fun e => by simp [e], fun l => by_contra fun n => l.ne (t _ ((map_ne_zero _).2 n))⟩
      (N ⊤ u (fun _ => trivial) (c ⊤ u (fun _ => trivial) fun l => by simp [eq l]) P)
    exact sub k F R _ i gt (AuxStruct38.aux_lem_433 aux_sym_6888) ⟨fun a => isAlgebraic_algebraMap (⟨a, (aux_sym_6888.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 hi))) mem_top⟩ : adjoin F (range i))⟩
  obtain ⟨Z, aux_sym_5944⟩ := AuxStruct38.aux_decl_33 η top
  have := Fintype.ofFinite Z
  obtain ⟨A, a, aux_sym_5055, aux_sym_9440, a0, ia, hA⟩ := AuxStruct38.aux_decl_415 η p h0 (not_forall.1 eq)
  obtain ⟨h_step_47882, t₀, i, d₁, aux_sym_966, va⟩ := aux_sym_3308 k F (AuxStruct38.aux_lem_433 top) Z _ A a aux_sym_5944 aux_sym_5055 aux_sym_9440 a0 ia
  obtain ⟨t, d₀, un⟩ : ∃ t, aux_sym_2744 k h_step_47882 t i ∧ AuxNs2909 h_step_47882 (t i) := by
    obtain ⟨-, -, ⟨ϖ, u⟩, up, -⟩ := aux_sym_1466 k F (AuxStruct38.aux_lem_433 top) Z h_step_47882 t₀ i d₁
    exact ⟨_, up ϖ u, by rwa [Function.update_self]⟩
  obtain ⟨κ, _, z, aux_sym_3795⟩ := aux_exists_lem_236 fg aux_sym_5436
  obtain ⟨O, aux_sym_2833, d, -, G⟩ := aux_sym_5818 k F L K j fg (AuxStruct38.aux_lem_433 top) (fun _ a => (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K)).le (mem_algebraicClosure_iff.2 a)) fr Z _ h_step_47882 t i _ d₀ un aux_sym_3795
  have u : ∀ a ≠ 0, O.valuation (j a) = 1 := fun a n => by
    simpa [aux_sym_9734] using G Unit (fun _ => 1) (fun _ => a) (linearIndependent_unique_iff.2 n)
  have m : ∀ a, j a ∈ O := fun a => (eq_or_ne a 0).elim (fun e => by rw [e, map_zero]; exact O.zero_mem) fun n => (O.valuation_le_one_iff _).1 (u a n).le
  have cl := c O u m fun l => (AuxStruct38.aux_decl_23 _ O).lt_one_iff_lt_one.1 (aux_sym_2833 ▸ hA _ aux_sym_966 va l)
  have a1 : AlgebraicIndependent F (v ∘ some) := .of_comp (IsScalarTower.toAlgHom F R L) (of_lin_indep_alg_hom_lem_5 G m aux_sym_5436 (y := fun s => algebraMap R L (v (some s))) fun s => cl (some s) :)
  have a2 := of_option_lem_29 aux_sym_6888 a1 aux_sym_2268
  have h_step_15089 : ∀ s, algebraMap F L (t s) ∈ O := fun s => aux_sym_2833.ge ((aux_sym_1466 k F (AuxStruct38.aux_lem_433 top) Z _ t i d₀).2.1 s)
  have d' : aux_sym_2744 k (O.comap (algebraMap R L)) (Sum.elim (algebraMap F R ∘ t) (v ∘ some)) (.inl i) := by
    refine ⟨AuxStruct38.aux_decl_19 d₀.1 a2, (AuxStruct38.aux_decl_23 (algebraMap R L) O).lt_one_iff_lt_one.2 ?_, fun P n q => (AuxStruct38.aux_decl_23 (algebraMap R L) O).eq_one_iff_eq_one.2 ?_⟩
    · rw [Valuation.comap_apply, Sum.elim_inl, Function.comp_apply, ← IsScalarTower.algebraMap_apply]
      exact d.2.1
    rw [Valuation.comap_apply, ← aeval_algebraMap_apply]
    refine aux_lem_26704 (fun c => j.commutes c ▸ m _) d.2.2 (Sum.map id .inl) (Function.injective_id.sumMap Sum.inl_injective) ?_ ?_ n q
    · rintro (s | s)
      exacts [h_step_15089 s, m _]
    · rintro (s | s)
      · simp [← IsScalarTower.algebraMap_apply]
      · exact cl (some s)
  have hO : ∀ o, v o ∈ O.comap (algebraMap R L) := fun o => by
    simpa using O.add_mem _ _ ((O.valuation_le_one_iff _).1 (cl o).le) (m (w o))
  have aux_sym_10732 : AuxNs15 k R := AuxStruct38.intermediate_field_lem_43 (AuxStruct38.aux_lem_433 top) (AuxStruct38.aux_lem_433 aux_sym_6888)
  obtain ⟨aux_sym_8177, aux_sym_8300, -, -, -, aux_sym_4713⟩ := aux_sym_1466 k R aux_sym_10732 (Z ⊕ σ) _ _ _ d'
  obtain ⟨S, _, _, φ, aux_sym_6786, lo, hc, ev⟩ := AuxStruct38.aux_sym_81 (σ := Option σ) aux_sym_8177.2
  obtain ⟨aux_sym_5059, aux_sym_569⟩ := aux_sym_4713 S φ (fun o => φ ⟨_, aux_sym_8300 o.1⟩) aux_sym_6786 lo hc fun o => ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := AuxStruct38.lift w (fun o => φ ⟨v o, hO o⟩) fun P => (ev v hO P).trans ((AuxStruct38.aux_decl_23 _ O).lt_one_iff_lt_one.trans (N O u m cl P))
  refine aux_sym_4565 k F R S Z σ t _ i _ φ (fun o => φ ⟨_, aux_sym_8300 (.inl o.1)⟩) aux_sym_10732 d₀.1 d' aux_sym_6786 lo hc (fun o => ⟨_, rfl⟩) (sub k _ S _ g gt (AuxStruct38.intermediate_field_lem_45 aux_sym_5059) (AuxStruct38.aux_sym_299 aux_sym_569 _ ?_))
  rintro ⟨o | o, n⟩
  · have m : φ ⟨_, aux_sym_8300 (.inl o)⟩ ∈ adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, aux_sym_8300 (.inl o.1)⟩) := subset_adjoin k _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, aux_sym_8300 (.inl o.1)⟩))
  · exact subset_adjoin _ _ (hg (some o))
end AuxNs2186.AuxNs2661.S
