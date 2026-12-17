import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.MvPolynomial.MvpolyMatrixDetEq20
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq6
set_option autoImplicit false

namespace AuxNs6005.P.AuxNs6209
end AuxNs6005.P.AuxNs6209
namespace AuxNs3345.P.AuxNs6209
open AuxNs6005 AuxNs6005.P.AuxNs6209
variable [AuxNs51]
open MvPolynomial aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037 Set
open Matrix hiding map map_injective
open Fintype (card)
open AuxNs3482.B.AuxNs3579 (aux_sym_9758)
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248 AuxNs3482.T
variable {Ω L σ τ ι ι' : Type} [Field Ω] [Field L] {g g' n m : ℕ}

theorem aux_sym_378 [Algebra Ω L] [Fintype ι] {M κ d : ℕ} {I : Ideal (AuxStruct153 M Ω)} (hm : Hom I) (t : Algebra.trdeg Ω (AuxStruct153 M Ω ⧸ I) = (κ + 1 : ℕ))
    (K : IntermediateField Ω L) (p : (I.map (map (algebraMap Ω K))).IsPrime) {z : Fin (M + 1) → L} (h : I ≤ aux_sym_407 Ω z) {o} (e : z o = 1)
    {f : Fin κ → _} (a : AlgebraicIndependent K (z ∘ f)) {P : ι → AuxStruct153 M Ω} (m : ∀ l, (P l).IsHomogeneous d)
    (i : LinearIndependent Ω fun l => Ideal.Quotient.mk I (P l)) : LinearIndependent K fun l => aeval z (P l) := by
  refine Fintype.linearIndependent_iff.2 fun c u l => (Module.forall_dual_apply_eq_zero_iff Ω _).1 fun φ =>
    Fintype.linearIndependent_iff.1 i (fun l => φ (c l)) ?_ l
  have := (aux_sym_7320.aux_iff_lem I _).1 (aux_sym_208 ((aux_sym_7320.mvpoly_alg_hom_eq_of_ideal_lem I p).symm.trans t) (Ideal.map_le_iff_le_comap (K := RingHom.ker (aeval (R := K) _)).2
    fun Q q => ?_) e a (F := ∑ l, C (c l) * map (algebraMap Ω K) (P l)) (.sum _ _ _ fun l _ => ((m l).map _).C_mul _)
    (by simpa [aeval_map_algebraMap, Algebra.smul_def] using u)) φ
  · rw [show aux_sym_7320.aux_decl_138 φ _ = _ from map_sum (AddMonoidHom.mk' _ (aux_sym_7320.aux_sym_6608 φ)) _ _] at this
    refine Eq.trans ?_ ((map_sum _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 this))
    exact Finset.sum_congr rfl fun l _ => congrArg (Ideal.Quotient.mk I) (by
      rw [AddMonoidHom.mk'_apply, aux_sym_7320.aux_lem_23977, aux_sym_7320.aux_sym_10247]; exact smul_eq_C_mul _ _)
  refine (aeval_map_algebraMap K _ Q).trans ?_
  rw [← sum_homogeneousComponent Q, map_sum]
  exact Finset.sum_eq_zero fun j _ => (aux_sym_398 (homogeneousComponent_isHomogeneous j Q) _ _).trans (mul_eq_zero_of_left
    ((comp_aeval_apply z (IsScalarTower.toAlgHom Ω L _) _).symm.trans ((congrArg _ (h (hm Q q j))).trans (map_zero _))) _)
theorem aux_sym_10539 [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (O : ValuationSubring L) (s : ι' → L) : aux_sym_9734 O (s ∘ e) = aux_sym_9734 O s := by
  rw [aux_sym_9734, aux_sym_9734, ← Finset.univ_map_equiv_to_embedding e, Finset.sup_map]; rfl
theorem alg_hom_coeff_eq_lem_6 [Algebra Ω L] {M e : ℕ} {P : AuxStruct153 M Ω} (h : P.IsHomogeneous e) : ∃ α : (Fin (M + 1) → Fin (e + 1)) → _, ∀ x : Fin (M + 1) → L,
    aeval x P = aux_sym_403 (fun μ => algebraMap Ω L (P.coeff (α μ))) x := (aux_sym_7649 h).imp fun α u x => by
  rw [← alg_hom_aeval_eq_lem_19]; exact congrArg (aeval x) u.symm
theorem aux_decl_298 [Algebra Ω L] {M e : ℕ} {v : σ ⊕ τ → L} {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ Ω} (h : ∀ μ, (c μ).totalDegree ≤ g)
    (s : Fin (M + 1) → τ) : aux_sym_6279 Ω v (g + e) (aux_sym_403 (fun μ => aeval (v ∘ .inl) (c μ)) fun l => v (.inr (s l))) := by
  unfold aux_sym_403
  refine sum_lem_263 (s := Finset.univ) fun μ => aux_sym_6279.mul (a := aeval (v ∘ .inl) (c μ))
    ⟨rename Sum.inl (c μ), (totalDegree_rename_le Sum.inl (c μ)).trans (h μ), aeval_rename Sum.inl v (c μ)⟩ ?_
  split_ifs with e
  exacts [(prod_of_finset_lem_7 (s := Finset.univ) fun l => aux_lem_15337 (v := v) (.inr (s l)) (μ l)).up e.le, aux_lem_16811]
variable [CharZero L] {y : τ → L} {v : σ → L} {a : L}
theorem aux_lem_10379 (h : aux_sym_9536 g y a) : aux_sym_3344 ℚ g y a := let ⟨H, b, c, d⟩ := h
  ⟨map (algebraMap ℤ ℚ) H, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℚ).injective_int)).2 b,
    (Finset.sup_mono (support_map_subset _ _)).trans c.1, (aeval_map_algebraMap ℚ _ H).trans d⟩
theorem aux_sym_299 (i : AlgebraicIndependent ℚ y) (h : aux_sym_9536 g y a) : IsAlgebraic (Algebra.adjoin ℚ (range y)) a := by_contra fun t =>
  let ⟨H, b, _, d⟩ := aux_lem_10379 h; b ((AlgebraicIndependent.option_iff.2 ⟨i, t⟩).eq_zero_of_aeval_eq_zero H d)
variable [Fintype τ] [Fintype σ] [Fintype ι]
theorem aux_sym_3939 (h : B.AuxStruct302 g y v) (l : g ≤ g') : aux_sym_9203 ℚ g' y v :=
  ⟨h.1, h.2.1.trans l, fun j => (aux_lem_10379 (h.2.2 j)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩
theorem aux_sym_425 (h : B.AuxStruct302 g y v) (l : g ≤ g') (e : ι ≃ τ) : B.AuxStruct302 g' (y ∘ e) v := ⟨h.1.comp e e.injective, by rw [Fintype.card_congr e]; exact h.2.1.trans l,
  fun j => (aux_sym_9758 (Option.map e.symm) (Option.map_injective e.symm.injective) (Option.rec rfl (by simp)) (h.2.2 j)).imp fun _ u =>
    ⟨u.1, C.AuxNs1804.aux_lem_6453 l u.2.1, u.2.2⟩⟩
theorem aux_sym_3942 (al : auxDef_9491) (h : aux_sym_9203 ℚ g y v) (l : 1 ≤ g) (p : aux_sym_6279 ℚ v g a) : aux_sym_3344 ℚ (T 8 g) y a := by
  obtain ⟨q, d, rfl⟩ := p
  refine (al ℚ L τ σ g y v h).1 (Polynomial.X - Polynomial.C q) _ ((Polynomial.natDegree_X_sub_C q).trans_le l) (fun j => ?_)
    ((Polynomial.monic_X_sub_C q).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_self _)
  rcases j with _ | _ | j <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, d]
theorem val (al : auxDef_9491) (h : B.AuxStruct302 (T n m) y v) {s : ι → L} (c : card ι ≤ T n m) (p : ∀ i, aux_sym_6279 ℚ v (T n m) (s i)) : aux_sym_9203 ℚ (T (n + 9) m) y s :=
  have l : T 8 (T n m) ≤ T (n + 9) m := aux_decl_548 (aux_le_lem_10082 (k := n) (x := m) le_rfl)
  ⟨h.1, aux_decl_548 (aux_decl_728 (le_self_add.trans h.2.1) c), fun i => (aux_sym_3942 al (aux_sym_3939 h le_rfl) aux_decl_148 (p i)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩

theorem _root_.AuxNs3345.P.gen (al : auxDef_9491) (aux_sym_5923 : auxDef_9754) (ke : auxDef_3462) : aux_sym_8992 := by
  classical
  rintro M κ δ k j G U D R hk aux_sym_8598 m hm ⟨A, w, le, aux_sym_9586, co, sl, aux_sym_1319⟩
  obtain ⟨L, _, _, _, _, x, ⟨x1, aux_sym_9368⟩, x0, tb, xa, sp⟩ := R.aux_sym_8060 m
  have aux_sym_9735 := (aux_le_lem_4708 50 j).trans hm
  have m0 : 65536 ≤ m := (aux_lem_30024 50 j).trans hm
  have st' := R.le
  have qs : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have h_step_8554 : κ ≤ M := by simpa using Fintype.card_le_of_embedding R.e
  have aux_sym_5026 : ∀ a, A.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let ω := IsScalarTower.toAlgHom ℚ R.Ω L
  let v := Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry
  have ev : ∀ p : MvPolynomial (Fin R.s) ℚ, aeval (v ∘ .inl) p = algebraMap R.Ω L (aeval R.β p) := fun p => (comp_aeval_apply _ ω p).symm
  have aux_sym_5223 : v ∘ aux_sym_9982 R m = Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) fun p => x p.1 (R.e p.2.succ) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have ty : IsTranscendenceBasis ℚ (v ∘ aux_sym_9982 R m) := by
    have := (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 ((R.aux_sym_425.1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a =>
      IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 ((R.top.ge.trans (IntermediateField.adjoin_le_iff
        (T := (algebraicClosure (IntermediateField.adjoin ℚ (range (R.β ∘ R.S))) R.Ω).restrictScalars ℚ).2 (range_subset_iff.2 fun l =>
          mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (aux_sym_299 R.aux_sym_425.1 (R.aux_sym_425.2.2 l))))))
            IntermediateField.mem_top))⟩).sumElim_comp tb)
    convert this using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have aux_sym_9285 : ∀ i : Fin m, Function.Injective (Sum.map id (Prod.mk i) : Fin R.q ⊕ Fin κ → _) := fun i =>
    Function.injective_id.sumMap (Prod.mk_right_injective i)
  have F : B.AuxStruct302 (T 3 m) (v ∘ aux_sym_9982 R m) v := ⟨ty.1, aux_decl_728 (aux_sym_8898 aux_sym_2132 (aux_sym_3026 aux_sym_2132 aux_sym_2132)) (aux_sym_8898 aux_sym_2132 (aux_sym_3026 aux_sym_2132 aux_sym_2132)), fun l => Exists.imp
    (fun _ u => ⟨u.1, C.AuxNs1804.aux_lem_6453 (aux_sym_8093 3 aux_sym_9735) u.2.1, u.2.2⟩) (show aux_sym_9536 j _ (v l) from l.rec (fun l => aux_sym_9758 (Option.map .inl)
      (Option.map_injective Sum.inl_injective) (s := ω ∘ fun o : Option _ => o.elim (R.β l) (R.β ∘ R.S)) (Option.rec rfl fun _ => rfl)
        ((R.aux_sym_425.2.2 l).imp fun H u => ⟨u.1, u.2.1, (comp_aeval_apply _ (ω.restrictScalars ℤ) H).symm.trans
          ((congrArg _ u.2.2).trans (map_zero _))⟩)) fun p => aux_sym_9758 _ (Option.map_injective (aux_sym_9285 p.1))
            (Option.rec rfl (Sum.rec (fun _ => rfl) fun _ => rfl)) (xa p.1 p.2))⟩
  obtain ⟨n, ⟨S⟩⟩ : ∃ n, Nonempty (Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ) := ⟨_, ⟨(Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos
    (Fintype.card_pos_iff.2 ⟨.inr (⟨0, by omega⟩, ⟨0, D.pos⟩)⟩)).symm).symm⟩⟩
  have aux_sym_569 := (isTranscendenceBasis_equiv S).2 ty
  choose aux_sym_4569 hD using fun a => aux_sym_7320.derivation_eq_lem_39 aux_sym_569 fun b => if a = b then 1 else 0
  have cr : AuxNs6671 ℚ aux_sym_4569 (v ∘ aux_sym_9982 R m ∘ S) := ⟨aux_sym_569, hD⟩
  let P := fun a l i => aeval (x i) (A.P a l)
  have aux_sym_6817 : ∀ i l, IsAlgebraic (Algebra.adjoin R.Ω (range fun p : Fin κ => x i (R.e p.succ))) (x i l) := fun i l => by
    refine of_alg_hom_lem_67 (k := ℚ) (β := R.β ∘ R.S) (aux_sym_299 ?_ (xa i l))
    convert ty.1.comp _ (aux_sym_9285 i) using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have fr : ∀ a, aux_sym_2504 R.Ω fun i l => P a l i := fun a i => (aux_sym_4696 tb.1 i).imp fun K h => ⟨fun i' u l => aux_sym_5461 (fun l => h.1 i' u _ (aux_sym_6817 i' l)) _,
    aux_sym_378 R.hom R.dim K (R.aux_sym_3431 K) (x1 i).1 (x0 i) (f := fun p => R.e p.succ) h.2 (A.hom a) (A.ind a)⟩
  choose α hα using fun a l => alg_hom_coeff_eq_lem_6 (L := L) (A.hom a l)
  choose c c1 c2 using fun a l μ => co a l (α a l μ)
  have hP : ∀ a l i, P a l i = aux_sym_403 (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l)) := fun a l i =>
    (hα a l _).trans (congrArg (aux_sym_403 · _) (funext fun μ => (congrArg _ (c2 a l μ)).trans (ev _).symm))
  have aux_sym_5409 : ∀ a l i, aux_sym_6279 ℚ v (T 1 m) (P a l i) := fun a l i => (hP a l i).symm.subst (motive := aux_sym_6279 ℚ v _)
    ((aux_decl_298 (c1 a l) (Prod.mk i)).up (aux_decl_728 (j := 0) aux_decl_148 (aux_decl_148 (by have := a.2; omega))))
  have aux_sym_6806 : ∀ {ι ι' V : Type} [Fintype ι] [AddCommGroup V] [Module R.Ω V] (s : ι' → ι → L) (φ : (ι → R.Ω) →ₗ[R.Ω] V), card ι ≤ T 3 m →
      (∀ a l, aux_sym_6279 ℚ v (T (4 * m + 55) m) (s a l)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • s a l = 0) → ∃ p : ι → MvPolynomial (Fin R.s) ℚ,
        (∀ l, (p l).totalDegree ≤ T (9 * m + 120) m) ∧ φ (fun l => aeval R.β (p l)) ≠ 0 ∧ ∀ a, ∑ l, aeval R.β (p l) • s a l = 0 := by
    intro ι ι' V _ _ _ s φ h p e
    obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := ke ℚ R.Ω L _ _ _ ι ι' V (T (4 * m + 55 + 9) m) R.β R.S (fun p : Fin m × Fin κ => x p.1 (R.e p.2.succ)) s φ R.top
      (aux_sym_3939 R.aux_sym_425 (aux_sym_8093 _ aux_sym_9735)) (fun a => by rw [← aux_sym_5223]; exact val al (aux_sym_425 F (aux_le_lem_5015 (by omega) le_rfl) (.refl _)) (aux_decl_548 h) (p a)) e
    choose q aux_sym_1323 aux_sym_1492 using aux_sym_10939
    obtain rfl := funext aux_sym_1492
    exact ⟨q, fun l => aux_decl_548 ((aux_sym_1323 l).trans (aux_le_lem_10082 le_rfl)), u1, aux_sym_8753⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  choose s₁ s₂ hs using sl
  have hd : ∀ u : Fin (M + 1) × Fin (A.r 0), ∃ d : Option (Fin (A.r 1)) → MvPolynomial (Fin R.s) ℚ, (∀ l, (d l).totalDegree ≤ T (9 * m + 120) m) ∧
      aeval R.β (d none) ≠ 0 ∧ aeval R.β (d none) • (x i₀ u.1 ^ 1 * P 0 u.2 i₀) = ∑ l, aeval R.β (d (some l)) • P 1 l i₀ := fun u => by
    obtain ⟨t, e⟩ := aeval_sum_eq_of_mvpoly_lem_9 (x1 i₀).1 (A.mul.ge (Submodule.subset_span ⟨u, rfl⟩))
    exact (aux_sym_6806 (fun (_ : Unit) (o : Option _) => o.elim (x i₀ u.1 ^ 1 * P 0 u.2 i₀) fun l => 0 - P 1 l i₀) (LinearMap.proj none)
      (card_option_le_lem_3 (aux_sym_2132 ((aux_sym_5026 1).trans le_self_add))) (fun _ => Option.rec (((aux_lem_15337 (v := v) (.inr (i₀, u.1)) 1).mul (aux_sym_5409 0 u.2 i₀)).up
        (aux_decl_548 (aux_decl_728 (j := 1) aux_decl_148 le_rfl))) fun l => (aux_lem_16811.aux_sym_60 (aux_sym_5409 1 l i₀)).up (aux_le_lem_5015 (by omega) le_rfl))
      ⟨fun o => o.elim 1 t, one_ne_zero, fun _ => (opt _ _).2 ((one_smul _ _).trans e)⟩).imp fun _ h => ⟨h.1, h.2.1, (opt _ _).1 (h.2.2 ())⟩
  choose d d1 d2 d3 using hd
  let t := fun a (J : Fin m → Fin (A.r a)) => ∏ i, P a (J i) i
  have pt : ∀ a J, aux_sym_6279 ℚ v (T 2 m) (t a J) := fun a J => (prod_of_finset_lem_7 fun i => aux_sym_5409 a _ i).up (by simpa using aux_decl_118 (j := 1) (a := m) aux_decl_148 le_rfl)
  have aux_sym_8863 : ∀ i l, x i l ∈ IntermediateField.adjoin R.Ω (range x.uncurry) := fun i l => IntermediateField.subset_adjoin _ _ ⟨(i, l), rfl⟩
  have hη : ∀ a, ∃ C₀ : Matrix _ _ R.Ω, C₀.det ≠ 0 ∧ ∃ η ∈ IntermediateField.adjoin R.Ω (range x.uncurry), η ≠ 0 ∧ ∀ J,
      aux_sym_8954 aux_sym_4569 (η * ∑ K, C₀ J K • t a K) (δ ^ m) (aux_sym_9734 · (aux_sym_212 R (w a) m v)) := fun a => (aux_sym_1319 a m m).imp fun C₀ h => ⟨h.1, by
    simp only [Algebra.smul_def]
    exact h.2 L n aux_sym_4569 _ x cr ⟨x1, aux_sym_9368⟩ fun i => (S i).rec (motive := fun s => v (aux_sym_9982 R m s) ∈ IntermediateField.adjoin R.Ω (range x.uncurry))
      (fun _ => IntermediateField.algebraMap_mem _ _) fun p => aux_sym_8863 _ _⟩
  choose C₀ C1 η h_step_17050 h_step_25330 h_step_31012 using hη
  have cs : card (Option (Fin R.s) × (Fin m → Fin (M + 1))) ≤ T 3 m := aux_sym_3026 (card_option_le_lem_3 aux_sym_2132) (aux_sym_7069 aux_sym_2132 aux_sym_2132)
  have aux_sym_10673 : ∀ a, w a ≤ T 3 m := fun a => (aux_sym_9586 a).trans (aux_decl_118 aux_decl_148 (aux_decl_728 (aux_decl_728 aux_decl_148 aux_decl_148) aux_decl_148))
  have fs : ∀ a, aux_sym_9203 ℚ (T (4 * m + 7 + 9) m) ((v ∘ aux_sym_9982 R m) ∘ S) (aux_sym_212 R (w a) m v ∘ (Fintype.equivFin _).symm) := fun a =>
    val al (aux_sym_425 F (aux_le_lem_5015 (by omega) le_rfl) S) ((Fintype.card_fin _).trans_le (aux_decl_548 cs)) fun i =>
      ⟨map (algebraMap ℤ ℚ) (aux_sym_212 R (w a) m X ((Fintype.equivFin _).symm i)), (Finset.sup_mono (support_map_subset _ _)).trans
        (aux_lem_6824 R (n := m) (by omega) (by omega) le_rfl le_rfl (aux_sym_10673 a) _).1, (aeval_map_algebraMap ℚ _ _).trans (aeval_eq_lem_8 R _ _ _ _)⟩
  have hπ : ∃ π : Option (Σ a, Fin m → Fin (A.r a)) → MvPolynomial _ ℚ, (∀ o, (π o).totalDegree ≤ T (4 * m + 54) m) ∧
      aeval v (π none) ≠ 0 ∧ ∀ a J, aeval v (π (some ⟨a, J⟩)) = aeval v (π none) * (η a * ∑ K, C₀ a J K • t a K) :=
    (aux_sym_105 (γ := fun a J => η a * ∑ K, C₀ a J K • t a K) fun a => (aux_sym_5923 ℚ L n aux_sym_4569 _ cr _ _ _ v _ (aux_sym_3939 (aux_sym_425 F le_rfl S) (aux_le_lem_5015 (by omega) le_rfl)) (fs a) (range_comp_subset_range _ _)).imp
      fun q h => ⟨h.1, h.2.1, fun J => h.2.2 _ (aux_sym_4705 R.top (mul_mem (h_step_17050 a) (sum_mem fun K _ => IntermediateField.smul_mem _ (prod_mem fun i _ =>
        aux_sym_5461 (aux_sym_8863 i) _)))) _ (pow_pos (two_pos.trans_le D.two) m)
          (by simpa only [aux_sym_10539] using h_step_31012 a J)⟩).imp fun _ h => ⟨fun o => aux_decl_548 ((h.1 o).trans (aux_decl_728 (aux_le_lem_10082 le_rfl) (aux_le_lem_10082 le_rfl))), h.2⟩
  obtain ⟨π, h_step_31248, h_step_47251, h_step_20213⟩ := hπ
  have hC : ∀ a, ∃ B : _ → _ → MvPolynomial (Fin R.s) ℚ, (∀ J J', (B J J').totalDegree ≤ T (9 * m + 120) m) ∧
      (of fun J J' => aeval R.β (B J J')).det ≠ 0 ∧ ∀ J J', aeval v (π (some ⟨a, J⟩)) * ∑ K, aeval R.β (B J' K) • t a K =
        aeval v (π (some ⟨a, J'⟩)) * ∑ K, aeval R.β (B J K) • t a K := fun a =>
    have aux_sym_10075 : card (Fin m → Fin (A.r a)) ≤ T 2 m := aux_sym_7069 aux_sym_2132 (aux_sym_2132 ((aux_sym_5026 a).trans le_self_add))
    aux_sym_8427 (Q := fun p : MvPolynomial (Fin R.s) ℚ => p.totalDegree ≤ T (9 * m + 120) m) (π := fun J => aeval v (π (some ⟨a, J⟩))) (t := t a)
      (aeval R.β) (fr a).aux_sym_4751 (C1 a) (mul_ne_zero h_step_47251 (h_step_25330 a)) (fun J => (h_step_20213 a J).trans (mul_assoc _ _ _).symm) (aux_sym_6806 _ .id (aux_sym_3026 aux_sym_10075 aux_sym_10075)
      fun J l => (aux_lem_13972 (fun K => ⟨_, h_step_31248 (some ⟨a, K⟩), rfl⟩) (pt a) J l).up (aux_decl_728 le_rfl (aux_le_lem_5015 (by omega) le_rfl)))
  choose B aux_sym_8407 aux_sym_6691 aux_sym_5404 using hC
  exact ⟨{
    L := L, v := v, n := n, aux_sym_4569 := aux_sym_4569, S := S, aux_sym_1184 := cr, aux_sym_425 := aux_sym_425 F (aux_le_lem_5015 (by omega) le_rfl) S, spec := sp, E := A.e, r := A.r, w := w, le := le
    pos := A.ne, aux_sym_9586 := aux_sym_9586, c := c, P := P, hP := hP, i₀ := i₀, aux_sym_10991 := fun l => (s₁ l, s₂ l), d := d, em := fun a => Fin.castLE (aux_sym_5026 a)
    aux_sym_9291 := fun l => (congrArg (aeval (x i₀)) (hs l)).trans ((map_mul _ _ _).trans (congrArg (· * _) (aeval_X _ _)))
    hd := fun u => ⟨(ev _).trans_ne ((_root_.map_ne_zero _).2 (d2 u)), by
      have := d3 u
      rw [pow_one] at this
      simp only [ev, ← Algebra.smul_def]
      exact this⟩
    ind := fun a => ((fr a).aux_sym_60 (Fin.castLE_injective (aux_sym_5026 a))).det
    C := B, p := π
    det := fun a => by
      simp only [ev]
      exact ((algebraMap R.Ω L).map_det _).symm.trans_ne ((_root_.map_ne_zero _).2 (aux_sym_6691 a))
    ne := Option.rec h_step_47251 fun s => (h_step_20213 _ _).trans_ne (mul_ne_zero h_step_47251 (mul_ne_zero (h_step_25330 _) fun z => C1 _
      (det_eq_zero_of_row_eq_zero s.2 (Fintype.linearIndependent_iff.1 (fr s.1).aux_sym_4751 _ z))))
    prop := fun a J J' => by simpa only [ev, Algebra.smul_def] using aux_sym_5404 a J J'
    deg := ⟨fun a l μ => (c1 a l μ).trans (aux_sym_8093 _ hm), d1, aux_sym_8407, fun o => aux_decl_548 (h_step_31248 o)⟩
    reg := fun a J => by rw [h_step_20213, mul_div_cancel_left₀ _ h_step_47251]; exact h_step_31012 a J }⟩

end
end AuxNs3345.P.AuxNs6209
