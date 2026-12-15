import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Set Topology

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open Hyperbolic (Space2)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem polynomial_rings_eq_lem_3330 {A : Subalgebra k K} (φ : PolynomialRingsNs1702 A) (a : A) :
    φ.val (a : K) = (show A →ₐ[k] ℂ from φ) a := by
  unfold PolynomialRingsNs1702.val
  simp [a.2]

private theorem mvpoly_poly_eq_lem_1432 {A : Subalgebra k K} {σ : Type} (x : σ → K) (hx : ∀ s, x s ∈ A)
    (φ : PolynomialRingsNs1702 A) (P : MvPolynomial σ k) :
    MvPolynomial.aeval (PolynomialRingsNs1702.suppCoeffDef x φ) P = φ.val (MvPolynomial.aeval x P) := by
  let xA : σ → A := fun s => ⟨x s, hx s⟩
  have h : MvPolynomial.aeval x P = ((MvPolynomial.aeval xA P : A) : K) := by
    rw [← A.val_apply, MvPolynomial.comp_aeval_apply]
    rfl
  rw [h, polynomial_rings_eq_lem_3330, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun v => MvPolynomial.aeval v P) (funext fun s => polynomial_rings_eq_lem_3330 φ (xA s))

private theorem mvpoly_poly_cont_eq_lem_20 {σ : Type} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ k) (w : σ → ℂ) :
    HasStrictFDerivAt (fun u : σ → ℂ => MvPolynomial.aeval u P)
      (∑ s, MvPolynomial.aeval w (MvPolynomial.pderiv s P) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) s) w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using hasStrictFDerivAt_const (algebraMap k ℂ a) w
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hasStrictFDerivAt_apply i w)
    convert h using 1
    · funext u
      simp
    · ext v
      simp [Derivation.leibniz, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        apply_ite (MvPolynomial.aeval w), mul_left_comm, mul_comm, mul_assoc]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_214 {A : Subalgebra k K} {n M : ℕ} (z : Fin n → K)
    (x : Fin M → K) (hA : ∀ s, Sum.elim z x s ∈ A) (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k)
    (g : MvPolynomial (Fin n ⊕ Fin M) k)
    (hf : ∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0)
    (hg : MvPolynomial.aeval (Sum.elim z x) g = 1)
    (hrel : ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f))
    (h_eq_hyp_2418 : IsEmbedding (PolynomialRingsNs1702.suppCoeffDef (Sum.elim z x) : PolynomialRingsNs1702 A → Fin n ⊕ Fin M → ℂ))
    (hrange : range (PolynomialRingsNs1702.suppCoeffDef (Sum.elim z x) : PolynomialRingsNs1702 A → Fin n ⊕ Fin M → ℂ) =
      {v | ∀ h : MvPolynomial (Fin n ⊕ Fin M) k, MvPolynomial.aeval (Sum.elim z x) h = 0 →
        MvPolynomial.aeval v h = 0}) :
    IsLocalHomeomorph (PolynomialRingsNs1702.suppCoeffDef z : PolynomialRingsNs1702 A → Space2 n) := by
  classical
  let e : PolynomialRingsNs1702 A → Fin n ⊕ Fin M → ℂ := PolynomialRingsNs1702.suppCoeffDef (Sum.elim z x)
  have zmodDef_48 : ∀ (φ : PolynomialRingsNs1702 A) (P : MvPolynomial (Fin n ⊕ Fin M) k),
      MvPolynomial.aeval (e φ) P = φ.val (MvPolynomial.aeval (Sum.elim z x) P) :=
    fun φ P => mvpoly_poly_eq_lem_1432 _ hA φ P
  have witt_subspace_eq_zero_lem_174 : ∀ φ : PolynomialRingsNs1702 A, φ.val 0 = 0 := fun φ =>
    (polynomial_rings_eq_lem_3330 φ 0).trans (map_zero (show A →ₐ[k] ℂ from φ))
  have matrix_linear_le_lem_796 : ∀ φ : PolynomialRingsNs1702 A, φ.val 1 = 1 := fun φ =>
    (polynomial_rings_eq_lem_3330 φ 1).trans (map_one (show A →ₐ[k] ℂ from φ))
  have hmem : ∀ w : Fin n ⊕ Fin M → ℂ, (∀ j, MvPolynomial.aeval w (f j) = 0) →
      MvPolynomial.aeval w g ≠ 0 → w ∈ range e := by
    intro w hw h_step_hyp_46626
    rw [hrange]
    intro h hh
    have det_exists_lem_30 : Ideal.span (range f) ≤ RingHom.ker (MvPolynomial.aeval w : _ →ₐ[k] ℂ) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hw j
    have h0 := det_exists_lem_30 (hrel h hh)
    rw [RingHom.mem_ker, map_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left h_step_hyp_46626
  let F : (Fin n ⊕ Fin M → ℂ) → Fin n ⊕ Fin M → ℂ := fun u s =>
    Sum.elim (fun i => u (Sum.inl i)) (fun j => MvPolynomial.aeval u (f j)) s
  let ι : Space2 n → Fin n ⊕ Fin M → ℂ := fun ζ => Sum.elim ζ fun _ => 0
  have hι : Continuous ι := continuous_pi fun s => by
    rcases s with i | j
    · exact continuous_apply i
    · exact continuous_const
  have h_eq_hyp_8116 : ∀ φ : PolynomialRingsNs1702 A, F (e φ) = ι (PolynomialRingsNs1702.suppCoeffDef z φ) := fun φ => by
    funext s
    rcases s with i | j
    · rfl
    · change MvPolynomial.aeval (e φ) (f j) = 0
      rw [zmodDef_48, (hf j).1, witt_subspace_eq_zero_lem_174]
  have matrix_linear_mem_lem_2216 : Continuous fun u : Fin n ⊕ Fin M → ℂ => MvPolynomial.aeval u g :=
    continuous_iff_continuousAt.2 fun u => (mvpoly_poly_cont_eq_lem_20 g u).continuousAt
  refine IsLocalHomeomorph.mk _ fun p => ?_
  have : Nonempty (PolynomialRingsNs1702 A) := ⟨p⟩
  let L : Fin n ⊕ Fin M → (Fin n ⊕ Fin M → ℂ) →L[ℂ] ℂ := Sum.elim
    (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin M => ℂ) (Sum.inl i))
    (fun j => ∑ s, MvPolynomial.aeval (e p) (MvPolynomial.pderiv s (f j)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin M => ℂ) s)
  have hL : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (e p) := by
    refine hasStrictFDerivAt_pi.2 fun s => ?_
    rcases s with i | j
    · exact hasStrictFDerivAt_apply (Sum.inl i) (e p)
    · exact mvpoly_poly_cont_eq_lem_20 (f j) (e p)
  have h_eq_hyp_496 : ∀ j l, MvPolynomial.aeval (e p) (MvPolynomial.pderiv (Sum.inr l) (f j)) =
      if j = l then 1 else 0 := by
    intro j l
    rw [zmodDef_48, (hf j).2 l]
    split_ifs
    · exact matrix_linear_le_lem_796 p
    · exact witt_subspace_eq_zero_lem_174 p
  have hinj : Function.Injective (ContinuousLinearMap.pi L) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have hl : ∀ i, h (Sum.inl i) = 0 := fun i => congrFun hh (Sum.inl i)
    funext s
    rcases s with i | j
    · exact hl i
    · have hj := congrFun hh (Sum.inr j)
      simpa [L, Fintype.sum_sum_type, hl, h_eq_hyp_496] using hj
  let Le := (LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.pi L :
    (Fin n ⊕ Fin M → ℂ) →ₗ[ℂ] Fin n ⊕ Fin M → ℂ) hinj).toContinuousLinearEquiv
  have h_step_hyp_41426 : (Le : (Fin n ⊕ Fin M → ℂ) →L[ℂ] Fin n ⊕ Fin M → ℂ) = ContinuousLinearMap.pi L := by
    ext1 u
    rfl
  have hF : HasStrictFDerivAt F (Le : (Fin n ⊕ Fin M → ℂ) →L[ℂ] Fin n ⊕ Fin M → ℂ) (e p) :=
    h_step_hyp_41426 ▸ hL
  let Φ := hF.toOpenPartialHomeomorph F
  have hΦ : ∀ w, Φ w = F w := fun w => congrFun hF.toOpenPartialHomeomorph_coe w
  let S : Set (Fin n ⊕ Fin M → ℂ) := Φ.source ∩ {w | MvPolynomial.aeval w g ≠ 0}
  have hS : IsOpen S := Φ.open_source.inter (isOpen_ne_fun matrix_linear_mem_lem_2216 continuous_const)
  let W : Set (Space2 n) := ι ⁻¹' (Φ '' S)
  have hW : IsOpen W := (Φ.isOpen_image_of_subset_source hS inter_subset_left).preimage hι
  have hW' : ∀ ζ ∈ W, Φ.symm (ι ζ) ∈ S ∧ e (Function.invFun e (Φ.symm (ι ζ))) = Φ.symm (ι ζ) ∧
      F (Φ.symm (ι ζ)) = ι ζ := by
    rintro ζ ⟨w, h_step_hyp_60128, h_lt_hyp_498⟩
    have h_step_hyp_10708 : F w = ι ζ := by rw [← hΦ]; exact h_lt_hyp_498
    rw [← h_lt_hyp_498, Φ.left_inv h_step_hyp_60128.1]
    exact ⟨h_step_hyp_60128, Function.invFun_eq (hmem w (fun j => congrFun h_step_hyp_10708 (Sum.inr j)) h_step_hyp_60128.2), (hΦ w).symm⟩
  let E : OpenPartialHomeomorph (PolynomialRingsNs1702 A) (Space2 n) :=
    { toFun := PolynomialRingsNs1702.suppCoeffDef z
      invFun := fun ζ => Function.invFun e (Φ.symm (ι ζ))
      source := e ⁻¹' S
      target := W
      map_source' := fun φ hφ => ⟨e φ, hφ, by rw [hΦ, h_eq_hyp_8116]⟩
      map_target' := fun ζ hζ => by
        change e _ ∈ S
        rw [(hW' ζ hζ).2.1]
        exact (hW' ζ hζ).1
      left_inv' := fun φ hφ => by
        rw [← h_eq_hyp_8116, ← hΦ, Φ.left_inv hφ.1]
        exact Function.leftInverse_invFun h_eq_hyp_2418.injective φ
      right_inv' := fun ζ hζ => by
        obtain ⟨-, h1, h2⟩ := hW' ζ hζ
        funext i
        change e (Function.invFun e (Φ.symm (ι ζ))) (Sum.inl i) = ζ i
        rw [h1]
        exact congrFun h2 (Sum.inl i)
      open_source := hS.preimage h_eq_hyp_2418.continuous
      open_target := hW
      continuousOn_toFun :=
        (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp h_eq_hyp_2418.continuous).continuousOn
      continuousOn_invFun := by
        rw [h_eq_hyp_2418.isInducing.continuousOn_iff]
        refine ContinuousOn.congr (Φ.continuousOn_symm.comp hι.continuousOn ?_) fun ζ hζ =>
          (hW' ζ hζ).2.1
        rintro ζ ⟨w, hw, h_lt_hyp_498⟩
        rw [← h_lt_hyp_498]
        exact Φ.map_source hw.1 }
  refine ⟨E, ⟨hF.mem_toOpenPartialHomeomorph_source, ?_⟩, fun _ _ => rfl⟩
  change MvPolynomial.aeval (e p) g ≠ 0
  rw [zmodDef_48, hg, matrix_linear_le_lem_796]
  exact one_ne_zero

theorem polynomial_rings_eq_lem_2002 : IsCoreArithmeticEqPred1540 := by
  intro h_step_hyp_55808 hSpace k K _ _ _ _ n d y A _ z a hfg h_step_hyp_260 val_prod_le_lem_4
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, ht⟩ := hfg
  let x : Fin t.card → K := fun j => (t.equivFin.symm j : K)
  have hrx : range x = (t : Set K) := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      exact (t.equivFin.symm j).2
    · intro hw
      exact ⟨t.equivFin ⟨w, hw⟩, by simp [x]⟩
  have h_mem_hyp_1534 : ∀ i, z i ∈ A := fun i => (h_step_hyp_260.2.mem i).1
  have hxA : ∀ j, x j ∈ A := fun j => ht ▸ Algebra.subset_adjoin (t.equivFin.symm j).2
  have hadj : Algebra.adjoin k (range (Sum.elim z x)) = A := by
    rw [Set.Sum.elim_range, hrx]
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ (⟨i, rfl⟩ | hw)
      · exact h_mem_hyp_1534 i
      · exact ht ▸ Algebra.subset_adjoin hw
    · rw [← ht]
      exact Algebra.adjoin_mono subset_union_right
  obtain ⟨f, g, hf, hg, hrel⟩ :=
    h_step_hyp_55808 k K n t.card A z x hadj h_step_hyp_260.1 val_prod_le_lem_4 fun j => h_step_hyp_260.2.span (x j) (hxA j)
  obtain ⟨h_eq_hyp_2418, hrange⟩ := hSpace k K (Fin n ⊕ Fin t.card) A (Sum.elim z x) hadj
  exact polynomial_rings_prop_of_mvpoly_poly_lem_214 z x (fun s => s.rec h_mem_hyp_1534 hxA) f g hf hg hrel
    h_eq_hyp_2418.isEmbedding hrange

end Arithmetic2.MilnorWood.MatrixLinearNs110
