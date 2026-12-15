module

public import Proofs.MatrixLinear.ConvexMeasureNs1770ArtinGalois1574
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFac

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1766
open MvPolynomial

theorem mvpoly_poly_eq_lem_1032 {K A σ : Type} [CommRing K] [Ring A] [Algebra K A] (ν : σ → A) (h : ∀ a b, Commute (ν a) (ν b)) :
    ∃ μ : MvPolynomial σ K →ₐ[K] A, ∀ a, μ (X a) = ν a := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range ν)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact h a b
  let A' : Type := Algebra.adjoin K (Set.range ν)
  let _ : CommRing A' := { (inferInstance : Ring A') with mul_comm := hcomm.is_comm.comm }
  let f : A' →ₐ[K] A := (Algebra.adjoin K (Set.range ν)).val
  refine ⟨f.comp (aeval fun a => (⟨ν a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A')), fun a => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

theorem sum_exists_lem {K V σ : Type} [Field K] [AddCommGroup V] [Module K V] (π : MvPolynomial σ K →ₗ[K] V)
    (s : Set (σ →₀ ℕ)) (surj : Function.Surjective π) (ker : LinearMap.ker π = restrictSupport K sᶜ) :
    ∃ b : Module.Basis s K V, ∀ a, b a = π (monomial a.1 1) := by
  have span : Submodule.span K (Set.range fun a : s => (monomial a.1 1 : MvPolynomial σ K)) = restrictSupport K s := by
    rw [restrictSupport_eq_span, Set.image_eq_range]
  have li : LinearIndependent K fun a : s => (monomial a.1 1 : MvPolynomial σ K) :=
    (basisMonomials σ K).linearIndependent.comp (fun a : s => a.1) Subtype.val_injective
  have norm_exists_of_closed_lem : Disjoint (restrictSupport K s) (restrictSupport K sᶜ) := by
    refine Submodule.disjoint_def.2 fun x hx hx' => support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
    exact hx' ha (hx ha)
  have cod : restrictSupport K s ⊔ restrictSupport K sᶜ = ⊤ := by
    rw [restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, Set.union_compl_self, restrictSupport_univ]
  refine ⟨Module.Basis.mk (li.map (f := π) (by rwa [span, ker])) ?_, fun a => Module.Basis.mk_apply _ _ a⟩
  rw [Set.range_comp, ← Submodule.map_span, span, ← LinearMap.range_eq_top.2 surj, ← Submodule.map_top, ← cod,
    Submodule.map_sup, ← ker]
  exact sup_le le_rfl (fun _ ⟨x, hx, e⟩ => by rw [← e, LinearMap.mem_ker.1 hx]; exact Submodule.zero_mem _)

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : WittSubspaceNs1048.CombinatoricsGraphNs4 dep →₀ E}

theorem matrix_linear_prop_lem_2228 (h : WittSubspaceNs1048.MatrixLinearCommNs p K t) {Q Q' : (ι → ℕ) → Prop} {x y : E} (hx : x ∈ WittSubspaceNs1048.abs_exists_lem_108 p K t Q)
    (hy : y ∈ WittSubspaceNs1048.abs_exists_lem_108 p K t Q') : Commute x y := by
  refine Commute.span_right ?_ y hy
  rintro _ ⟨J, -, rfl⟩
  refine Commute.span_left ?_ x hx
  rintro _ ⟨I, -, rfl⟩
  exact h.witt_subspace_prop_lem_6 I J

omit [DecidableEq ι] [Infinite K] in
theorem matrix_linear_eq_lem_38 (μ : WittSubspaceNs1048.CoreArithmeticNs16 K dep →ₐ[K] E) (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) :
    μ (monomial a 1) = (Finset.univ.toList.map fun β => μ (X β) ^ a β).prod := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_map_toList,
    map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun β _ => map_pow μ _ _)

omit [Fact p.Prime] in
theorem prime_sum_eq_lem (ω : ι → ℝ) (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) : WittSubspaceNs1048.matrixLinearDef_1512 p ω a = ∑ l, ω l * WittSubspaceNs1048.matrixLinearDef_1512 p (WittSubspaceNs1048.wittSubspaceDef_564 {l}) a := by
  simp only [WittSubspaceNs1048.matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [WittSubspaceNs1048.wittSubspaceDef_564, hl.symm]) (by simp)]
  simp only [WittSubspaceNs1048.wittSubspaceDef_564, Finset.mem_singleton, ite_true, nsmul_eq_mul]
  ring

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_8404 {s a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} (h : ∀ l, WittSubspaceNs1048.matrixLinearDef_1512 p (WittSubspaceNs1048.wittSubspaceDef_564 {l}) s = WittSubspaceNs1048.matrixLinearDef_1512 p (WittSubspaceNs1048.wittSubspaceDef_564 {l}) a) (ω : ι → ℝ) :
    WittSubspaceNs1048.matrixLinearDef_1512 p ω s = WittSubspaceNs1048.matrixLinearDef_1512 p ω a := by
  simp only [prime_sum_eq_lem ω, h]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1766
