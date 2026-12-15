import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace MatrixLinearNs2244

open Module IntermediateField

theorem finrank_le_lem {k k' M M' : Type} [Field k] [Field k'] [Algebra k k'] [AddCommGroup M]
    [Module k M] [AddCommGroup M'] [Module k M'] [Module k' M'] [IsScalarTower k k' M']
    {ε : M →ₗ[k] M'} (h : IsBaseChange k' ε) (N : Submodule k M) (N' : Submodule k' M')
    [FiniteDimensional k N] [FiniteDimensional k' N'] (hN : ∀ x ∈ N, ε x ∈ N') :
    finrank k N ≤ finrank k' N' := by
  classical
  let b := Module.finBasis k N
  let v : Fin (finrank k N) → M := fun i => (b i : M)
  have core_arithmetic_eq_lem_15176 : LinearIndependent k v := b.linearIndependent.map' N.subtype N.ker_subtype
  have hs : LinearIndepOn k id (Set.range v) := (linearIndepOn_id_range_iff core_arithmetic_eq_lem_15176.injective).2 core_arithmetic_eq_lem_15176
  let B := Basis.extend hs
  let B' := IsBaseChange.basis B h
  let j : Fin (finrank k N) → hs.extend (Set.subset_univ _) :=
    fun i => ⟨v i, hs.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩
  have hj : Function.Injective j := fun a c hac =>
    core_arithmetic_eq_lem_15176.injective (by have h' := congrArg Subtype.val hac; exact h')
  have hli : LinearIndependent k' (fun i => ε (v i)) := by
    have := B'.linearIndependent.comp j hj
    convert this using 1
    funext i
    simp [B', B, j, IsBaseChange.basis_apply, Basis.coe_extend]
  let w : Fin (finrank k N) → N' := fun i => ⟨ε (v i), hN _ (b i).2⟩
  have hw : LinearIndependent k' w := LinearIndependent.of_comp N'.subtype hli
  simpa using hw.fintype_card_le_finrank

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

theorem convex_measure_mem_lem_12 (x y : K) (hy : y ∈ Algebra.adjoin k {x}) :
    algebraMap K K' y ∈ Algebra.adjoin k' {algebraMap K K' x} := by
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.1 hz]
    exact Algebra.subset_adjoin rfl
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' K']
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

def hom (x : K) : Algebra.adjoin k {x} →+* Algebra.adjoin k' {algebraMap K K' x} where
  toFun y := ⟨algebraMap K K' y, convex_measure_mem_lem_12 x y.1 y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem witt_subspace_eq_lem_48 (x f : K) (x' : K') (hx : algebraMap K K' x = x')
    (hf : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k' {x'}) (algebraMap K K' f) := by
  subst hx
  refine IsIntegral.map_of_comp_eq (hom (k := k) (k' := k') x) (algebraMap K K') ?_ hf
  ext y
  rfl

theorem artin_galois_exists_lem_16 (φ : K) (m : ℕ) (f : K) (hf : f ∈ MilnorWood.IsSubmoduleCoeffWittLtPred k φ m) :
    algebraMap K K' f ∈ MilnorWood.IsSubmoduleCoeffWittLtPred k' (algebraMap K K' φ) m := by
  have : MilnorWood.IsSubmoduleCoeffWittLtPred k φ m ≤
      ((MilnorWood.IsSubmoduleCoeffWittLtPred k' (algebraMap K K' φ) m).restrictScalars k).comap
        (IsScalarTower.toAlgHom k K K').toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨h1, h2⟩
    refine Submodule.subset_span ⟨witt_subspace_eq_lem_48 φ y _ rfl h1, ?_⟩
    have := witt_subspace_eq_lem_48 (k := k) (k' := k') φ⁻¹ (y / φ ^ m) _ (map_inv₀ (algebraMap K K') φ) h2
    rwa [map_div₀, map_pow] at this
  exact this hf

theorem sum_eq_lem_32 (ω : Ω[K⁄k]) (hω : ω ∈ core_arithmetic_eq_lem_2900 k K) :
    KaehlerDifferential.map k k' K K' ω ∈ core_arithmetic_eq_lem_2900 k' K' := by
  simp only [core_arithmetic_eq_lem_2900, Submodule.mem_iInf] at hω ⊢
  intro W hW
  let O := W.comap (algebraMap K K')
  have hO : ∀ c : k, algebraMap k K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k k' K']
    exact hW _
  have hle : SmoothCurve.formsOn k (O : Set K) ≤
      ((SmoothCurve.formsOn k' (W : Set K')).restrictScalars k).comap
        ((KaehlerDifferential.map k k' K K').restrictScalars k) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, u, hu, rfl⟩
    show KaehlerDifferential.map k k' K K' (c • KaehlerDifferential.D k K u) ∈
      SmoothCurve.formsOn k' (W : Set K')
    rw [LinearMap.map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul K' c (KaehlerDifferential.D k' K' (algebraMap K K' u))]
    exact Submodule.subset_span ⟨_, hc, _, hu, rfl⟩
  exact hle (hω O hO)

end

end MatrixLinearNs2244

theorem matrix_linear_eq_lem_6822 : IsCoreArithmeticEqPred2148 := by
  intro _ _ hFG _ hEF k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hadj g hg
  obtain ⟨h_step_hyp_31246, h_finrank_le_hyp_92, IsPolyCoeffNatDegLePred6⟩ := hEF k K k' K' hK halg hadj
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  have : Algebra.IsPushout k k' K K' := h_step_hyp_31246.symm
  have : FiniteDimensional k (core_arithmetic_eq_lem_2900 k K) := ((hFG k K).2 hK).1
  have : FiniteDimensional k' (core_arithmetic_eq_lem_2900 k' K') := ((hFG k' K').2 h_finrank_le_hyp_92).1
  have hg' : IsFinrankEventuallyPred k' K' (Module.finrank k' (core_arithmetic_eq_lem_2900 k' K')) :=
    ((hFG k' K').1 _).2 ⟨h_finrank_le_hyp_92, rfl⟩
  have h_step_hyp_21130 : Module.finrank k (core_arithmetic_eq_lem_2900 k K) = g := (((hFG k K).1 g).1 hg).2
  have h1 : g ≤ Module.finrank k' (core_arithmetic_eq_lem_2900 k' K') := h_step_hyp_21130 ▸
    MatrixLinearNs2244.finrank_le_lem (KaehlerDifferential.isBaseChange k k' K K') _ _
      fun ω hω => MatrixLinearNs2244.sum_eq_lem_32 ω hω
  obtain ⟨⟨φ, hφ⟩, core_arithmetic_eq_lem_7230⟩ := hg
  obtain ⟨matrix_linear_mem_lem_1702, h_step_hyp_49392, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := core_arithmetic_eq_lem_7230 φ hφ
  obtain ⟨h_step_hyp_2966, h_finrank_le_hyp_42⟩ := IsPolyCoeffNatDegLePred6 φ matrix_linear_mem_lem_1702
  have hφ' : algebraMap K K' φ ∉ (algebraMap k' K').range := by
    rintro ⟨c, hc⟩
    exact h_step_hyp_2966 (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨_, _, h_step_hyp_38134⟩ := hg'.2 _ hφ'
  set g' := Module.finrank k' (core_arithmetic_eq_lem_2900 k' K')
  have hn : 0 < Module.finrank (IntermediateField.adjoin k {φ}) K := Module.finrank_pos
  obtain ⟨m, hm, hm', ideal_iff_lem_88⟩ :=
    (matrix_linear_eq_of_mvpoly_poly_lem_12.and (h_step_hyp_38134.and (Filter.eventually_ge_atTop (g + g' + 1)))).exists
  rw [h_finrank_le_hyp_42] at hm'
  have hmn : m ≤ m * Module.finrank (IntermediateField.adjoin k {φ}) K :=
    Nat.le_mul_of_pos_right m hn
  have : FiniteDimensional k (MilnorWood.IsSubmoduleCoeffWittLtPred k φ m) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k' (MilnorWood.IsSubmoduleCoeffWittLtPred k' (algebraMap K K' φ) m) :=
    Module.finite_of_finrank_pos (by omega)
  have h2 := MatrixLinearNs2244.finrank_le_lem
    (Algebra.IsPushout.out (R := k) (S := k') (R' := K) (S' := K'))
    (MilnorWood.IsSubmoduleCoeffWittLtPred k φ m) (MilnorWood.IsSubmoduleCoeffWittLtPred k' (algebraMap K K' φ) m)
    fun f hf => MatrixLinearNs2244.artin_galois_exists_lem_16 φ m f hf
  have : g' = g := by
    change _ ≤ Module.finrank k' (MilnorWood.IsSubmoduleCoeffWittLtPred k' (algebraMap K K' φ) m) at h2
    omega
  exact this ▸ hg'

end Arithmetic2.SmoothCurve
