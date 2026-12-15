module
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs1116
open AlgebraicGeometry CategoryTheory Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

private theorem schemes_curves_prop_lem_184 {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U)) :
    PolynomialRingsNs314 y (V.X.germToFunctionField U s) :=
  ⟨V.X.presheaf.germ U y hy s, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s⟩

private theorem schemes_curves_mem_lem_296 {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U))
    (h : IsUnitAt y (V.X.germToFunctionField U s)) : y ∈ V.X.basicOpen s := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s] at h
  exact (V.X.mem_basicOpen s y hy).2 (schemes_curves_iff_lem_42.1 h)

private theorem schemes_curves_eq_lem_844 {U U' : V.X.Opens} [Nonempty U] [Nonempty U'] (i : U' ≤ U) (s : Γ(V.X, U)) :
    V.X.germToFunctionField U' (V.X.presheaf.map (homOfLE i).op s) = V.X.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ s

private theorem schemes_curves_mem_lem_186 {U : V.X.Opens} (hU : IsAffineOpen U) [Nonempty U] (s : Γ(V.X, U))
    [Nonempty (V.X.basicOpen s)] (f : V.K) (hf : ∀ y ∈ V.X.basicOpen s, PolynomialRingsNs314 y f) :
    ∃ e : ℕ, ∀ y ∈ U, PolynomialRingsNs314 y (V.X.germToFunctionField U s ^ e * f) := by
  obtain ⟨t, rfl⟩ := (schemes_curves_iff_lem_226 (hU.basicOpen s) f).2 hf
  have := hU.isLocalization_basicOpen s
  obtain ⟨e, a, ha⟩ := IsLocalization.Away.surj s t
  have h := congrArg (V.X.germToFunctionField (V.X.basicOpen s)) ha
  simp only [map_mul, map_pow, RingHom.algebraMap_toAlgebra] at h
  rw [schemes_curves_eq_lem_844, schemes_curves_eq_lem_844] at h
  refine ⟨e, fun y hy => ?_⟩
  rw [mul_comm, h]
  exact schemes_curves_prop_lem_184 hy a

theorem schemes_curves_mem_of_sum_lem_2 (U : V.X.affineOpens) (W : V.X → V.X.Opens) (coeff_ne_zero_of_val_lem : ∃ x, x ∈ U.1)
    (hW : ∀ x ∈ U.1, x ∈ W x) : ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K), (∀ a, x a ∈ U.1) ∧
      (∀ a, ∀ y ∈ U.1, PolynomialRingsNs314 y (g a) ∧ PolynomialRingsNs314 y (c a) ∧ (IsUnitAt y (g a) → y ∈ W (x a))) ∧
      ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → PolynomialRingsNs314 y f) →
        ∃ e : ℕ, ∀ y ∈ U.1, PolynomialRingsNs314 y (g a ^ e * f) := by
  obtain ⟨x₀, hx₀⟩ := coeff_ne_zero_of_val_lem
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have hex : ∀ x : U.1, ∃ s : Γ(V.X, U.1), V.X.basicOpen s ≤ W x ∧ (x : V.X) ∈ V.X.basicOpen s :=
    fun x => hU.exists_basicOpen_le (V := W x) ⟨x, hW x x.2⟩ x.2
  choose σ h_step_hyp_30960 h_step_hyp_32424 using hex
  have h_mem_hyp_2074 : Ideal.span (Set.range σ) = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, h_step_hyp_32424 ⟨y, hy⟩⟩
  obtain ⟨n, c, s, hcs⟩ := Submodule.mem_span_set'.1
    (h_mem_hyp_2074 ▸ Submodule.mem_top : (1 : Γ(V.X, U.1)) ∈ Ideal.span (Set.range σ))
  choose p hp using fun a => (s a).2
  refine ⟨n, fun a => (p a : V.X), fun a => V.X.germToFunctionField U.1 (σ (p a)),
    fun a => V.X.germToFunctionField U.1 (c a), fun a => (p a).2,
    fun a y hy => ⟨schemes_curves_prop_lem_184 hy _, schemes_curves_prop_lem_184 hy _,
      fun hu => h_step_hyp_30960 _ (schemes_curves_mem_lem_296 hy _ hu)⟩, ?_, fun a f hf => ?_⟩
  · have h := congrArg (V.X.germToFunctionField U.1) hcs
    simpa [map_sum, hp, smul_eq_mul] using h
  · have : Nonempty (V.X.basicOpen (σ (p a))) := ⟨⟨_, h_step_hyp_32424 (p a)⟩⟩
    exact schemes_curves_mem_lem_186 hU _ f fun y hy => hf y (V.X.basicOpen_le _ hy) (h_step_hyp_30960 _ hy)

theorem schemes_curves_mem_lem_58 {ι : Type} [Finite ι] {x : V.X} (f : ι → V.K)
    (hf : ∀ i, PolynomialRingsNs314 x (f i)) : ∃ O : V.X.Opens, x ∈ O ∧ ∀ y ∈ O, ∀ i, PolynomialRingsNs314 y (f i) := by
  choose O h_eq_hyp_5250 hO using fun i => schemes_curves_mem_lem_404 (hf i)
  refine ⟨⟨⋂ i, (O i : Set V.X), isOpen_iInter_of_finite fun i => (O i).2⟩, Set.mem_iInter.2 h_eq_hyp_5250,
    fun y hy i => hO i y (Set.mem_iInter.1 hy i)⟩

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs1116
