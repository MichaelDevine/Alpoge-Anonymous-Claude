module
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs2018
open AlgebraicGeometry CategoryTheory aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

variable {k : Type} [Field k] {V : AuxNs4790 k}

private theorem aux_lem_3804 {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U)) :
    AuxNs1037 y (V.X.germToFunctionField U s) :=
  ⟨V.X.presheaf.germ U y hy s, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s⟩

private theorem aux_mem_lem_1900 {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U))
    (h : AuxNs5534 y (V.X.germToFunctionField U s)) : y ∈ V.X.basicOpen s := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s] at h
  exact (V.X.mem_basicOpen s y hy).2 (alg_hom_iff_lem_8.1 h)

private theorem aux_eq_lem_3554 {U U' : V.X.Opens} [Nonempty U] [Nonempty U'] (i : U' ≤ U) (s : Γ(V.X, U)) :
    V.X.germToFunctionField U' (V.X.presheaf.map (homOfLE i).op s) = V.X.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ s

private theorem aux_mem_lem_1069 {U : V.X.Opens} (hU : IsAffineOpen U) [Nonempty U] (s : Γ(V.X, U))
    [Nonempty (V.X.basicOpen s)] (f : V.K) (hf : ∀ y ∈ V.X.basicOpen s, AuxNs1037 y f) :
    ∃ e : ℕ, ∀ y ∈ U, AuxNs1037 y (V.X.germToFunctionField U s ^ e * f) := by
  obtain ⟨t, rfl⟩ := (aux_sym_9764 (hU.basicOpen s) f).2 hf
  have := hU.isLocalization_basicOpen s
  obtain ⟨e, a, ha⟩ := IsLocalization.Away.surj s t
  have h := congrArg (V.X.germToFunctionField (V.X.basicOpen s)) ha
  simp only [map_mul, map_pow, RingHom.algebraMap_toAlgebra] at h
  rw [aux_eq_lem_3554, aux_eq_lem_3554] at h
  refine ⟨e, fun y hy => ?_⟩
  rw [mul_comm, h]
  exact aux_lem_3804 hy a

theorem sum_eq_lem_712 (U : V.X.affineOpens) (W : V.X → V.X.Opens) (aux_sym_8036 : ∃ x, x ∈ U.1)
    (hW : ∀ x ∈ U.1, x ∈ W x) : ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K), (∀ a, x a ∈ U.1) ∧
      (∀ a, ∀ y ∈ U.1, AuxNs1037 y (g a) ∧ AuxNs1037 y (c a) ∧ (AuxNs5534 y (g a) → y ∈ W (x a))) ∧
      ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → AuxNs1037 y f) →
        ∃ e : ℕ, ∀ y ∈ U.1, AuxNs1037 y (g a ^ e * f) := by
  obtain ⟨x₀, hx₀⟩ := aux_sym_8036
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have hex : ∀ x : U.1, ∃ s : Γ(V.X, U.1), V.X.basicOpen s ≤ W x ∧ (x : V.X) ∈ V.X.basicOpen s :=
    fun x => hU.exists_basicOpen_le (V := W x) ⟨x, hW x x.2⟩ x.2
  choose σ h_step_27321 h_step_28580 using hex
  have h_step_26873 : Ideal.span (Set.range σ) = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, h_step_28580 ⟨y, hy⟩⟩
  obtain ⟨n, c, s, hcs⟩ := Submodule.mem_span_set'.1
    (h_step_26873 ▸ Submodule.mem_top : (1 : Γ(V.X, U.1)) ∈ Ideal.span (Set.range σ))
  choose p hp using fun a => (s a).2
  refine ⟨n, fun a => (p a : V.X), fun a => V.X.germToFunctionField U.1 (σ (p a)),
    fun a => V.X.germToFunctionField U.1 (c a), fun a => (p a).2,
    fun a y hy => ⟨aux_lem_3804 hy _, aux_lem_3804 hy _,
      fun hu => h_step_27321 _ (aux_mem_lem_1900 hy _ hu)⟩, ?_, fun a f hf => ?_⟩
  · have h := congrArg (V.X.germToFunctionField U.1) hcs
    simpa [map_sum, hp, smul_eq_mul] using h
  · have : Nonempty (V.X.basicOpen (σ (p a))) := ⟨⟨_, h_step_28580 (p a)⟩⟩
    exact aux_mem_lem_1069 hU _ f fun y hy => hf y (V.X.basicOpen_le _ hy) (h_step_27321 _ hy)

theorem aux_mem_lem_324 {ι : Type} [Finite ι] {x : V.X} (f : ι → V.K)
    (hf : ∀ i, AuxNs1037 x (f i)) : ∃ O : V.X.Opens, x ∈ O ∧ ∀ y ∈ O, ∀ i, AuxNs1037 y (f i) := by
  choose O h_step_30374 hO using fun i => aux_mem_lem_2562 (hf i)
  refine ⟨⟨⋂ i, (O i : Set V.X), isOpen_iInter_of_finite fun i => (O i).2⟩, Set.mem_iInter.2 h_step_30374,
    fun y hy i => hO i y (Set.mem_iInter.1 hy i)⟩

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs2018
