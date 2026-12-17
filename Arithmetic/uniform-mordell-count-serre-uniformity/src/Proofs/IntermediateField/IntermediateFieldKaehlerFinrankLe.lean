import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace IntermediateFieldKaehlerNs2

open Module IntermediateField

theorem finrank_le_lem {k k' M M' : Type} [Field k] [Field k'] [Algebra k k'] [AddCommGroup M]
    [Module k M] [AddCommGroup M'] [Module k M'] [Module k' M'] [IsScalarTower k k' M']
    {ε : M →ₗ[k] M'} (h : IsBaseChange k' ε) (N : Submodule k M) (N' : Submodule k' M')
    [FiniteDimensional k N] [FiniteDimensional k' N'] (hN : ∀ x ∈ N, ε x ∈ N') :
    finrank k N ≤ finrank k' N' := by
  classical
  let b := Module.finBasis k N
  let v : Fin (finrank k N) → M := fun i => (b i : M)
  have aux_sym_6589 : LinearIndependent k v := b.linearIndependent.map' N.subtype N.ker_subtype
  have hs : LinearIndepOn k id (Set.range v) := (linearIndepOn_id_range_iff aux_sym_6589.injective).2 aux_sym_6589
  let B := Basis.extend hs
  let B' := IsBaseChange.basis B h
  let j : Fin (finrank k N) → hs.extend (Set.subset_univ _) :=
    fun i => ⟨v i, hs.subset_extend (Set.subset_univ _) ⟨i, rfl⟩⟩
  have hj : Function.Injective j := fun a c hac =>
    aux_sym_6589.injective (by have h' := congrArg Subtype.val hac; exact h')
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

theorem aux_sym_208 (x y : K) (hy : y ∈ Algebra.adjoin k {x}) :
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
  toFun y := ⟨algebraMap K K' y, aux_sym_208 x y.1 y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem aux_decl_440 (x f : K) (x' : K') (hx : algebraMap K K' x = x')
    (hf : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k' {x'}) (algebraMap K K' f) := by
  subst hx
  refine IsIntegral.map_of_comp_eq (hom (k := k) (k' := k') x) (algebraMap K K') ?_ hf
  ext y
  rfl

theorem aux_sym_308 (φ : K) (m : ℕ) (f : K) (hf : f ∈ aux_sym_7962.aux_sym_1962 k φ m) :
    algebraMap K K' f ∈ aux_sym_7962.aux_sym_1962 k' (algebraMap K K' φ) m := by
  have : aux_sym_7962.aux_sym_1962 k φ m ≤
      ((aux_sym_7962.aux_sym_1962 k' (algebraMap K K' φ) m).restrictScalars k).comap
        (IsScalarTower.toAlgHom k K K').toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨h1, h2⟩
    refine Submodule.subset_span ⟨aux_decl_440 φ y _ rfl h1, ?_⟩
    have := aux_decl_440 (k := k) (k' := k') φ⁻¹ (y / φ ^ m) _ (map_inv₀ (algebraMap K K') φ) h2
    rwa [map_div₀, map_pow] at this
  exact this hf

theorem aux_sym_198 (ω : Ω[K⁄k]) (hω : ω ∈ aux_decl_512 k K) :
    KaehlerDifferential.map k k' K K' ω ∈ aux_decl_512 k' K' := by
  simp only [aux_decl_512, Submodule.mem_iInf] at hω ⊢
  intro W hW
  let O := W.comap (algebraMap K K')
  have hO : ∀ c : k, algebraMap k K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k k' K']
    exact hW _
  have hle : AuxNs2369.submoduleDef_49 k (O : Set K) ≤
      ((AuxNs2369.submoduleDef_49 k' (W : Set K')).restrictScalars k).comap
        ((KaehlerDifferential.map k k' K K').restrictScalars k) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, u, hu, rfl⟩
    show KaehlerDifferential.map k k' K K' (c • KaehlerDifferential.D k K u) ∈
      AuxNs2369.submoduleDef_49 k' (W : Set K')
    rw [LinearMap.map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul K' c (KaehlerDifferential.D k' K' (algebraMap K K' u))]
    exact Submodule.subset_span ⟨_, hc, _, hu, rfl⟩
  exact hle (hω O hO)

end

end IntermediateFieldKaehlerNs2

theorem aux_lem_15989 : auxDef_10185 := by
  intro _ _ hFG _ hEF k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hadj g hg
  obtain ⟨h_step_27571, h_step_29833, aux_sym_8921⟩ := hEF k K k' K' hK halg hadj
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  have : Algebra.IsPushout k k' K K' := h_step_27571.symm
  have : FiniteDimensional k (aux_decl_512 k K) := ((hFG k K).2 hK).1
  have : FiniteDimensional k' (aux_decl_512 k' K') := ((hFG k' K').2 h_step_29833).1
  have hg' : auxDef_11259 k' K' (Module.finrank k' (aux_decl_512 k' K')) :=
    ((hFG k' K').1 _).2 ⟨h_step_29833, rfl⟩
  have h_step_18697 : Module.finrank k (aux_decl_512 k K) = g := (((hFG k K).1 g).1 hg).2
  have h1 : g ≤ Module.finrank k' (aux_decl_512 k' K') := h_step_18697 ▸
    IntermediateFieldKaehlerNs2.finrank_le_lem (KaehlerDifferential.isBaseChange k k' K K') _ _
      fun ω hω => IntermediateFieldKaehlerNs2.aux_sym_198 ω hω
  obtain ⟨⟨φ, hφ⟩, aux_sym_3246⟩ := hg
  obtain ⟨aux_sym_6778, h_step_43723, aux_sym_398⟩ := aux_sym_3246 φ hφ
  obtain ⟨h_step_2570, h_step_13311⟩ := aux_sym_8921 φ aux_sym_6778
  have hφ' : algebraMap K K' φ ∉ (algebraMap k' K').range := by
    rintro ⟨c, hc⟩
    exact h_step_2570 (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨_, _, h_step_33668⟩ := hg'.2 _ hφ'
  set g' := Module.finrank k' (aux_decl_512 k' K')
  have hn : 0 < Module.finrank (IntermediateField.adjoin k {φ}) K := Module.finrank_pos
  obtain ⟨m, hm, hm', aux_sym_6613⟩ :=
    (aux_sym_398.and (h_step_33668.and (Filter.eventually_ge_atTop (g + g' + 1)))).exists
  rw [h_step_13311] at hm'
  have hmn : m ≤ m * Module.finrank (IntermediateField.adjoin k {φ}) K :=
    Nat.le_mul_of_pos_right m hn
  have : FiniteDimensional k (aux_sym_7962.aux_sym_1962 k φ m) :=
    Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k' (aux_sym_7962.aux_sym_1962 k' (algebraMap K K' φ) m) :=
    Module.finite_of_finrank_pos (by omega)
  have h2 := IntermediateFieldKaehlerNs2.finrank_le_lem
    (Algebra.IsPushout.out (R := k) (S := k') (R' := K) (S' := K'))
    (aux_sym_7962.aux_sym_1962 k φ m) (aux_sym_7962.aux_sym_1962 k' (algebraMap K K' φ) m)
    fun f hf => IntermediateFieldKaehlerNs2.aux_sym_308 φ m f hf
  have : g' = g := by
    change _ ≤ Module.finrank k' (aux_sym_7962.aux_sym_1962 k' (algebraMap K K' φ) m) at h2
    omega
  exact this ▸ hg'

end aux_sym_5167.AuxNs2369
