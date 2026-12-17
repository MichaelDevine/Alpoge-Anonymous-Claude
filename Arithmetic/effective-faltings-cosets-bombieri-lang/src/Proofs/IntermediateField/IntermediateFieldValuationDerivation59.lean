module
public import Proofs.General.AuxLemmas1160
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehler19
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation49
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq34
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule11

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField AuxNs3019.AuxNs6255 aux_sym_5167.aux_sym_9420

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem of_subalgebra_lem_53 {S : Subalgebra k K} {z : K} (hz : z ∈ S) : IsIntegral S z :=
  isIntegral_algebraMap (R := S) (x := (⟨z, hz⟩ : S))

theorem lt_of_alg_hom_lem_11 (𝓑 : AuxNs143 k K) {O : ValuationSubring K}
    (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) {u : K} (hu : u ∈ O) :
    O.valuation (𝓑.t * 𝓑.D u) < 1 := by
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have aux_sym_6778 := 𝓑.transcendental
  have aux_sym_9449 : 𝓑.t ≠ 0 := aux_sym_6778.ne_zero
  obtain ⟨π, hπ⟩ := aux_lem_8151 k K 𝓑.t aux_sym_6778 hfin O hO ⟨𝓑.t, ht⟩
  have h_step_36470 : Transcendental k π := AuxNs6054.aux_lem_15054 hO hπ
  have h_step_40043 : FiniteDimensional k⟮π⟯ K := AuxNs3611.aux_lem_497 aux_sym_6778 hfin h_step_36470
  have h_step_40733 : Transcendental k 𝓑.t⁻¹ := fun h => aux_sym_6778 (IsAlgebraic.inv_iff.1 h)
  have h_step_46080 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [AuxNs2195.aux_eq_lem_5905]; exact hfin
  have h_step_33697 : 𝓑.t⁻¹ ∈ O := (O.mem_or_inv_mem 𝓑.t).resolve_left ht
  have hylt : O.valuation 𝓑.t⁻¹ < 1 := by
    have h1 : 1 < O.valuation 𝓑.t := by
      by_contra h
      exact ht ((O.valuation_le_one_iff _).1 (not_lt.1 h))
    exact (Valuation.one_lt_val_iff _ aux_sym_9449).1 h1
  have aux_sym_3171 : aux_decl_277 k K 𝓑.t⁻¹ X O := ⟨hO, h_step_33697, by rwa [aeval_X]⟩
  have h_step_5122 := (aux_lem_11471 aux_lem_17812 k K 𝓑.t⁻¹ X O π h_step_40733 h_step_46080 irreducible_X aux_sym_3171 hπ).1
  have h_step_32482 := aux_sym_7555.kaehler_eq_lem_7 aux_sym_6778
    (aux_sym_7555.kaehler_ne_zero_lem_3 h_step_36470).1 u
  have h_step_21017 := aux_sym_7555.kaehler_eq_lem_7 aux_sym_6778
    (aux_sym_7555.kaehler_ne_zero_lem_3 h_step_40733).1 π
  have hau := aux_lem_17812 k K 𝓑.t aux_sym_6778 hfin O π hO hπ u hu
  set a := auxDef_3016 k K π u
  set b := auxDef_3016 k K 𝓑.t⁻¹ π
  have e1 : 𝓑.D u = a * 𝓑.D π := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential h_step_32482
  have e2 : 𝓑.D π = b * 𝓑.D 𝓑.t⁻¹ := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential h_step_21017
  have aux_sym_7858 : 𝓑.D 𝓑.t⁻¹ = -(𝓑.t ^ 2)⁻¹ := by
    rw [Derivation.leibniz_inv, 𝓑.fld_969, smul_eq_mul, mul_one, inv_pow]
  have hw : -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) ∈ O := O.neg_mem _ (O.mul_mem _ _ hau h_step_5122)
  have heq : 𝓑.t * 𝓑.D u = π * -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) := by
    rw [e1, e2, aux_sym_7858, aeval_X]
    field_simp [hπ.2.1]
  have hmem : 𝓑.t * 𝓑.D u ∈ O := heq ▸ O.mul_mem _ _ hπ.1 hw
  exact (hπ.2.2 _ hmem).2 ⟨_, hw, heq⟩

theorem lt_of_alg_hom_lem_2 (𝓑 : AuxNs143 k K) {s : K} (hs : AuxNs19 k 𝓑.t s)
    {O : ValuationSubring K} (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) :
    O.valuation (𝓑.t * s) < 1 := by
  let lam : Ω[K⁄k] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have aux_sym_6910 : lam (s • KaehlerDifferential.D k K 𝓑.t) = s := by simp [lam, 𝓑.fld_969]
  suffices h : ∀ w ∈ Submodule.span k
      {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}, O.valuation (𝓑.t * lam w) < 1 by
    have := h _ (AuxNs2195.kaehler_submodule_eq_of_alg_hom_lem hs O hO)
    rwa [aux_sym_6910] at this
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D k K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, mul_left_comm, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 hc
    calc _ ≤ 1 * O.valuation (𝓑.t * 𝓑.D u) := by gcongr
      _ < 1 := by simpa using lt_of_alg_hom_lem_11             𝓑 hO ht hu
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, mul_add]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_left_comm, map_mul]
    have h1 : O.valuation (algebraMap k K c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
    calc _ ≤ 1 * O.valuation (𝓑.t * lam z) := by gcongr
      _ < 1 := by simpa using hz

theorem lin_indep_lem_15 (𝓑 : AuxNs143 k K) :
    LinearIndependent k fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2 :=
  linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K)
    (AuxNs2195.lin_indep_lem_21 𝓑.transcendental) 𝓑.ω.linearIndependent

theorem aux_eq_lem_11408 (𝓑 : AuxNs143 k K) (hsub : Subsingleton 𝓑.AuxNs73) {l l' : Fin (𝓑.m + 1)}
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hd : 𝓑.d l ≠ 1) (hd' : 𝓑.d l' ≠ 1) : l = l' := by
  have h1 := 𝓑.d_pos l hl
  have h2 := 𝓑.d_pos l' hl'
  have := Subsingleton.elim (α := 𝓑.AuxNs73) ⟨l, ⟨0, by omega⟩⟩ ⟨l', ⟨0, by omega⟩⟩
  exact congrArg Sigma.fst this

def auxDef_12374 (𝓑 : AuxNs143 k K) (l : Fin (𝓑.m + 1)) : ℕ × Fin (𝓑.m + 1) :=
  if l = 0 then (1, 0) else if 𝓑.d l = 1 then (0, l) else (0, 0)

theorem aux_injective_lem_208 (𝓑 : AuxNs143 k K) (hsub : Subsingleton 𝓑.AuxNs73) : Function.Injective (auxDef_12374 𝓑) := by
  intro l l' h
  unfold auxDef_12374 at h
  by_cases h0 : l = 0 <;> by_cases h_step_51736 : l' = 0 <;> by_cases h1 : 𝓑.d l = 1 <;> by_cases h_step_48525 : 𝓑.d l' = 1 <;>
    simp_all [Prod.ext_iff]
  all_goals first
    | exact aux_eq_lem_11408 𝓑 hsub h0 h_step_51736 h1 h_step_48525
    | exact (h0 h.symm).elim
    | exact (h_step_51736 h).elim
    | skip

theorem aux_lem_32179 (𝓑 : AuxNs143 k K) (hsub : Subsingleton 𝓑.AuxNs73) :
    ∃ φ : Fin (Module.finrank k⟮𝓑.t⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = 𝓑.t) ∧ ∀ i,
      IsIntegral (Algebra.adjoin k {𝓑.t}) (φ i) ∧ IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (φ i / 𝓑.t) := by
  have hr : Module.finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have aux_sym_9449 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  let F : ℕ × Fin (𝓑.m + 1) → K := fun p => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2
  have aux_sym_1515 : ∀ l, F (auxDef_12374 𝓑 l) = if l = 0 then 𝓑.t else if 𝓑.d l = 1 then 𝓑.ω l else 1 := by
    intro l
    unfold auxDef_12374
    split_ifs <;> simp [F, Algebra.smul_def, 𝓑.fld_2087]
  refine ⟨F ∘ auxDef_12374 𝓑 ∘ Fin.cast hr, ?_, ⟨Fin.cast hr.symm 0, ?_⟩, fun i => ?_⟩
  · exact ((lin_indep_lem_15 𝓑).comp _ (aux_injective_lem_208 𝓑 hsub)).comp _ (Fin.cast_injective hr)
  · simp [aux_sym_1515]
  · simp only [Function.comp_apply, aux_sym_1515]
    set l := Fin.cast hr i
    split_ifs with h0 h1
    · exact ⟨of_subalgebra_lem_53 (Algebra.self_mem_adjoin_singleton k _), by rw [div_self aux_sym_9449]; exact isIntegral_one⟩
    · refine ⟨AuxNs2195.aux_lem_28128 𝓑 l, ?_⟩
      have := AuxNs2195.aux_lem_32753 𝓑 l
      rwa [h1, pow_one] at this
    · exact ⟨isIntegral_one, by rw [one_div]; exact of_subalgebra_lem_53 (Algebra.self_mem_adjoin_singleton k _)⟩

theorem aux_lem_21862 : auxDef_4586 := by
  intro _ hSE aux_sym_812 h_step_49295 k K _ _ _ _ x hx hfin hconst
  obtain ⟨𝓑, rfl, aux_sym_4595⟩ := hSE k K ⟨⟨x, hx, hfin⟩, hconst⟩ x hx
  by_cases hsub : Subsingleton 𝓑.AuxNs73
  · exact Or.inl (aux_lem_32179 𝓑 hsub)
  · obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.1 hsub).exists_pair_ne
    have hinj : Function.Injective ![a, b] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    refine Or.inr ⟨𝓑.s ∘ ![a, b], (h_step_49295 k K 𝓑).1.comp _ hinj, fun i => ⟨?_, fun O hO ht => ?_⟩⟩
    · exact (aux_sym_812 k K 𝓑.t _ 𝓑.transcendental hfin).1
        fun O hO _ => AuxNs2195.kaehler_submodule_eq_of_alg_hom_lem (aux_sym_4595 _) O hO
    · exact lt_of_alg_hom_lem_2 𝓑 (aux_sym_4595 _) hO ht

end aux_sym_5167.AuxNs288.AuxNs2543
