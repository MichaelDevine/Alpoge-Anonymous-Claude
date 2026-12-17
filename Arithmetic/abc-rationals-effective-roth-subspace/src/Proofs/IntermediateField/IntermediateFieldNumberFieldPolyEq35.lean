import Proofs.NumberField.NumberFieldPlacePoly39
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace aux_sym_4781.AuxNs2405.AuxNs5196
open NumberField Module Polynomial Finset

variable {K : Type} [Field K] [NumberField K]

theorem ring_hom_complex_eq_of_finrank_lem {n : ℕ} (σ : K →+* ℂ) (hK : finrank ℚ K = n + 1) :
    ∃ e : Fin (n + 1) ≃ (K →+* ℂ), e 0 = σ := by
  classical
  have hc : Fintype.card (K →+* ℂ) = n + 1 := by rw [NumberField.Embeddings.card K ℂ, hK]
  let e₁ : Fin (n + 1) ≃ (K →+* ℂ) := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨e₁.trans (Equiv.swap (e₁ 0) σ), by simp⟩

def aux_decl_105 {n : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ)) (K₀ : IntermediateField ℚ K) (b : Fin (n + 1)) :
    K₀ →+* ℂ :=
  (e b).comp (algebraMap K₀ K)

open scoped Classical in
def intermediateFieldRingHomComplexDef_3 {n : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ)) (K₀ : IntermediateField ℚ K) (τ : K₀ →+* ℂ) :
    Fin (n + 1) :=
  if h : ∃ b, aux_decl_105 e K₀ b = τ then Classical.choose h else 0

def auxDef_12598 {n : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ)) (K₀ : IntermediateField ℚ K) (b : Fin (n + 1)) :
    Fin (n + 1) :=
  intermediateFieldRingHomComplexDef_3 e K₀ (aux_decl_105 e K₀ b)

theorem eq_of_intermediate_field_ring_hom_lem_5 {n : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ)) (K₀ : IntermediateField ℚ K)
    (b : Fin (n + 1)) :
    aux_decl_105 e K₀ (auxDef_12598 e K₀ b) = aux_decl_105 e K₀ b := by
  have h : ∃ b', aux_decl_105 e K₀ b' = aux_decl_105 e K₀ b := ⟨b, rfl⟩
  unfold auxDef_12598 intermediateFieldRingHomComplexDef_3
  split_ifs with h'
  · exact Classical.choose_spec h'
  · exact absurd h h'

theorem iff_of_intermediate_field_ring_hom_lem {n : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ)) (K₀ : IntermediateField ℚ K)
    (b b' : Fin (n + 1)) :
    auxDef_12598 e K₀ b = auxDef_12598 e K₀ b' ↔ aux_decl_105 e K₀ b = aux_decl_105 e K₀ b' := by
  constructor
  · intro h
    rw [← eq_of_intermediate_field_ring_hom_lem_5 e K₀ b, ← eq_of_intermediate_field_ring_hom_lem_5 e K₀ b', h]
  · intro h
    unfold auxDef_12598
    rw [h]

theorem trace_sum_eq_of_intermediate_field_lem {n : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ)) (K₀ : IntermediateField ℚ K)
    [DecidableEq (K₀ →+* ℂ)] (τ : K₀ →+* ℂ) (y : K) :
    ∑ b ∈ univ.filter (fun b => aux_decl_105 e K₀ b = τ), e b y = τ (Algebra.trace K₀ K y) := by
  let : Algebra K₀ ℂ := τ.toAlgebra
  have key := trace_eq_sum_embeddings (K := K₀) (L := K) (E := ℂ) (x := y)
  rw [RingHom.algebraMap_toAlgebra] at key
  refine Eq.trans ?_ key.symm
  refine Finset.sum_bij (fun b hb => (AlgHom.mk (e b) fun r =>
    DFunLike.congr_fun (mem_filter.1 hb).2 r : K →ₐ[K₀] ℂ)) ?_ ?_ ?_ ?_
  · intro b _
    exact mem_univ _
  · intro b₁ _ b₂ _ h
    refine e.injective (RingHom.ext fun x => ?_)
    exact DFunLike.congr_fun h x
  · intro σ _
    refine ⟨e.symm (σ : K →+* ℂ), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · ext r
      simp only [aux_decl_105, Equiv.apply_symm_apply, RingHom.comp_apply]
      exact σ.commutes r
    · ext x
      change e (e.symm (σ : K →+* ℂ)) x = σ x
      rw [Equiv.apply_symm_apply]
      rfl
  · intro b _
    rfl

theorem of_intermediate_field_trace_lem {n : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ))
    (K₀ : IntermediateField ℚ K) (y : K)
    (hy : Algebra.trace K₀ K y = 0) : finsetSumDef_27 (auxDef_12598 e K₀) fun b => e b y := by
  classical
  intro a
  by_cases h : ∃ b₀, auxDef_12598 e K₀ b₀ = a
  · obtain ⟨b₀, rfl⟩ := h
    have hf : univ.filter (fun b => auxDef_12598 e K₀ b = auxDef_12598 e K₀ b₀) =
        univ.filter (fun b => aux_decl_105 e K₀ b = aux_decl_105 e K₀ b₀) :=
      Finset.filter_congr fun b _ => iff_of_intermediate_field_ring_hom_lem e K₀ b b₀
    rw [hf, trace_sum_eq_of_intermediate_field_lem e K₀ (aux_decl_105 e K₀ b₀) y, hy, map_zero]
  · exact Finset.sum_eq_zero fun b hb => absurd ⟨b, (mem_filter.1 hb).2⟩ h

theorem eq_zero_of_intermediate_field_ring_hom_lem {n : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ))
    (K₀ : IntermediateField ℚ K) (y : K)
    (hy : y ∈ K₀) (h : finsetSumDef_27 (auxDef_12598 e K₀) fun b => e b y) : y = 0 := by
  have h0 := h (auxDef_12598 e K₀ 0)
  have hc : ∀ b ∈ univ.filter (fun b => auxDef_12598 e K₀ b = auxDef_12598 e K₀ 0), e b y = e 0 y := by
    intro b hb
    have hr := (iff_of_intermediate_field_ring_hom_lem e K₀ b 0).1 (mem_filter.1 hb).2
    have := DFunLike.congr_fun hr ⟨y, hy⟩
    exact this
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact absurd h0 (Finset.card_ne_zero.2 ⟨0, mem_filter.2 ⟨mem_univ _, rfl⟩⟩)
  · exact (map_eq_zero (e 0)).1 h0

theorem eq_of_intermediate_field_finrank_lem {n : ℕ} (hK : finrank ℚ K = n + 1) (θ : 𝓞 K)
    (hθ : LinearIndependent ℤ fun a : Fin (n + 1) => θ ^ (a : ℕ)) (K₀ : IntermediateField ℚ K)
    (h : (θ : K) ∈ K₀) : K₀ = ⊤ := by
  have h₁ : LinearIndependent ℤ fun a : Fin (n + 1) => (θ : K) ^ (a : ℕ) := by
    have := hθ.map' (AddMonoidHom.toIntLinearMap (algebraMap (𝓞 K) K).toAddMonoidHom)
      (LinearMap.ker_eq_bot.2 RingOfIntegers.coe_injective)
    simpa [Function.comp_def] using this
  have h₂ : LinearIndependent ℚ fun a : Fin (n + 1) => (θ : K) ^ (a : ℕ) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 h₁
  have h₃ : LinearIndependent ℚ fun a : Fin (n + 1) => (⟨(θ : K) ^ (a : ℕ), pow_mem h _⟩ : K₀) :=
    LinearIndependent.of_comp K₀.val.toLinearMap h₂
  have h₄ := h₃.fintype_card_le_finrank
  rw [Fintype.card_fin] at h₄
  refine IntermediateField.eq_of_le_of_finrank_le le_top ?_
  rw [IntermediateField.finrank_top', hK]
  exact h₄

def AuxNs1833 {n : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ)) (π : Fin (n + 1) → Fin (n + 1)) (B : ℝ) : Set K :=
  {y | IsIntegral ℤ y ∧ y ≠ 0 ∧ (finsetSumDef_27 π fun b => e b y) ∧ ‖fun b => e b y‖ ≤ B}

theorem of_ring_hom_complex_lem_51 {n : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ)) (π : Fin (n + 1) → Fin (n + 1)) (B : ℝ) :
    (AuxNs1833 e π B).Finite := by
  refine (NumberField.Embeddings.finite_of_norm_le K ℂ B).subset fun y hy => ⟨hy.1, fun φ => ?_⟩
  have := (norm_le_pi_norm (fun b => e b y) (e.symm φ)).trans hy.2.2.2
  simpa using this

theorem of_ring_hom_complex_lem_83 {n m : ℕ} (e : Fin (n + 1) ≃ (K →+* ℂ))
    (π : Fin (n + 1) → Fin (n + 1)) (B : ℝ)
    (h_step_3470 : ∀ x, polyPrimeComplexDef m (e 0 x)) (a : K) (ha : a ∈ AuxNs1833 e π B)
    (aux_sym_2099 : ∀ y ∈ AuxNs1833 e π B, ‖fun b => e b a‖ ≤ ‖fun b => e b y‖) : aux_decl_161 m π fun b =>
        e b a where
  integral := ha.1.map (e 0).toIntAlgHom
  conjugate := by
    intro x
    have hmp : minpoly ℚ (e 0 a) = minpoly ℚ a :=
        minpoly.algHom_eq (e 0).toRatAlgHom (e 0).injective a
    have hr := NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ a
    have aux_sym_8036 : minpoly ℚ a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    rw [hmp]
    constructor
    · intro hx
      have hx' : x ∈ (minpoly ℚ a).rootSet ℂ := (mem_rootSet.2 ⟨aux_sym_8036, hx⟩)
      rw [← hr] at hx'
      obtain ⟨φ, hφ⟩ := hx'
      exact ⟨e.symm φ, by simpa using hφ⟩
    · rintro ⟨b, rfl⟩
      have hx' : e b a ∈ (minpoly ℚ a).rootSet ℂ := by
        rw [← hr]
        exact ⟨e b, rfl⟩
      exact (mem_rootSet.1 hx').2
  fibre := ha.2.2.1
  ne := (map_ne_zero (e 0)).2 ha.2.1
  least := by
    intro R h_step_44974 h_step_21731 h_step_43066
    have hy : ∀ b, aeval (e b a) R = e b (aeval a R) := fun b =>
      Polynomial.aeval_algHom_apply (e b).toRatAlgHom a R
    simp only [hy] at h_step_44974 h_step_21731 h_step_43066 ⊢
    by_contra aux_sym_8036
    have hne' : aeval a R ≠ 0 := fun h => aux_sym_8036 (by rw [h, map_zero])
    have hint : IsIntegral ℤ (aeval a R) :=
      (isIntegral_algHom_iff (e 0).toIntAlgHom (e 0).injective).1 h_step_44974
    have hS : aeval a R ∈ AuxNs1833 e π B := ⟨hint, hne', h_step_21731, h_step_43066.le.trans ha.2.2.2⟩
    exact absurd (aux_sym_2099 _ hS) (not_le.2 h_step_43066)
  radical := h_step_3470 a

end aux_sym_4781.AuxNs2405.AuxNs5196
