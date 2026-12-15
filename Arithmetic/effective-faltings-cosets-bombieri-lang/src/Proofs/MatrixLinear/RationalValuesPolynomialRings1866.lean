module
public import Proofs.CoreArithmetic.RationalValuesCoreArithmeticEqPart2
public import Proofs.MatrixLinear.CurvesLinIndep78
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGalois2
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisEqPart3
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGalois4

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField Corollaries.Curves Arithmetic2.CoreArithmeticNs3454

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem polynomial_rings_prop_lem_1866 {S : Subalgebra k K} {z : K} (hz : z ∈ S) : IsIntegral S z :=
  isIntegral_algebraMap (R := S) (x := (⟨z, hz⟩ : S))

theorem val_lt_lem_90 (𝓑 : CombinatoricsGraphNs10 k K) {O : ValuationSubring K}
    (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) {u : K} (hu : u ∈ O) :
    O.valuation (𝓑.t * 𝓑.D u) < 1 := by
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have matrix_linear_mem_lem_1702 := 𝓑.transcendental
  have matrix_linear_exists_lem_1318 : 𝓑.t ≠ 0 := matrix_linear_mem_lem_1702.ne_zero
  obtain ⟨π, hπ⟩ := abs_eq_lem_396 k K 𝓑.t matrix_linear_mem_lem_1702 hfin O hO ⟨𝓑.t, ht⟩
  have h_step_hyp_41316 : Transcendental k π := ArtinGaloisNs2790.artin_galois_prop_lem_1470 hO hπ
  have h_finite_hyp_170 : FiniteDimensional k⟮π⟯ K := ArtinGaloisNs1610.artin_galois_finite_lem matrix_linear_mem_lem_1702 hfin h_step_hyp_41316
  have h_step_hyp_46142 : Transcendental k 𝓑.t⁻¹ := fun h => matrix_linear_mem_lem_1702 (IsAlgebraic.inv_iff.1 h)
  have h_finite_hyp_192 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [MatrixLinearNs868.artin_galois_eq_lem_3652]; exact hfin
  have h_mem_hyp_2612 : 𝓑.t⁻¹ ∈ O := (O.mem_or_inv_mem 𝓑.t).resolve_left ht
  have hylt : O.valuation 𝓑.t⁻¹ < 1 := by
    have h1 : 1 < O.valuation 𝓑.t := by
      by_contra h
      exact ht ((O.valuation_le_one_iff _).1 (not_lt.1 h))
    exact (Valuation.one_lt_val_iff _ matrix_linear_exists_lem_1318).1 h1
  have val_fld_1804 : IsPolynomialRingsEqPred4 k K 𝓑.t⁻¹ X O := ⟨hO, h_mem_hyp_2612, by rwa [aeval_X]⟩
  have h_sum_eq_zero_hyp := (artin_galois_eq_lem_3524 artin_galois_eq_lem_5558 k K 𝓑.t⁻¹ X O π h_step_hyp_46142 h_finite_hyp_192 irreducible_X val_fld_1804 hπ).1
  have h_step_hyp_36800 := ArtinGaloisNs2198.artin_galois_eq_lem_3784 matrix_linear_mem_lem_1702
    (ArtinGaloisNs2198.artin_galois_eq_lem_7846 h_step_hyp_41316).1 u
  have h_eq_hyp_3704 := ArtinGaloisNs2198.artin_galois_eq_lem_3784 matrix_linear_mem_lem_1702
    (ArtinGaloisNs2198.artin_galois_eq_lem_7846 h_step_hyp_46142).1 π
  have hau := artin_galois_eq_lem_5558 k K 𝓑.t matrix_linear_mem_lem_1702 hfin O π hO hπ u hu
  set a := mvpolyPolyDerivDef_20 k K π u
  set b := mvpolyPolyDerivDef_20 k K 𝓑.t⁻¹ π
  have e1 : 𝓑.D u = a * 𝓑.D π := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential h_step_hyp_36800
  have e2 : 𝓑.D π = b * 𝓑.D 𝓑.t⁻¹ := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential h_eq_hyp_3704
  have matrix_linear_eq_lem_9940 : 𝓑.D 𝓑.t⁻¹ = -(𝓑.t ^ 2)⁻¹ := by
    rw [Derivation.leibniz_inv, 𝓑.prop_fld_716, smul_eq_mul, mul_one, inv_pow]
  have hw : -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) ∈ O := O.neg_mem _ (O.mul_mem _ _ hau h_sum_eq_zero_hyp)
  have heq : 𝓑.t * 𝓑.D u = π * -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) := by
    rw [e1, e2, matrix_linear_eq_lem_9940, aeval_X]
    field_simp [hπ.2.1]
  have hmem : 𝓑.t * 𝓑.D u ∈ O := heq ▸ O.mul_mem _ _ hπ.1 hw
  exact (hπ.2.2 _ hmem).2 ⟨_, hw, heq⟩

theorem val_lt_lem_22 (𝓑 : CombinatoricsGraphNs10 k K) {s : K} (hs : LinearRecurrenceNs k 𝓑.t s)
    {O : ValuationSubring K} (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) :
    O.valuation (𝓑.t * s) < 1 := by
  let lam : Ω[K⁄k] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have val_fld_4140 : lam (s • KaehlerDifferential.D k K 𝓑.t) = s := by simp [lam, 𝓑.prop_fld_716]
  suffices h : ∀ w ∈ Submodule.span k
      {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}, O.valuation (𝓑.t * lam w) < 1 by
    have := h _ (MatrixLinearNs868.submodule_abs_exists_lem_28 hs O hO)
    rwa [val_fld_4140] at this
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D k K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, mul_left_comm, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 hc
    calc _ ≤ 1 * O.valuation (𝓑.t * 𝓑.D u) := by gcongr
      _ < 1 := by simpa using val_lt_lem_90             𝓑 hO ht hu
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, mul_add]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_left_comm, map_mul]
    have h1 : O.valuation (algebraMap k K c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
    calc _ ≤ 1 * O.valuation (𝓑.t * lam z) := by gcongr
      _ < 1 := by simpa using hz

theorem matrix_linear_eq_of_lin_indep_lem_12 (𝓑 : CombinatoricsGraphNs10 k K) :
    LinearIndependent k fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2 :=
  linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K)
    (MatrixLinearNs868.matrix_linear_eq_of_lin_indep_lem_16 𝓑.transcendental) 𝓑.ω.linearIndependent

theorem matrix_linear_eq_lem_9696 (𝓑 : CombinatoricsGraphNs10 k K) (hsub : Subsingleton 𝓑.WittSubspaceNs16) {l l' : Fin (𝓑.m + 1)}
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hd : 𝓑.d l ≠ 1) (hd' : 𝓑.d l' ≠ 1) : l = l' := by
  have h1 := 𝓑.d_pos l hl
  have h2 := 𝓑.d_pos l' hl'
  have := Subsingleton.elim (α := 𝓑.WittSubspaceNs16) ⟨l, ⟨0, by omega⟩⟩ ⟨l', ⟨0, by omega⟩⟩
  exact congrArg Sigma.fst this

def injDef_132 (𝓑 : CombinatoricsGraphNs10 k K) (l : Fin (𝓑.m + 1)) : ℕ × Fin (𝓑.m + 1) :=
  if l = 0 then (1, 0) else if 𝓑.d l = 1 then (0, l) else (0, 0)

theorem finrank_inj_abs_exists_lem (𝓑 : CombinatoricsGraphNs10 k K) (hsub : Subsingleton 𝓑.WittSubspaceNs16) : Function.Injective (injDef_132 𝓑) := by
  intro l l' h
  unfold injDef_132 at h
  by_cases h0 : l = 0 <;> by_cases h_deriv_hyp_28 : l' = 0 <;> by_cases h1 : 𝓑.d l = 1 <;> by_cases h_eq_hyp_8490 : 𝓑.d l' = 1 <;>
    simp_all [Prod.ext_iff]
  all_goals first
    | exact matrix_linear_eq_lem_9696 𝓑 hsub h0 h_deriv_hyp_28 h1 h_eq_hyp_8490
    | exact (h0 h.symm).elim
    | exact (h_deriv_hyp_28 h).elim
    | skip

theorem coeff_eq_zero_lem_342 (𝓑 : CombinatoricsGraphNs10 k K) (hsub : Subsingleton 𝓑.WittSubspaceNs16) :
    ∃ φ : Fin (Module.finrank k⟮𝓑.t⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = 𝓑.t) ∧ ∀ i,
      IsIntegral (Algebra.adjoin k {𝓑.t}) (φ i) ∧ IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (φ i / 𝓑.t) := by
  have hr : Module.finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have matrix_linear_exists_lem_1318 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  let F : ℕ × Fin (𝓑.m + 1) → K := fun p => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2
  have zmodDef_48 : ∀ l, F (injDef_132 𝓑 l) = if l = 0 then 𝓑.t else if 𝓑.d l = 1 then 𝓑.ω l else 1 := by
    intro l
    unfold injDef_132
    split_ifs <;> simp [F, Algebra.smul_def, 𝓑.prop_fld_1652]
  refine ⟨F ∘ injDef_132 𝓑 ∘ Fin.cast hr, ?_, ⟨Fin.cast hr.symm 0, ?_⟩, fun i => ?_⟩
  · exact ((matrix_linear_eq_of_lin_indep_lem_12 𝓑).comp _ (finrank_inj_abs_exists_lem 𝓑 hsub)).comp _ (Fin.cast_injective hr)
  · simp [zmodDef_48]
  · simp only [Function.comp_apply, zmodDef_48]
    set l := Fin.cast hr i
    split_ifs with h0 h1
    · exact ⟨polynomial_rings_prop_lem_1866 (Algebra.self_mem_adjoin_singleton k _), by rw [div_self matrix_linear_exists_lem_1318]; exact isIntegral_one⟩
    · refine ⟨MatrixLinearNs868.submodule_eq_lem_402 𝓑 l, ?_⟩
      have := MatrixLinearNs868.matrix_linear_prop_lem_2538 𝓑 l
      rwa [h1, pow_one] at this
    · exact ⟨isIntegral_one, by rw [one_div]; exact polynomial_rings_prop_lem_1866 (Algebra.self_mem_adjoin_singleton k _)⟩

theorem matrix_linear_eq_lem_9270 : IsCoreArithmeticEqPred968 := by
  intro _ hSE val_fld_256 h_mem_hyp_3848 k K _ _ _ _ x hx hfin hconst
  obtain ⟨𝓑, rfl, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hSE k K ⟨⟨x, hx, hfin⟩, hconst⟩ x hx
  by_cases hsub : Subsingleton 𝓑.WittSubspaceNs16
  · exact Or.inl (coeff_eq_zero_lem_342 𝓑 hsub)
  · obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.1 hsub).exists_pair_ne
    have hinj : Function.Injective ![a, b] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    refine Or.inr ⟨𝓑.s ∘ ![a, b], (h_mem_hyp_3848 k K 𝓑).1.comp _ hinj, fun i => ⟨?_, fun O hO ht => ?_⟩⟩
    · exact (val_fld_256 k K 𝓑.t _ 𝓑.transcendental hfin).1
        fun O hO _ => MatrixLinearNs868.submodule_abs_exists_lem_28 (polynomial_rings_eq_of_mvpoly_poly_lem_560 _) O hO
    · exact val_lt_lem_22 𝓑 (polynomial_rings_eq_of_mvpoly_poly_lem_560 _) hO ht

end Arithmetic2.Deduction.RationalValues
