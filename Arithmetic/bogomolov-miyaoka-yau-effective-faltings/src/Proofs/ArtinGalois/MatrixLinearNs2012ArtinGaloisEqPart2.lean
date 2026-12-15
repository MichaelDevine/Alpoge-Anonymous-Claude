import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.SchemesCurves.SchemesCurvesNs522PolynomialRingsIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SchemesCurvesNs522

namespace ArtinGaloisNs246

theorem artin_galois_eq_lem_54 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : IsSurjIffPred 𝒰 ℓ) (a b : ∀ k, L k) : ℓ a / ℓ b = ℓ (a / b) := by
  by_cases z : ℓ b = 0
  · rw [z, div_zero, eq_comm, h.2]
    exact ((h.2 b).1 z).mono fun k e => by rw [Pi.div_apply, e, div_zero]
  · rw [div_eq_iff z, ← map_mul, SchemesCurvesNs528.polynomial_rings_iff_of_mvpoly_poly_lem h]
    rw [h.2, ← Ultrafilter.eventually_not] at z
    exact z.mono fun k e => (div_mul_cancel₀ _ e).symm

theorem core_arithmetic_eq_of_inj_lem_68 {K Ω : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field Ω] [Algebra K Ω]
    (δ : Derivation K Ω Ω) (M : IntermediateField K Ω) [CoreArithmeticNs2252 K M] (t : M) (tt : Transcendental K t) :
    ∃ d : Derivation K M M, ∀ z : M, δ z = δ t * d z := by
  have f2 := separable_exists_lem_6 tt
  have bij := (core_arithmetic_eq_lem_13762.val_fld_3932 K M ⟨t, tt, f2⟩).2.2 t ⟨tt, inferInstance⟩
  let ε := LinearEquiv.ofBijective (LinearMap.toSpanSingleton M _ (D K M t)) bij
  refine ⟨ε.symm.toLinearMap.compDer (D K M), fun z => ?_⟩
  have := congrArg (δ.compAlgebraMap M).liftKaehlerDifferential (ε.apply_symm_apply (D K M z))
  rw [show ∀ c, ε c = c • D K M t from fun _ => rfl, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at this
  exact this.symm.trans (mul_comm _ _)

theorem tensorLiouvilleDef_6 {Ω : Type} [Field Ω] {μ ν v c a b : Ω} {k : ℕ} (m : μ ≠ 0) (n : ν ≠ 0) :
    (v / c) ^ k * b / a = (μ * v / c) ^ k * (ν * b) / (μ ^ k * ν * a) := by
  rw [← mul_div_mul_left ((v / c) ^ k * b) a (mul_ne_zero (pow_ne_zero k m) n), mul_div_assoc μ, mul_pow]
  ring

end ArtinGaloisNs246

open ArtinGaloisNs246 SchemesCurvesNs528 in
theorem artin_galois_eq_lem_2884 (h : WittSubspaceStruct144) : MatrixLinearNs2012.IsWittSubspaceIffPred14 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M Φ d S core top
  obtain ⟨δ, hδ⟩ := h.val_fld_1952 𝒰 E L K Ω e ℓ he hl hψ d
  obtain ⟨T, lim, artinGaloisDef_970, matrix_linear_le_lem_412⟩ := h.val_fld_2072 𝒰 E L K Ω e ℓ he hl hψ Φ d δ S hδ
  obtain ⟨O, u, N, h_mem_hyp_4180, hO⟩ := h.val_fld_3334 Φ _ T.smooth
  obtain ⟨x, x1, x0, -, s, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := hO K Ω δ T h_mem_hyp_4180
  obtain ⟨x, rfl⟩ := hl.1 x
  have xM : ℓ x ∈ M := core.bounded N x (by
    filter_upwards [(lim.1 O).1 h_mem_hyp_4180, (lim.2 _ _).1 x1] with n a b
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, -⟩ := hO _ _ _ (S n) a
    obtain rfl := matrix_linear_eq_of_mvpoly_poly_lem_8 b core_arithmetic_le_lem_1694
    rw [finrank_deg_eq_lem_2 (h.val_fld_106 _ _ _ _ y2).1, Nat.cast_le]
    exact (h_val_hyp_172 (top n)).2)
  have := core.fn
  obtain ⟨d₀, hd⟩ := core_arithmetic_eq_of_inj_lem_68 δ M ⟨_, xM⟩
    ((transcendental_algebraMap_iff (algebraMap M Ω).injective).1 (h.val_fld_106 K Ω δ _ x0).1)
  have sM : (s : Set Ω) ⊆ M := fun z hz => core.closed z ((core_arithmetic_le_lem_306 z hz).ringHom_of_comp_eq
    (inclusion (adjoin_simple_le_iff.2 xM)).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl)
  obtain ⟨R, ν, n0, submoduleDef_132, polynomialRingsDef_984⟩ := h.val_fld_4894 K Ω Φ δ T M d₀ _ (core_arithmetic_le_lem_5916.trans (adjoin_le_iff.2 sM)) hd
  refine ⟨d₀, R, fun i => ⟨?_, fun j v c v' c' core_arithmetic_eq_lem_15176 hc => ?_⟩⟩
  · rw [Ultrafilter.eventually_not, ← hl.2, ← artinGaloisDef_970, submoduleDef_132]
    simp [x0, n0]
  · push_cast
    rw [tensorLiouvilleDef_6 x0 n0, ← hd, ← submoduleDef_132, ← polynomialRingsDef_984, artinGaloisDef_970, matrix_linear_le_lem_412, core_arithmetic_eq_lem_15176, hc, hδ, artin_galois_eq_lem_54 hl, ← map_pow, ← map_mul, artin_galois_eq_lem_54 hl]
    rfl

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
