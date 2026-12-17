import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.Scheme.SchemeIntermediateFieldKaehlerIff

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V Module IntermediateField Filter KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126 aux_sym_5586

namespace IntermediateFieldDerivationNs3

theorem eq_of_ring_hom_lem_4 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : ringHomEventuallyDef 𝒰 ℓ) (a b : ∀ k, L k) : ℓ a / ℓ b = ℓ (a / b) := by
  by_cases z : ℓ b = 0
  · rw [z, div_zero, eq_comm, h.2]
    exact ((h.2 b).1 z).mono fun k e => by rw [Pi.div_apply, e, div_zero]
  · rw [div_eq_iff z, ← map_mul, SchemeIntermediateFieldNs6.aux_iff_lem_34 h]
    rw [h.2, ← Ultrafilter.eventually_not] at z
    exact z.mono fun k e => (div_mul_cancel₀ _ e).symm

theorem aux_lem_17797 {K Ω : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field Ω] [Algebra K Ω]
    (δ : Derivation K Ω Ω) (M : IntermediateField K Ω) [aux_sym_6047 K M] (t : M) (tt : Transcendental K t) :
    ∃ d : Derivation K M M, ∀ z : M, δ z = δ t * d z := by
  have f2 := aux_lem_9664 tt
  have bij := (aux_sym_6007.aux_sym_6575 K M ⟨t, tt, f2⟩).2.2 t ⟨tt, inferInstance⟩
  let ε := LinearEquiv.ofBijective (LinearMap.toSpanSingleton M _ (D K M t)) bij
  refine ⟨ε.symm.toLinearMap.compDer (D K M), fun z => ?_⟩
  have := congrArg (δ.compAlgebraMap M).liftKaehlerDifferential (ε.apply_symm_apply (D K M z))
  rw [show ∀ c, ε c = c • D K M t from fun _ => rfl, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at this
  exact this.symm.trans (mul_comm _ _)

theorem aux_sym_226 {Ω : Type} [Field Ω] {μ ν v c a b : Ω} {k : ℕ} (m : μ ≠ 0) (n : ν ≠ 0) :
    (v / c) ^ k * b / a = (μ * v / c) ^ k * (ν * b) / (μ ^ k * ν * a) := by
  rw [← mul_div_mul_left ((v / c) ^ k * b) a (mul_ne_zero (pow_ne_zero k m) n), mul_div_assoc μ, mul_pow]
  ring

end IntermediateFieldDerivationNs3

open IntermediateFieldDerivationNs3 SchemeIntermediateFieldNs6 in
theorem aux_lem_9433 (h : AuxStruct166) : AuxNs4949.intermediateFieldDerivationEventuallyDef := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M Φ d S core top
  obtain ⟨δ, hδ⟩ := h.fld_869 𝒰 E L K Ω e ℓ he hl hψ d
  obtain ⟨T, lim, aux_sym_6470, aux_sym_1948⟩ := h.fld_919 𝒰 E L K Ω e ℓ he hl hψ Φ d δ S hδ
  obtain ⟨O, u, N, h_step_53953, hO⟩ := h.fld_1488 Φ _ T.smooth
  obtain ⟨x, x1, x0, -, s, aux_sym_9616, aux_sym_647⟩ := hO K Ω δ T h_step_53953
  obtain ⟨x, rfl⟩ := hl.1 x
  have xM : ℓ x ∈ M := core.bounded N x (by
    filter_upwards [(lim.1 O).1 h_step_53953, (lim.2 _ _).1 x1] with n a b
    obtain ⟨y, aux_sym_2778, y2, h_step_28263, -⟩ := hO _ _ _ (S n) a
    obtain rfl := aux_lem_361 b aux_sym_2778
    rw [finrank_eq_lem_58 (h.fld_47 _ _ _ _ y2).1, Nat.cast_le]
    exact (h_step_28263 (top n)).2)
  have := core.fn
  obtain ⟨d₀, hd⟩ := aux_lem_17797 δ M ⟨_, xM⟩
    ((transcendental_algebraMap_iff (algebraMap M Ω).injective).1 (h.fld_47 K Ω δ _ x0).1)
  have sM : (s : Set Ω) ⊆ M := fun z hz => core.closed z ((aux_sym_647 z hz).ringHom_of_comp_eq
    (inclusion (adjoin_simple_le_iff.2 xM)).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl)
  obtain ⟨R, ν, n0, aux_sym_4330, aux_sym_8628⟩ := h.fld_2152 K Ω Φ δ T M d₀ _ (aux_sym_9616.trans (adjoin_le_iff.2 sM)) hd
  refine ⟨d₀, R, fun i => ⟨?_, fun j v c v' c' aux_sym_6589 hc => ?_⟩⟩
  · rw [Ultrafilter.eventually_not, ← hl.2, ← aux_sym_6470, aux_sym_4330]
    simp [x0, n0]
  · push_cast
    rw [aux_sym_226 x0 n0, ← hd, ← aux_sym_4330, ← aux_sym_8628, aux_sym_6470, aux_sym_1948, aux_sym_6589, hc, hδ, eq_of_ring_hom_lem_4 hl, ← map_pow, ← map_mul, eq_of_ring_hom_lem_4 hl]
    rfl

end aux_sym_5167.AuxNs99.AuxNs4949
