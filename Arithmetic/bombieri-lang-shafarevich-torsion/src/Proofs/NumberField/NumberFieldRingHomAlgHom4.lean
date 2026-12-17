import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix12
import Proofs.NumberField.NumberFieldRingHomAlgHom2

namespace AuxNs4304

open AuxNs5712 NumberField Module Real AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917 aux_sym_5167.aux_sym_6953

theorem aux_lem_32929 :
    aux_sym_5167.aux_sym_6953.AuxNs6654.intermediateFieldNumberFieldMatrixDef_9 fun g M d => auxDef_743 (g + M + d) := by
  intro g M hM h_step_21241 d
  beta_reduce
  rintro K _ B S σ U t u hK rfl good x
  let A : SchemeGaloisNs.AuxNs4256 K := ⟨B.toOver, B.grp, B.proper, B.integral⟩
  obtain ⟨e, rfl⟩ : ∃ e : aux_sym_4014 →+* ℂ, e.comp (algebraMap K aux_sym_4014) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K aux_sym_4014 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, ρ, k⟩ := number_field_exists_lem (g := SchemeGaloisNs.dim A) (aux_sym_3836 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_step_5260, h_step_8834, h_step_11454⟩ := aux_lem_6728 (n := Fin (8 * SchemeGaloisNs.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := matrix_complex_iff_of_linear_map_lem k z.sg z₂ z₃ h_step_8834 h_step_5260 h_step_11454 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, le, fix⟩ := number_field_finrank_le_of_matrix_lem_3 (A := A) (n := SchemeGaloisNs.dim A + M + d) (S := S)
    (hK.trans (by omega)) (by omega) hM.ne' (by omega) h_step_21241 (fun w hw γ ⟨F, h⟩ n Q nd =>
      good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2) ⟨F.p, F.prime, F.e, F.above,
        fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ n Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) n).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => z₁ γ ⟨b, a⟩
  obtain ⟨v, aux_sym_6589, -⟩ := y.aux_eq_lem_3504 hM.ne'
  refine ⟨L, ‹_›, y.i, y.Ω, v, N, P, le, y.aux_sym_5808, aux_sym_6589, deg, ⟨p₁, p₂, p₃⟩, fun w hw nd γ hγ ⟨p, _, ι, a, h⟩ => ?_⟩
  simpa using fix w hw (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) ⟨γ.toRingEquiv, fun z m => hγ ⟨z, m⟩⟩
    ⟨⟨p, ι, a⟩, fun z q => (congrArg (‖ι <| γ z - ·‖) (pow_one z)).trans_lt (h z q)⟩


end AuxNs4304

