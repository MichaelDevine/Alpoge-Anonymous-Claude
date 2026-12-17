import Proofs.Derivation.DerivationMatrixDet33

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped Classical

namespace SubmoduleLinearMapNs9

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_eq_lem_6931 (hM : auxDef_6758) (hA : auxDef_4433) (P : aux_sym_9762 k F) {p u : F} (hp : P.aux_sym_61 p = 1)
    (hp0 : p ≠ 0) (h : P.aux_decl_218 0 (u - p⁻¹)) : P.aux_sym_61 u = -1 := by
  have hinv : P.aux_sym_61 p⁻¹ = -1 := by rw [P.aux_eq_lem_15486 hM hp0, hp]
  have aux_sym_8999 : p⁻¹ ≠ 0 := inv_ne_zero hp0
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact aux_sym_8999 (neg_eq_zero.mp h)
    · rw [P.aux_sym_285 hM, hinv] at h
      omega
  have h1 : P.aux_decl_218 (-1) u := by
    have := hA k F P (-1) _ _ (P.aux_lem_27824 (by norm_num) h) (Or.inr hinv.ge : P.aux_decl_218 (-1) p⁻¹)
    rwa [sub_add_cancel] at this
  have h2 : ¬ P.aux_decl_218 0 u := by
    intro hu0
    have := P.aux_sym_3675 hM hA hu0 h
    rw [sub_sub_cancel] at this
    rcases this with h | h
    · exact aux_sym_8999 h
    · omega
  rcases h1 with h1 | h1
  · exact absurd h1 hu
  · have : ¬ 0 ≤ P.aux_sym_61 u := fun h' => h2 (Or.inr h')
    omega

end SubmoduleLinearMapNs9

theorem aux_lem_23813 : auxDef_5603 := by
  intro hL hC hA hS hK hD hM Ω F _ _ _ _ X
  obtain ⟨lift, -, -, -⟩ := hA Ω F X
  obtain ⟨θ, hθ⟩ := hK Ω F X
  refine ⟨lift, θ, hθ, fun d => ?_, fun hV y => ?_, ?_⟩
  · obtain ⟨a, ha, -⟩ := (lift d 0).exists
    constructor
    · intro h0
      by_cases hP : Nonempty (aux_sym_9762 Ω F)
      · obtain ⟨y⟩ := hP
        obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 0 ha fun q hq => by
          rw [zero_mul]
          exact (hθ d a ha ⟨q, hq⟩).trans (by rw [h0]; rfl)
        refine ⟨a', ha', fun P => ?_⟩
        by_cases h_step_33559 : P = y
        · subst h_step_33559
          simpa using hy
        · exact hreg P h_step_33559
      · exact ⟨a, ha, fun P => (hP ⟨P⟩).elim⟩
    · rintro ⟨a', ha', hreg⟩
      refine LinearMap.ext fun q => ?_
      rw [← hθ d a' ha' q, hS Ω F X d a' ∅ (fun P => P.aux_sym_350) 0 ha' ⟨by simp, fun P _ => hreg P⟩ q q.2]
      simp
  · have hz := y.aux_eq_lem_12895 hL.fld_1474
    obtain ⟨aux_sym_1264, aux_sym_2955, -⟩ := hC Ω F X y y.aux_sym_350 hz
    let φ : X.R 2 0 →ₗ[Ω] Ω :=
      { toFun := fun q => aux_decl_138 X 2 y.aux_sym_350 y 0 q
        map_add' := fun q q' => by
          simp only [aux_decl_138, Submodule.coe_add, add_div]
          exact aux_sym_1264 0 _ _
        map_smul' := fun c q => by
          simp only [aux_decl_138, Submodule.coe_smul, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
          exact aux_sym_2955 0 c _ }
    have : FiniteDimensional Ω (X.R 2 0) := hL.fld_1753 Ω F _
    have aux_sym_8282 : (LinearMap.range θ).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v aux_sym_6589 => Subtype.ext ?_
      rw [Submodule.mem_dualCoannihilator] at aux_sym_6589
      exact hV v.1 v.2 fun d a ha => (hθ d a ha v).trans (aux_sym_6589 (θ d) ⟨d, rfl⟩)
    have htop : LinearMap.range θ = ⊤ := by
      have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range θ)
      rwa [aux_sym_8282, Submodule.dualAnnihilator_bot, eq_comm] at this
    obtain ⟨d, hd⟩ : φ ∈ LinearMap.range θ := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 1 ha fun q hq => by
      rw [one_mul]
      exact (hθ d a ha ⟨q, hq⟩).trans (by rw [hd]; rfl)
    refine ⟨d, a', ha', SubmoduleLinearMapNs9.aux_eq_lem_6931 hL.aux_sym_7194 hL.aux_sym_3120 y hz (y.aux_ne_zero_lem_266 hL.fld_1474) ?_,
      hreg⟩
    simpa using hy
  · intro j σ hj d d' hd q q' hq'
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', aux_sym_1427⟩ := hM Ω F X ⟨j, σ, hj⟩ d d' a hd ha
    rw [← hθ d' a' ha' q', ← hθ d a ha q, hq']
    exact aux_sym_1427 q.1 q.2 (hq' ▸ q'.2)

end aux_sym_5167.AuxNs6291.AuxNs253
