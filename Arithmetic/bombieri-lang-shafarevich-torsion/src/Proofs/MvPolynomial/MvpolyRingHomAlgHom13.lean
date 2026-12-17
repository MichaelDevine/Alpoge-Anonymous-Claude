module

public import Proofs.MvPolynomial.MvpolyRingHomAlgHom10

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

private lemma aux_lem_13600 {k : Type} [Field k] (𝒮 : AuxNs1802 k) (p : ℕ) (t : kˣ) :
    ((t : k) ^ 𝒮.fld_139) ^ 𝒮.rank * ((t : k) ^ 𝒮.aux_sym_4039) ^ (𝒮.dim + 𝒮.rank) *
      ((t : k) ^ 𝒮.fld_1433) ^ p * ((t : k) ^ 𝒮.fld_1684) ^ (p * 𝒮.dim) =
      (t : k) ^ 𝒮.aux_sym_257 p := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht, AuxNs1802.aux_sym_257]
  congr 1
  push_cast
  ring

theorem aux_lem_31639 : auxDef_4445 := by
  intro hS hE hU p _ k _ _ _ 𝒮 𝒜 P hP t z l f
  have hk : Function.Injective (algebraMap k 𝒜.Gen) := (algebraMap k 𝒜.Gen).injective
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap hk p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.aux_sym_3970.injective p
  obtain ⟨δ₀, h_step_16134, h_step_46858, hδ₀, hfr, aux_sym_8159⟩ := hP.1
  refine map_injective (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) 𝒜.aux_sym_10295 ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, map_mul, map_C]
  refine hU p k 𝒮 𝒜.Gen 𝒜.gen _ l f _ _ hP.1 (𝒜.fld_2763 f) fun δ ϖ hδ hϖ => ?_
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  obtain ⟨δ', aux_sym_5513, aux_sym_1515, h_step_39156⟩ := hS p _ _ _ _ _ _ _ _ 𝒜.gen.aux_sym_3970 𝒜.aux_sym_3532
    (𝒜.aux_sym_930 t).toAuxStruct202 (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
    (algebraMap k 𝒜.Gen z) δ ϖ (fun d v aux_sym_6589 => by rw [(𝒜.aux_sym_930 t).fld_2482 d v aux_sym_6589, hunit]) hϖ
  have aux_sym_398 := hE p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒜.gen.aux_sym_3970 𝒜.gen.aux_sym_3970 (𝒜.aux_sym_930 t).toAuxStruct202
    𝒜.gen.aux_sym_9223 𝒜.gen.aux_sym_9223 _ _ _ _ (𝒜.gen.aux_sym_9004 f) δ₀ (h_step_16134 f) (h_step_46858 f) δ' ϖ l.1 l.2
    𝒜.gen.aux_sym_10019 (𝒜.aux_sym_930 t).compatible hδ₀ (hfr f) aux_sym_5513 h_step_39156
  have key : (eval fun i => δ (algebraMap 𝒮.Base 𝒜.gen.fld_850 (𝒮.frame f i))).comp
      ((map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)).comp
        (eval₂Hom (C.comp ((𝒜.aux_sym_930 t).alg_hom_fld_27 : 𝒮.Red →+* 𝒮.Red))
          fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p))) =
      (eval₂Hom (𝒜.aux_sym_930 t).aux_sym_9295
        fun i => δ' (algebraMap 𝒮.Base 𝒜.gen.fld_850 (𝒮.frame f i))).comp
        (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) := by
    refine ringHom_ext (fun a => ?_) fun i => ?_
    · simp [(𝒜.aux_sym_930 t).fld_1938]
    · simp [aux_sym_1515 _ (𝒜.alg_hom_fld_2 f i), 𝒜.gen.alg_hom_fld_30, Algebra.smul_def]
  have h1 := RingHom.congr_fun key (P l f)
  simp only [RingHom.comp_apply, coe_eval₂Hom] at h1
  rw [h1, show map _ (P l f) = _ from aux_sym_8159 l f, aux_sym_398, (𝒜.aux_sym_930 t).det_fld_2,
    𝒜.gen.alg_hom_fld_30, (𝒜.aux_sym_930 t).fld_1938,
    (𝒜.aux_sym_930 t).fld_1172 _ _ (𝒮.fld_1201 f), map_smul,
    Algebra.smul_def, ← aux_lem_13600]
  simp only [RingHom.coe_coe, AlgHom.commutes, map_mul, map_pow]
  ring

end aux_sym_5167.aux_sym_6953.AuxNs60
