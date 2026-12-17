import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

omit [AuxNs699 k F] in
private theorem kaehler_eq_lem_16 (Φ : Frame k F) (q s : F) :
    Φ.D.liftKaehlerDifferential (q • KaehlerDifferential.D k F s) = q * Φ.D s := by
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem aux_injective_lem_127 (hO : derivationDef_38) (Φ : Frame k F) :
    Function.Injective Φ.D.liftKaehlerDifferential := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  rw [← Module.forall_dual_apply_eq_zero_iff F ω]
  intro ψ
  have hD := hO k F Φ.D (ψ.compDer (KaehlerDifferential.D k F)) Φ.x Φ.hD
  have hψ : ψ = (ψ.compDer (KaehlerDifferential.D k F) Φ.x) • Φ.D.liftKaehlerDifferential := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation k F)
    intro s
    have hs := congrArg (fun d : Derivation k F F => d s) hD
    simp only [Derivation.smul_apply, smul_eq_mul] at hs
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, ← hs]
    rfl
  rw [hψ, LinearMap.smul_apply, hω, smul_zero]

private theorem aux_mem_lem_1237 (hE : auxDef_7911) (hO : derivationDef_38) (hX : derivationAlgHomFinsetDef)
    (hC : algHomDef_173) (Φ : Frame k F) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) {s : F}
    (hs : s ∈ P.R) : Φ.D s / Φ.D z ∈ P.R := by
  have hDz := Φ.aux_ne_zero_lem_598 hC hE hO P hz
  let a : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
  have ha : ∀ f, a f = Φ.D f / Φ.D z := fun f => by
    simp [a, div_eq_inv_mul]
  have hb : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
    intro c
    simp [ha]
  have h1 := (hX k F P z a 0 hz hb).1.mpr (by rw [ha, div_self hDz]; exact P.R.one_mem)
  simpa [ha] using h1 s hs

private theorem aux_sym_315 (hE : auxDef_7911) (hO : derivationDef_38) (hX : derivationAlgHomFinsetDef)
    (hC : algHomDef_173) (hR : auxDef_6227) (Φ : Frame k F) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1)
    (ω : Ω[F⁄k]) :
    ω ∈ AddSubmonoid.closure {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s} ↔
      Φ.D.liftKaehlerDifferential ω / Φ.D z ∈ P.R := by
  have hDz := Φ.aux_ne_zero_lem_598 hC hE hO P hz
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem η hη =>
      obtain ⟨r, hr, s, hs, rfl⟩ := hη
      rw [kaehler_eq_lem_16, mul_div_assoc]
      exact P.R.mul_mem _ _ hr (aux_mem_lem_1237 hE hO hX hC Φ P hz hs)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, add_div]
      exact P.R.add_mem _ _ ha hb
  · intro h
    apply AddSubmonoid.subset_closure
    refine ⟨_, h, z, (hR k F P z).mpr (Or.inr (by omega)), ?_⟩
    apply aux_injective_lem_127 hO Φ
    rw [kaehler_eq_lem_16, div_mul_cancel₀ _ hDz]

private theorem aux_iff_lem_1937 (hE : auxDef_7911) (hO : derivationDef_38) (hK : auxDef_10702) (hM : auxDef_6758)
    (hC : algHomDef_173) (hR : auxDef_6227) (Φ : Frame k F) (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1)
    (f : F) : P.aux_decl_218 (-(Φ.K P)) f ↔ f / Φ.D z ∈ P.R := by
  have hDz := Φ.aux_ne_zero_lem_598 hC hE hO P hz
  rw [hK k F Φ P z hz, neg_neg, hR k F P]
  by_cases hf : f = 0
  · simp [hf, aux_sym_9762.aux_decl_218]
  · rw [P.aux_iff_lem_967 hf, P.aux_iff_lem_967 (div_ne_zero hf hDz), P.aux_eq_lem_10546 hM hf hDz]
    omega

private theorem aux_eq_lem_8625 (hE : auxDef_7911) (hO : derivationDef_38) (hK : auxDef_10702) (hX : derivationAlgHomFinsetDef)
    (hM : auxDef_6758) (hC : algHomDef_173) (hR : auxDef_6227) (hP : auxDef_7035) (Φ : Frame k F) :
    (kaehlerSubmoduleDef k F).map (Φ.D.liftKaehlerDifferential.restrictScalars k) = aux_sym_2217 k Φ.K := by
  unfold kaehlerSubmoduleDef aux_sym_2217
  rw [Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨ω, hω, rfl⟩ P
    have hz := P.aux_eq_lem_12895 hP
    rw [aux_iff_lem_1937 hE hO hK hM hC hR Φ P hz]
    exact (aux_sym_315 hE hO hX hC hR Φ P hz ω).mp (hω P)
  · intro hf
    refine ⟨f • KaehlerDifferential.D k F Φ.x, fun P => ?_, ?_⟩
    · have hz := P.aux_eq_lem_12895 hP
      rw [aux_sym_315 hE hO hX hC hR Φ P hz, kaehler_eq_lem_16, Φ.hD, mul_one,
        ← aux_iff_lem_1937 hE hO hK hM hC hR Φ P hz]
      exact hf P
    · rw [kaehler_eq_lem_16, Φ.hD, mul_one]

theorem aux_lem_7466 : auxDef_4597 := by
  intro hE hO hK _ _ hX hM _ hC hR hP k F _ _ _ _ Φ
  rw [← aux_eq_lem_8625 hE hO hK hX hM hC hR hP Φ]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (Φ.D.liftKaehlerDifferential.restrictScalars k)
    (aux_injective_lem_127 hO Φ) (kaehlerSubmoduleDef k F)))

end aux_sym_5167.AuxNs6291
