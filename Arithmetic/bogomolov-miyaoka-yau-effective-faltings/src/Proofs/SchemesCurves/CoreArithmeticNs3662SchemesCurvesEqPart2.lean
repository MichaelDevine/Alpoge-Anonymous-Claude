import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

omit [MatrixLinearNs232 k F] in
private theorem schemes_curves_eq_lem_3398 (Φ : Frame k F) (q s : F) :
    Φ.D.liftKaehlerDifferential (q • KaehlerDifferential.D k F s) = q * Φ.D s := by
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem inj_prop_lem_80 (hO : ArtinGaloisStruct190) (Φ : Frame k F) :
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

private theorem schemes_curves_mem_lem_204 (hE : IsLinearRecurrenceLtPred6) (hO : ArtinGaloisStruct190) (hX : SumStruct90)
    (hC : ArtinGaloisStruct412) (Φ : Frame k F) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) {s : F}
    (hs : s ∈ P.R) : Φ.D s / Φ.D z ∈ P.R := by
  have hDz := Φ.matrix_linear_ne_zero_lem_434 hC hE hO P hz
  let a : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
  have ha : ∀ f, a f = Φ.D f / Φ.D z := fun f => by
    simp [a, div_eq_inv_mul]
  have hb : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
    intro c
    simp [ha]
  have h1 := (hX k F P z a 0 hz hb).1.mpr (by rw [ha, div_self hDz]; exact P.R.one_mem)
  simpa [ha] using h1 s hs

private theorem artin_galois_iff_lem_24 (hE : IsLinearRecurrenceLtPred6) (hO : ArtinGaloisStruct190) (hX : SumStruct90)
    (hC : ArtinGaloisStruct412) (hR : ArtinGaloisStruct296) (Φ : Frame k F) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (ω : Ω[F⁄k]) :
    ω ∈ AddSubmonoid.closure {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s} ↔
      Φ.D.liftKaehlerDifferential ω / Φ.D z ∈ P.R := by
  have hDz := Φ.matrix_linear_ne_zero_lem_434 hC hE hO P hz
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem η hη =>
      obtain ⟨r, hr, s, hs, rfl⟩ := hη
      rw [schemes_curves_eq_lem_3398, mul_div_assoc]
      exact P.R.mul_mem _ _ hr (schemes_curves_mem_lem_204 hE hO hX hC Φ P hz hs)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, add_div]
      exact P.R.add_mem _ _ ha hb
  · intro h
    apply AddSubmonoid.subset_closure
    refine ⟨_, h, z, (hR k F P z).mpr (Or.inr (by omega)), ?_⟩
    apply inj_prop_lem_80 hO Φ
    rw [schemes_curves_eq_lem_3398, div_mul_cancel₀ _ hDz]

private theorem schemes_curves_iff_lem_232 (hE : IsLinearRecurrenceLtPred6) (hO : ArtinGaloisStruct190) (hK : ArtinGaloisStruct500) (hM : ArtinGaloisStruct316)
    (hC : ArtinGaloisStruct412) (hR : ArtinGaloisStruct296) (Φ : Frame k F) (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (f : F) : P.suppSumProdDef (-(Φ.K P)) f ↔ f / Φ.D z ∈ P.R := by
  have hDz := Φ.matrix_linear_ne_zero_lem_434 hC hE hO P hz
  rw [hK k F Φ P z hz, neg_neg, hR k F P]
  by_cases hf : f = 0
  · simp [hf, Place.suppSumProdDef]
  · rw [P.matrix_linear_iff_lem_570 hf, P.matrix_linear_iff_lem_570 (div_ne_zero hf hDz), P.sum_prod_ne_zero_lem_10 hM hf hDz]
    omega

private theorem schemes_curves_eq_lem_2148 (hE : IsLinearRecurrenceLtPred6) (hO : ArtinGaloisStruct190) (hK : ArtinGaloisStruct500) (hX : SumStruct90)
    (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (hR : ArtinGaloisStruct296) (hP : ArtinGaloisStruct334) (Φ : Frame k F) :
    (submoduleDef_60 k F).map (Φ.D.liftKaehlerDifferential.restrictScalars k) = matrixDef_200 k Φ.K := by
  unfold submoduleDef_60 matrixDef_200
  rw [Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨ω, hω, rfl⟩ P
    have hz := P.matrix_linear_exists_lem_1188 hP
    rw [schemes_curves_iff_lem_232 hE hO hK hM hC hR Φ P hz]
    exact (artin_galois_iff_lem_24 hE hO hX hC hR Φ P hz ω).mp (hω P)
  · intro hf
    refine ⟨f • KaehlerDifferential.D k F Φ.x, fun P => ?_, ?_⟩
    · have hz := P.matrix_linear_exists_lem_1188 hP
      rw [artin_galois_iff_lem_24 hE hO hX hC hR Φ P hz, schemes_curves_eq_lem_3398, Φ.hD, mul_one,
        ← schemes_curves_iff_lem_232 hE hO hK hM hC hR Φ P hz]
      exact hf P
    · rw [schemes_curves_eq_lem_3398, Φ.hD, mul_one]

theorem finrank_submodule_inj_eq_lem : IsArtinGaloisEqPred746 := by
  intro hE hO hK _ _ hX hM _ hC hR hP k F _ _ _ _ Φ
  rw [← schemes_curves_eq_lem_2148 hE hO hK hX hM hC hR hP Φ]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (Φ.D.liftKaehlerDifferential.restrictScalars k)
    (inj_prop_lem_80 hO Φ) (submoduleDef_60 k F)))

end Arithmetic2.CoreArithmeticNs3662
