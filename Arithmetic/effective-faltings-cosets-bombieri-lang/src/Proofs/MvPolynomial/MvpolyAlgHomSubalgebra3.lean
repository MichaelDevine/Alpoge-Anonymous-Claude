module
public import Proofs.NumberField.NumberFieldMvpolyMatrix86

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem alg_hom_lem_211 (c : F) :
    AuxNs1037 x w (algebraMap F (MvPowerSeries T F) c) :=
  ⟨C c, 1, by simp, by simp⟩

theorem aux_lem_30403 (i : ι) : AuxNs1037 x w (w i) :=
  ⟨X i, 1, by simp, by simp⟩

theorem AuxNs1037.add {f f' : MvPowerSeries T F} (hf : AuxNs1037 x w f)
    (hf' : AuxNs1037 x w f') : AuxNs1037 x w (f + f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', h_step_47210, h'⟩ := hf'
  refine ⟨G * H' + G' * H, H * H', by simp [hH, h_step_47210], ?_⟩
  simp only [map_add, map_mul, ← h, ← h']
  ring

theorem AuxNs1037.mul {f f' : MvPowerSeries T F} (hf : AuxNs1037 x w f)
    (hf' : AuxNs1037 x w f') : AuxNs1037 x w (f * f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', h_step_47210, h'⟩ := hf'
  refine ⟨G * G', H * H', by simp [hH, h_step_47210], ?_⟩
  simp only [map_mul, ← h, ← h']
  ring

theorem AuxNs1037.aux_sym_191 {f : MvPowerSeries T F} (hf : AuxNs1037 x w f) :
    AuxNs1037 x w (-f) := by
  obtain ⟨G, H, hH, h⟩ := hf
  exact ⟨-G, H, hH, by rw [map_neg, ← h, neg_mul]⟩

private theorem aeval_lem_18 (hw : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι F) : MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw]

theorem eval_eq_of_mvpoly_aeval_lem (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} {G H : MvPolynomial ι F} (h : f * aeval w H = aeval w G) :
    MvPowerSeries.constantCoeff f * eval x H = eval x G := by
  have := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, aeval_lem_18 hw0, aeval_lem_18 hw0] at this

theorem AuxNs1037.aux_decl_130 (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} (hf : AuxNs1037 x w f) (h : MvPowerSeries.constantCoeff f ≠ 0) :
    AuxNs1037 x w f⁻¹ := by
  obtain ⟨G, H, hH, hGH⟩ := hf
  refine ⟨H, G, ?_, ?_⟩
  · rw [← eval_eq_of_mvpoly_aeval_lem hw0 hGH]
    exact mul_ne_zero h hH
  · rw [← hGH, ← mul_assoc, MvPowerSeries.inv_mul_cancel f h, one_mul]

variable (x w) in
def subalgebraDef_28 : Subalgebra F (MvPowerSeries T F) where
  carrier := {f | AuxNs1037 x w f}
  mul_mem' := fun hf hf' => AuxNs1037.mul hf hf'
  add_mem' := fun hf hf' => AuxNs1037.add hf hf'
  algebraMap_mem' := alg_hom_lem_211

theorem aux_iff_lem_1189 {f : MvPowerSeries T F} :
    f ∈ subalgebraDef_28 x w ↔ AuxNs1037 x w f :=
  Iff.rfl

end AuxNs3019.AuxNs4389
