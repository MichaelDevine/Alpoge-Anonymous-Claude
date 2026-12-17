module
public import Proofs.General.AuxLemmas259
public import Proofs.NumberField.NumberFieldRingHomAlgHomEq4
public import Proofs.General.RingHomAlgHomSubfieldEq
public import Proofs.IntermediateField.IntermediateFieldLinIndepRingHomEq2
public import Proofs.IntermediateField.IntermediateFieldTraceLinIndep
public import Proofs.Measure.MeasureRingHomAlgHomEq
public import Proofs.IntermediateField.IntermediateFieldKaehlerMvpolyEq3
public import Proofs.Derivation.DerivationKaehlerLinearMapEq2
public import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom
public import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndep4
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs2736

open Module NumberField

section AuxNs5246

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem aux_lem_3844 (u φ : F) (x : Fin g → F) : aux_sym_198 L (u * φ) x = u • aux_sym_198 L φ x := mul_smul _ _ _

theorem aux_ne_zero_lem_216 [CharZero L] (hB : AuxNs1400) {φ : F} {x : Fin g → F} (hx : AlgebraicIndependent L x)
    (hφ : φ ≠ 0) : aux_sym_198 L φ x ≠ 0 := by
  rw [← mul_one φ, aux_lem_3844]
  exact smul_ne_zero hφ ((hB L F g x).2.1.1 hx)

end AuxNs5246

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F]
  {a : L →+* aux_sym_7787} {ψ : K →+* F} {g : ℕ}

theorem alg_hom_eq_lem_354 (hc : AuxNs3603 a ψ) {h : K} {c : aux_sym_7787} (e : ψ h = algebraMap aux_sym_7787 F c) :
    ∃ l : L, algebraMap L K l = h := by
  obtain ⟨-, lin, -⟩ := hc
  have aux_sym_5731 (x : Fin 2 → K) (hx : ∀ s t : L, algebraMap L K s * x 0 + algebraMap L K t * x 1 = 0 → s = 0 ∧ t = 0)
      (s t : aux_sym_7787) (hst : algebraMap aux_sym_7787 F s * ψ (x 0) + algebraMap aux_sym_7787 F t * ψ (x 1) = 0) : s = 0 ∧ t = 0 := by
    letI : Algebra L K := (algebraMap L K).toAlgebra
    letI : Algebra aux_sym_7787 F := (algebraMap aux_sym_7787 F).toAlgebra
    have k := lin 2 x (Fintype.linearIndependent_iff.2 fun v aux_sym_6589 i => by
      rw [Fin.sum_univ_two] at aux_sym_6589
      have := hx (v 0) (v 1) aux_sym_6589
      fin_cases i
      exacts [this.1, this.2])
    have := Fintype.linearIndependent_iff.1 k ![s, t] (by rw [Fin.sum_univ_two]; exact hst)
    exact ⟨by simpa using this 0, by simpa using this 1⟩
  by_contra hn
  push_neg at hn
  have z := aux_sym_5731 ![1, h] (fun s t hst => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hst
    by_cases ht : t = 0
    · subst ht
      exact ⟨by simpa using hst, rfl⟩
    · have t0 : algebraMap L K t ≠ 0 := by simpa using ht
      refine (hn (-s / t) ?_).elim
      rw [map_div₀, map_neg, div_eq_iff t0]
      linear_combination -hst) c (-1) (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, mul_one, e, map_neg]
    ring)
  exact absurd z.2 (by simp)

theorem aux_lem_4785 (hM : AuxNs2730) (hc : AuxNs3603 a ψ) {φ φ' : K} {x x' : Fin g → K}
    (h : aux_sym_198 L φ x = aux_sym_198 L φ' x') : aux_sym_198 aux_sym_7787 (ψ φ) (ψ ∘ x) = aux_sym_198 aux_sym_7787 (ψ φ') (ψ ∘ x') := by
  have neg {L F : Type} [Field L] [Field F] [Algebra L F] (u : F) (y : Fin g → F) : aux_sym_198 L (-u) y = -aux_sym_198 L u y :=
    neg_smul _ _
  have k := (hM L K aux_sym_7787 F a ψ g 2 ![φ, -φ'] ![x, x'] hc.1).1 (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h, neg, add_neg_cancel])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k
  rwa [map_neg, neg, add_neg_eq_zero] at k

theorem aux_ne_zero_lem_936 (hB : AuxNs1400) (m : AuxNs1953 L K g) : m.aux_sym_198 ≠ 0 :=
  aux_ne_zero_lem_216 hB m.isTranscendenceBasis.1 fun h => m.coeff_ne_zero (Subtype.ext h)

variable {φ₀ : F} {x₀ : Fin g → F}

theorem aux_iff_lem_851 (hB : AuxNs1400) (hA : AuxNs2346) (hAB : AuxNs1853) (hS : AuxNs3966) (hc : AuxNs3603 a ψ)
    (aux_sym_2720 : ringHomAlgHomComplexDef_11 φ₀ x₀) (m : AuxNs1953 L K g) : m.AuxNs315 ↔ ∃ c : aux_sym_7787, c ≠ 0 ∧
      aux_sym_198 aux_sym_7787 (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = aux_sym_198 aux_sym_7787 (algebraMap aux_sym_7787 F c * φ₀) x₀ := by
  obtain ⟨basis, norm⟩ := (hA L K g).1 m
  have aux_sym_8036 : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have base := hAB L K F a ψ hc g (m.coeff : K) (fun j => (m.coord j : K))
  have hb : AuxNs146 aux_sym_7787 (ψ ∘ fun j => (m.coord j : K)) := base.1.1 basis
  have hn : ψ m.coeff ≠ 0 := (map_ne_zero ψ).2 aux_sym_8036
  have arch (σ : aux_sym_7787 →+* ℂ) :
      ringHomComplexEnnrealDef σ (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = m.integralRingHomAlgHomDef (σ.comp a) := by
    rw [base.2 basis aux_sym_8036 σ, norm]
  constructor
  · intro r
    obtain ⟨c, e⟩ := (aux_sym_2720.2.2 _ _).1 ⟨hb, hn, fun σ => by rw [arch]; exact r _⟩
    refine ⟨c, fun c0 => aux_ne_zero_lem_216 hB hb.1 hn ?_, e⟩
    rw [e, c0, map_zero, zero_mul]
    exact zero_smul _ _
  · rintro ⟨c, c0, e⟩ s
    obtain ⟨σ, rfl⟩ := (hS L a).2.2.1 s
    rw [← arch, (aux_sym_2720.2.2 _ _).2 c hb hn e σ]
    have p := aux_sym_2720.1.2.2 σ
    refine ⟨ENNReal.mul_pos ?_ p.1.ne', ENNReal.mul_lt_top (by simp) p.2⟩
    simpa using c0

theorem of_alg_hom_lem_71 (hB : AuxNs1400) (hM : AuxNs2730) (hA : AuxNs2346) (hAB : AuxNs1853) (hS : AuxNs3966)
    (hc : AuxNs3603 a ψ) (aux_sym_2720 : ringHomAlgHomComplexDef_11 φ₀ x₀) {m m' : AuxNs1953 L K g} {l : L} (hl : l ≠ 0)
    (e : m.aux_sym_198 = algebraMap L K l • m'.aux_sym_198) (r : m'.AuxNs315) : m.AuxNs315 := by
  obtain ⟨c, c0, e'⟩ := (aux_iff_lem_851 hB hA hAB hS hc aux_sym_2720 m').1 r
  refine (aux_iff_lem_851 hB hA hAB hS hc aux_sym_2720 m).2 ⟨a l * c, mul_ne_zero ((map_ne_zero a).2 hl) c0, ?_⟩
  have k := aux_lem_4785 hM hc (φ := (m.coeff : K)) (φ' := algebraMap L K l * m'.coeff)
    (x := fun j => (m.coord j : K)) (x' := fun j => (m'.coord j : K)) (by rw [aux_lem_3844]; exact e)
  have hl' : ψ (algebraMap L K l) = algebraMap aux_sym_7787 F (a l) := RingHom.congr_fun hc.1 l
  rw [k, map_mul, hl', aux_lem_3844, e', ← aux_lem_3844, ← mul_assoc, ← map_mul]

theorem aux_lem_243 (hB : AuxNs1400) (hM : AuxNs2730) (hA : AuxNs2346) (hAB : AuxNs1853) (hS : AuxNs3966)
    (hc : AuxNs3603 a ψ) (aux_sym_2720 : ringHomAlgHomComplexDef_11 φ₀ x₀) {m m' : AuxNs1953 L K g} (r : m.AuxNs315)
    (r' : m'.AuxNs315) : ∃ l : L, l ≠ 0 ∧ m.aux_sym_198 = algebraMap L K l • m'.aux_sym_198 := by
  obtain ⟨c, c0, e⟩ := (aux_iff_lem_851 hB hA hAB hS hc aux_sym_2720 m).1 r
  obtain ⟨c', h_step_5013, e'⟩ := (aux_iff_lem_851 hB hA hAB hS hc aux_sym_2720 m').1 r'
  have basis' := ((hA L K g).1 m').1
  have hne' : (m'.coeff : K) ≠ 0 := fun h => m'.coeff_ne_zero (Subtype.ext h)
  obtain ⟨h, hh, -⟩ := ((hB L K g fun j => (m'.coord j : K)).2.2 basis').1 m.aux_sym_198
  obtain ⟨u, hu⟩ : ∃ u, h = u * m'.coeff := ⟨h / m'.coeff, (div_mul_cancel₀ h hne').symm⟩
  have k := aux_lem_4785 hM hc (φ := (m.coeff : K)) (φ' := h) (x := fun j => (m.coord j : K))
    (x' := fun j => (m'.coord j : K)) hh
  have k' : algebraMap aux_sym_7787 F c • aux_sym_198 aux_sym_7787 φ₀ x₀ = (ψ u * algebraMap aux_sym_7787 F c') • aux_sym_198 aux_sym_7787 φ₀ x₀ := by
    rw [← aux_lem_3844, ← aux_lem_3844, ← e, mul_assoc, aux_lem_3844 (ψ u), ← e', ← aux_lem_3844, ← map_mul, ← hu]
    exact k
  have aux_sym_5555 := smul_left_injective F (aux_ne_zero_lem_216 (L := aux_sym_7787) hB aux_sym_2720.1.1.1 aux_sym_2720.1.2.1) k'
  obtain ⟨l, hl⟩ := alg_hom_eq_lem_354 hc (h := u) (c := c / c') (by
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 h_step_5013), ← aux_sym_5555])
  refine ⟨l, fun aux_sym_7933 => c0 ?_, ?_⟩
  · rw [aux_sym_7933, map_zero] at hl
    rw [← hl, map_zero, zero_mul] at aux_sym_5555
    exact (map_eq_zero _).1 aux_sym_5555
  · rw [hh, hl, hu, aux_lem_3844]
    rfl

theorem aux_lem_8729 (h_step_55136 : AuxNs3762) (hc : AuxNs3603 a ψ) (S : Finset F) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : IsGalois L L')
      (_ : FiniteDimensional L L') (a' : L' →+* aux_sym_7787) (K' : Type) (_ : Field K') (_ : Algebra L' K')
      (_ : Algebra K K') (ψ' : K' →+* F), IsCompositumInternal (algebraMap L L') (algebraMap L K) (algebraMap L' K')
        (algebraMap K K') ∧ AuxNs3603 a' ψ' ∧ (S : Set F) ⊆ Set.range ψ' := by
  obtain ⟨L₁, _, -, aux_sym_5026, hS⟩ := (h_step_55136 L K F a ψ hc).1 S ∅
  let L₂ := IntermediateField.normalClosure ℚ L₁ aux_sym_7787
  have le : L₁ ≤ L₂ := IntermediateField.le_normalClosure L₁
  haveI : NumberField L₂ := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L₂).injective }
  let b : L →+* L₂ := a.codRestrict L₂.toSubfield fun x => le (aux_sym_5026 ⟨x, rfl⟩)
  letI : Algebra L L₂ := b.toAlgebra
  have hb : (algebraMap L₂ aux_sym_7787).comp (algebraMap L L₂) = a := by ext; rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, aux_sym_5108⟩ := (h_step_55136 L K F a ψ hc).2 L₂ (algebraMap L L₂) (algebraMap L₂ aux_sym_7787) hb
  obtain ⟨ψ', hc', -, hrange⟩ := aux_sym_5108 K' hK'
  haveI : IsGalois L L₂ := IsGalois.tower_top_of_isGalois ℚ L L₂
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  refine ⟨L₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, algebraMap L₂ aux_sym_7787, K',
    inferInstance, inferInstance, inferInstance, ψ', hK', hc', fun y hy => ?_⟩
  rw [← RingHom.coe_fieldRange, hrange]
  exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
    (show (L₁ : Set aux_sym_7787) ⊆ Set.range (algebraMap L₂ aux_sym_7787) from fun z hz => ⟨⟨z, le hz⟩, rfl⟩)))
    (hS hy)

end aux_sym_5167.aux_sym_6953.Dual.AuxNs2736

namespace aux_sym_5167.aux_sym_6953.Dual

open AuxNs2736

theorem aux_lem_31712 : auxDef_1394 := by
  classical
  intro hB hM hA hAB hS h_step_55136 L K F _ _ _ _ _ _ a ψ hc g φ₀ x₀ aux_sym_2720
  have h_step_43339 : galoisNumberFieldRingHomDef := aux_lem_15075 aux_lem_24865
    (aux_lem_30367 aux_lem_1589 aux_lem_13514) aux_lem_20812
    aux_lem_24262 aux_lem_31205
  obtain ⟨L', _, _, _, _, _, a', K', _, _, _, ψ', hK', hc', hsub⟩ :=
    aux_lem_8729 h_step_55136 hc (insert φ₀ (Finset.univ.image x₀))
  obtain ⟨φ₁, hφ₁⟩ := hsub (Finset.mem_insert_self _ _)
  choose x₁ hx₁ using fun j => hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₀ (Finset.mem_univ j)))
  have hx : ψ' ∘ x₁ = x₀ := funext hx₁
  have h_step_4032 : AuxNs146 L' x₁ := ((hAB L' K' F a' ψ' hc' g φ₁ x₁).1).2 (hx ▸ aux_sym_2720.1.1)
  have h_step_30351 : φ₁ ≠ 0 := fun h => aux_sym_2720.1.2.1 (by rw [← hφ₁, h, map_zero])
  obtain ⟨m₁, h_step_8862, h_step_6126⟩ := ((hA L' K' g).2 φ₁ x₁ h_step_4032 h_step_30351).1
  have h_step_36048 : m₁.AuxNs315 := (aux_iff_lem_851 hB hA hAB hS hc' aux_sym_2720 m₁).2 ⟨1, one_ne_zero, by
    rw [map_one, one_mul, h_step_8862, hφ₁, ← hx]
    congr 1
    exact funext fun j => by simp [h_step_6126]⟩
  obtain ⟨m, h_step_16199, -⟩ := h_step_43339 g L L' K K' (algebraMap K K') hK'
    (fun _ _ r r' => aux_lem_243 hB hM hA hAB hS hc' aux_sym_2720 r r')
    (fun _ _ _ aux_sym_7933 e r' => of_alg_hom_lem_71 hB hM hA hAB hS hc' aux_sym_2720 aux_sym_7933 e r') ⟨m₁, h_step_36048⟩
    (aux_lem_11894 g L L' K K' (algebraMap K K') hK' ⟨m₁⟩)
  refine ⟨m, h_step_16199, fun m' => ⟨fun r' => ?_, fun ⟨l, e⟩ => ?_⟩⟩
  · obtain ⟨l, -, e⟩ := aux_lem_243 hB hM hA hAB hS hc aux_sym_2720 r' h_step_16199
    exact ⟨l, e⟩
  · have aux_sym_7933 : l ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_smul] at e
      exact aux_ne_zero_lem_936 hB m' e
    exact of_alg_hom_lem_71 hB hM hA hAB hS hc aux_sym_2720 aux_sym_7933 e h_step_16199

end aux_sym_5167.aux_sym_6953.Dual
