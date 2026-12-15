import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2410

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem matrix_linear_eq_lem_8412 {t : Ω}
    (hA : ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b)
    {J : Type} (s : Finset J) (p : J → ArtinGaloisDefsNs6 L t → Prop) (hp : ∀ j ∈ s, WittSubspaceNs266 (p j)) :
    WittSubspaceNs266 fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ j hj => by simp at hj⟩
  | @insert j s hj ih =>
    obtain ⟨a, ha, h⟩ := hA _ _ (hp j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hp j' (Finset.mem_insert_of_mem hj'))
    refine ⟨a, ha, fun b hb j' hj' => ?_⟩
    rcases Finset.mem_insert.1 hj' with rfl | hj'
    · exact (h b hb).1
    · exact (h b hb).2 j' hj'

theorem artin_galois_ne_lem (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro hc
  have h := X.hD
  rw [hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

theorem artin_galois_not_lem_58 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (c : Ω) :
    ¬ArtinGaloisNs1820 b w (algebraMap Ω F c) := by
  intro h
  have h' := (h c).2
  rw [sub_self, map_zero] at h'
  exact (zero_lt_one.trans_le (le_max_left 1 (b c))).ne' h'.symm

theorem mvpoly_poly_val_le_lem (X : Frame Ω F) : LinearIndependent Ω ![(1 : F), X.x] := by
  rw [LinearIndependent.pair_iff]
  intro s u artin_galois_eq_lem_9628
  by_cases hu : u = 0
  · subst hu
    simp only [Algebra.smul_def, map_zero, zero_mul, add_zero, mul_one] at artin_galois_eq_lem_9628
    exact ⟨(map_eq_zero_iff _ (algebraMap Ω F).injective).1 artin_galois_eq_lem_9628, rfl⟩
  · exfalso
    apply artin_galois_ne_lem X (-(s / u))
    have hu' : algebraMap Ω F u ≠ 0 := (map_ne_zero _).2 hu
    simp only [Algebra.smul_def, mul_one] at artin_galois_eq_lem_9628
    rw [map_neg, map_div₀]
    field_simp
    linear_combination artin_galois_eq_lem_9628

theorem artin_galois_eq_lem_10424 (f : Fin 2 → ℝ≥0) : Finset.univ.sup f = f 0 ⊔ f 1 := by
  rw [Fin.univ_succ]
  simp

theorem artin_galois_prop_lem_2268 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (h : MatrixLinearNs1310 b w ![(1 : F), x]) : ArtinGaloisNs1820 b w x := by
  intro c
  have h1 := h ![c, 0]
  have h2 := h ![-c, 1]
  rw [artin_galois_eq_lem_10424] at h1 h2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
    mul_one, map_zero, zero_mul, add_zero, map_neg, map_one, one_mul, Valuation.map_neg] at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  rw [sub_eq_neg_add, h2, sup_comm]

end ArtinGaloisNs2410

theorem ArtinGaloisNs2410 : IsMatrixLinearEqPred1062 := by
  intro k h_step_hyp_18290 h_exists_hyp_392 L Ω F _ _ _ _ _ _ t h X Φ
  classical
  have hA := (k.artin_galois_eq_lem_4804 h).both
  set B : Finset Ω := insert 0 (insert 1 (X.K.support.image fun y => y.val X.x)) with h_step_hyp_21066
  have h_mem_hyp_3832 : ((0 : Ω), (1 : Ω)) ∈ B.offDiag := by
    simp [B, Finset.mem_offDiag]
  have h_exists_hyp_30 : B.offDiag.Nonempty := ⟨_, h_mem_hyp_3832⟩
  have h_sum_eq_zero_hyp : ∀ y : Place Ω F, y.suppSumProdDef 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_insert, Finset.mem_image, Finsupp.mem_support_iff]
    exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  have matrix_linear_exists_of_mvpoly_poly_lem_80 := k.val_fld_3684 L Ω F t h X.x B
  have hon : WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ u ∈ Φ, ∀ w, ArtinGaloisNs1820 b.1 w u → ArtinGaloisNs1820 b.1 w X.x := by
    refine ArtinGaloisNs2410.matrix_linear_eq_lem_8412 hA Φ (fun u b => ∀ w, ArtinGaloisNs1820 b.1 w u → ArtinGaloisNs1820 b.1 w X.x)
      fun u _ => ?_
    by_cases hu : ∃ c, u = algebraMap Ω F c
    · obtain ⟨c, rfl⟩ := hu
      exact ⟨1, one_ne_zero, fun b _ w hw => absurd hw (ArtinGaloisNs2410.artin_galois_not_lem_58 _ _ c)⟩
    · obtain ⟨a, ha, hh⟩ := h_step_hyp_18290 L Ω F t h u 2 ![1, X.x] (fun c hc => hu ⟨c, hc⟩) (ArtinGaloisNs2410.mvpoly_poly_val_le_lem X)
      exact ⟨a, ha, fun b hb w hw => ArtinGaloisNs2410.artin_galois_prop_lem_2268 _ _ _ (hh b hb w hw)⟩
  obtain ⟨a, ha, hh⟩ := hA _ _ matrix_linear_exists_of_mvpoly_poly_lem_80 hon
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨hfl, hgu⟩ := hh b hb
  obtain ⟨S, M, hM, core_arithmetic_eq_lem_15176, coreArithmeticDef_2740⟩ := k.tree L Ω F b.1 (k.artin_galois_eq_lem_106 h b) X B h_exists_hyp_30 h_sum_eq_zero_hyp
  have h_step_hyp_23160 : ∀ w, ArtinGaloisNs1820 b.1 w X.x ↔ ∃ i, M.v i = w := fun w => by
    rw [core_arithmetic_eq_lem_15176 w]
    constructor
    · intro hw
      exact ⟨_, h_mem_hyp_3832, (hfl _ h_mem_hyp_3832 w).2 hw⟩
    · rintro ⟨π, hπ, hw⟩
      exact (hfl π hπ w).1 hw
  have hno : ∀ β : S.CoreArithmeticNs3758, S.matrix_linear_eq_lem_3368 β = β := by
    intro β
    by_contra coeff_ne_zero_of_val_lem
    have hβ : β ∈ S.convexMeasureDef_14 := by simp [MatrixLinearNs2202.convexMeasureDef_14, coeff_ne_zero_of_val_lem]
    obtain ⟨c, hc⟩ := coreArithmeticDef_2740 β hβ
    have g1 := ((h_step_hyp_23160 _).2 ⟨β.1, rfl⟩ c).2
    have g2 := ((h_step_hyp_23160 _).2 ⟨(S.matrix_linear_eq_lem_3368 β).1, rfl⟩ c).2
    exact hc (g1.trans g2.symm)
  have hconn : S.ComplexAnalyticNs122 := k.connect L Ω F b.1 (k.artin_galois_eq_lem_106 h b) X S M hM
  have hsub : Subsingleton S.ι := ⟨fun i j => by
    have hi := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [hno β]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := by rw [hi]; trivial
    exact (Set.mem_singleton_iff.1 hj).symm⟩
  refine ⟨S, M, hM, fun u hu β => ?_, hsub, h_step_hyp_23160⟩
  exact h_exists_hyp_392 L Ω F t h X b S M hM.pre u (fun w hw => (h_step_hyp_23160 w).1 (hgu u hu w hw)) β

end Arithmetic2.Parshin.CoreArithmeticNs12
