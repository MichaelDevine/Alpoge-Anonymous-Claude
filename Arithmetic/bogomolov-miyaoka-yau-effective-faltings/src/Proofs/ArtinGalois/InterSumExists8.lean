import Proofs.ArtinGalois.InterArtinGaloisNs2252

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace LinearRecurrenceSymbolsNs

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : MatrixLinearNs2202 L}

theorem sum_exists_lem_8 {g : F → ℝ} (h : ArtinGaloisNs2252 g) {e : Ω} {z u : F} (k : ℤ) (m : Ω →₀ ℤ) (he : e ≠ 0) (hz : z ≠ 0)
    (hm : ∀ ξ ∈ m.support, z - algebraMap Ω F ξ ≠ 0) (hu : u ≠ 0) :
    g (e • (z ^ k * m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) * u)) =
      g (algebraMap Ω F e) + k * g z + ∑ ξ ∈ m.support, m ξ * g (z - algebraMap Ω F ξ) + g u := by
  have h1 : ∀ ξ ∈ m.support, (z - algebraMap Ω F ξ) ^ m ξ ≠ 0 := fun ξ hξ => zpow_ne_zero _ (hm ξ hξ)
  have h2 : m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) ≠ 0 := Finset.prod_ne_zero_iff.2 h1
  have h3 := mul_ne_zero (zpow_ne_zero k hz) h2
  rw [Algebra.smul_def, h _ _ ((map_ne_zero _).2 he) (mul_ne_zero h3 hu), h _ _ h3 hu, h _ _ (zpow_ne_zero k hz) h2,
    h.matrix_linear_eq_lem_194 hz, Finsupp.prod, h.sum_prod_mem_of_mvpoly_poly_lem _ _ h1, Finset.sum_congr rfl fun ξ hξ => h.matrix_linear_eq_lem_194 (hm ξ hξ) (m ξ)]
  ring

theorem transfer {R : Type} [CommRing R] (M : ComplexAnalyticNs64 Ω F S) (β : S.CoreArithmeticNs3758) (m : Ω →₀ ℤ) (o : Place Ω F → ℤ)
    (g : Place Ω F → R) (g' : Ω → R) (hm : ∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ)
    (ho : ∀ x, M.Over x β → o x = m (x.val (M.par β)))
    (hg : ∀ x, M.Over x β → o x ≠ 0 → g x = g' (x.val (M.par β))) :
    ∑ᶠ (x) (_ : M.Over x β), (o x : R) * g x = ∑ ξ ∈ m.support, (m ξ : R) * g' ξ := by
  choose pt matrix_linear_exists_lem_288 huniq using hm
  rw [finsum_cond_eq_sum_of_cond_iff (fun x => (o x : R) * g x) (p := fun x => M.Over x β)
    (t := m.support.attach.image fun ξ => pt ξ.1 ξ.2), Finset.sum_image,
    ← Finset.sum_attach m.support]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    obtain ⟨h1, h2⟩ := matrix_linear_exists_lem_288 ξ.1 ξ.2
    have h3 := ho _ h1
    rw [h2] at h3
    rw [hg _ h1 (h3 ▸ Finsupp.mem_support_iff.1 ξ.2), h2, h3]
  · intro ξ _ val_fld_48 _ h
    exact Subtype.ext ((matrix_linear_exists_lem_288 ξ.1 ξ.2).2.symm.trans ((congrArg (fun x => Place.val x (M.par β)) h).trans
      (matrix_linear_exists_lem_288 val_fld_48.1 val_fld_48.2).2))
  · intro x hx
    constructor
    · intro h
      have h0 : x.val (M.par β) ∈ m.support := by
        rw [Finsupp.mem_support_iff, ← ho x h]
        rintro h0
        simp [h0] at hx
      exact Finset.mem_image.2 ⟨⟨_, h0⟩, Finset.mem_attach _ _, (huniq _ h0 x ⟨h, rfl⟩).symm⟩
    · intro h
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 h
      exact (matrix_linear_exists_lem_288 ξ.1 ξ.2).1

variable [MatrixLinearNs232 Ω F] {t : Ω}

theorem matrixLinearDef_14 (k : ArtinGaloisNs206) (ht : CoreArithmeticValuesNs L t) (X : Frame Ω F) {b : ArtinGaloisDefsNs6 L t} {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M)
    (β : S.CoreArithmeticNs3758) {f : F} (hf : f ≠ 0) : ∃ (ε : ℝ) (j : ℤ) (m : Ω →₀ ℤ), (β ∉ S.convexMeasureDef_14 → j = 0) ∧
      (∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧
      (∀ x, M.Over x β → x.nat_deg_exists_lem f = m (x.val (M.par β))) ∧ matrixLinearDef_900 (M.v β.1 f) = ε ∧
      (M.idealIdealDef Ω β f : ℝ) = j + ∑ ξ ∈ m.support, (m ξ : ℝ) ∧
      (β ∈ S.convexMeasureDef_14 → matrixLinearDef_900 (M.v (S.matrix_linear_eq_lem_3368 β).1 f) = ε + j * M.mvpolyPolySuppDef β + ∑ ξ ∈ m.support, m ξ * matrixLinearDef_900 (b.1 ξ) ∧
        (M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) f : ℝ) = -j) ∧
      ∀ x, M.Over x β → x.nat_deg_exists_lem f = 0 → matrixLinearDef_900 (b.1 (x.val f)) =
        ε + j * matrixLinearDef_900 (b.1 (x.val (M.par β))) + ∑ ξ ∈ m.support, m ξ * matrixLinearDef_900 (b.1 (x.val (M.par β) - ξ)) := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := k.artin_galois_prop_lem_12 ht hM
  obtain ⟨e, j, m, u, he, hj, hm, hu, rfl, ho⟩ := k.loc.factor L Ω F t ht X b S M hM β f hf
  obtain ⟨-, c2, matrix_linear_eq_lem_12938, -⟩ := k.loc.coord L Ω F t ht X b S M hM β
  obtain ⟨d1, d2, -⟩ := k.loc.clear L Ω F t ht X b S M hM β
  have hz : M.par β ≠ 0 := fun h => by simp [h] at matrix_linear_eq_lem_12938
  have hξ : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by
    have := (d1 ξ (hm ξ hξ)).1
    simp [h] at this
  have hu1 := hu.2 β (by simp)
  have polynomial_rings_eq_lem_5442 : ArtinGaloisNs2252 fun a => (M.idealIdealDef Ω β a : ℝ) := fun a a' ha ha' => by simp [hV.matrix_eq_lem_2122 β a a' ha ha']
  have s1 : ∀ a, M.v β.1 a = 1 → M.idealIdealDef Ω β a = β.2.nat_deg_exists_lem (M.red β.1 a) := fun a ha => by
    simpa using hV.matrix_linear_eq_of_ideal_lem_72 β a 1 (by simpa using ha)
  have e1 := sum_exists_lem_8 polynomial_rings_eq_lem_5442 j m he hz hξ hu.matrix_linear_ne_zero_lem_18
  simp only [hV.combinatorics_graph_lt_lem_382 β e he, s1 _ matrix_linear_eq_lem_12938, (hM.par β).2.1, s1 _ hu1.1,
    β.2.combinatorics_graph_eq_zero_lem_632 hC hu1.2] at e1
  rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ)) fun ξ hξ => by
    rw [s1 _ (d1 ξ (hm ξ hξ)).1, (d1 ξ (hm ξ hξ)).2.1, (hM.par β).2.1]; simp] at e1
  refine ⟨matrixLinearDef_900 (b.1 e), j, m, hj, fun ξ hξ => c2 ξ (hm ξ hξ), ho, ?_, by simpa using e1, fun hβ => ⟨?_, ?_⟩, ?_⟩
  · have := sum_exists_lem_8 (artin_galois_eq_lem_8772 (M.v β.1)) j m he hz hξ hu.matrix_linear_ne_zero_lem_18
    rw [Finset.sum_eq_zero fun ξ hξ => by rw [(d1 ξ (hm ξ hξ)).1, matrix_linear_eq_zero_lem_146, mul_zero]] at this
    simpa [hM.ext, matrix_linear_eq_lem_12938, hu1.1, matrix_linear_eq_zero_lem_146] using this
  · have := sum_exists_lem_8 (artin_galois_eq_lem_8772 (M.v (S.matrix_linear_eq_lem_3368 β).1)) j m he hz hξ hu.matrix_linear_ne_zero_lem_18
    rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ) * matrixLinearDef_900 (b.1 ξ)) fun ξ hξ => by
      rw [(d1 ξ (hm ξ hξ)).2.2 hβ]] at this
    simpa [hM.ext, hu.combinatorics_graph_mem_lem_92, matrix_linear_eq_zero_lem_146, ComplexAnalyticNs64.mvpolyPolySuppDef] using this
  · have h1 := k.MatrixLinearNs108 ht hM β hf
    have h2 := transfer (R := ℤ) M β m _ (fun _ => 1) (fun _ => 1) (fun ξ hξ => c2 ξ (hm ξ hξ)) ho fun _ _ _ => rfl
    simp only [Int.cast_id, mul_one] at h2
    rw [h2, if_pos hβ] at h1
    have h3 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h3 e1
    linarith
  · intro x hx h0
    have hp : x.suppSumProdDef 0 (M.par β) := (hM.par β).1.1 x hx
    rw [← artin_galois_eq_lem_4442 b.1 h0, sum_exists_lem_8 (artin_galois_eq_lem_9582 hC b.1 x) j m he hz hξ hu.matrix_linear_ne_zero_lem_18,
      artin_galois_eq_lem_4442 b.1 (hC.val_fld_270 Ω F x e he), x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816,
      artin_galois_eq_lem_4442 b.1 (hu.1 x hx).1, CombinatoricsGraphDenseNs.combinatorics_graph_eq_lem_4692 b.1 (hu.1 x hx).2, matrix_linear_eq_zero_lem_146, add_zero]
    congr 1
    · congr 1
      by_cases hβ : β ∈ S.convexMeasureDef_14
      · rw [artin_galois_eq_lem_4442 b.1 (d2 hβ x hx)]
      · simp [hj hβ]
    · refine Finset.sum_congr rfl fun ξ h => ?_
      have core_arithmetic_eq_lem_15176 : x.val (M.par β - algebraMap Ω F ξ) = x.val (M.par β) - ξ := by
        rw [x.artin_galois_mem_lem_14 hC hp (x.artin_galois_eq_lem_1500 hC.val_fld_270 ξ), x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
      have coeff_ne_zero_of_val_lem : x.val (M.par β) - ξ ≠ 0 := fun h' => Finsupp.mem_support_iff.1 h (by
        rw [← sub_eq_zero.1 h', ← ho x hx, h0])
      rw [artin_galois_eq_lem_4442 b.1 ((x.core_arithmetic_iff_lem_16 hC (hξ ξ h)
        (x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 hp (x.artin_galois_eq_lem_1500 hC.val_fld_270 ξ))).1 (core_arithmetic_eq_lem_15176 ▸ coeff_ne_zero_of_val_lem)), core_arithmetic_eq_lem_15176]

end LinearRecurrenceSymbolsNs

theorem artin_galois_eq_lem_6270 : IsArtinGaloisEqPred822 := by
  intro k L Ω F _ _ _ _ _ _ t ht X b S M hM β f f' hf hf' hd
  obtain ⟨ε, j, m, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := LinearRecurrenceSymbolsNs.matrixLinearDef_14 k ht X hM β hf
  obtain ⟨ε', j', m', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352⟩ := LinearRecurrenceSymbolsNs.matrixLinearDef_14 k ht X hM β hf'
  have hs : ∑ ξ ∈ m.support, (m ξ : ℝ) * ∑ val_fld_48 ∈ m'.support, m' val_fld_48 * matrixLinearDef_900 (b.1 (ξ - val_fld_48)) =
      ∑ val_fld_48 ∈ m'.support, (m' val_fld_48 : ℝ) * ∑ ξ ∈ m.support, m ξ * matrixLinearDef_900 (b.1 (val_fld_48 - ξ)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun val_fld_48 _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [b.1.map_sub_swap]
    ring
  unfold sumDef_500
  rw [LinearRecurrenceSymbolsNs.transfer M β m _ _ (fun ξ => ε' + j' * matrixLinearDef_900 (b.1 ξ) + ∑ val_fld_48 ∈ m'.support, m' val_fld_48 * matrixLinearDef_900 (b.1 (ξ - val_fld_48))) a2 a3
      fun x hx h => val_fld_2352 x hx ((hd x hx).resolve_left h),
    LinearRecurrenceSymbolsNs.transfer M β m' _ _ (fun ξ => ε + j * matrixLinearDef_900 (b.1 ξ) + ∑ val_fld_48 ∈ m.support, m val_fld_48 * matrixLinearDef_900 (b.1 (ξ - val_fld_48))) polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
      fun x hx h => a7 x hx ((hd x hx).resolve_right h), polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690, polynomial_rings_le_lem_1056, core_arithmetic_le_lem_4402]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ (j : ℝ), mul_left_comm _ (j' : ℝ),
    ← Finset.mul_sum, hs]
  by_cases hβ : β ∈ S.convexMeasureDef_14
  · rw [if_pos hβ, if_pos hβ, (polynomial_rings_exists_lem_148 hβ).1, (polynomial_rings_exists_lem_148 hβ).2, (val_fld_2500 hβ).1, (val_fld_2500 hβ).2]
    ring
  · rw [if_neg hβ, if_neg hβ, a1 hβ, mvpoly_poly_eq_lem_1986 hβ]
    push_cast
    ring

end Arithmetic2.Parshin.Inter
