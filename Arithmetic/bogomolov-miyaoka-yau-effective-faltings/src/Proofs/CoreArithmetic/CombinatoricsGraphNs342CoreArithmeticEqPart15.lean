import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_9082 : IsArtinGaloisEqPred1250 := by
  intro G K hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c C hc l a e e₁ e₂ he he₁ he₂
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hR := G.val_fld_1726.mean L Ω t hB
  have hV := hM.toCoreArithmeticNs1792
  have hW := hc.verts
  have polynomial_rings_eq_of_inj_prod_lem := (K.val_fld_4610 L Ω F t hB X b).2
  have g1 := fun i => (polynomial_rings_eq_of_inj_prod_lem S M.toCoreArithmeticNs3360 hV i).2.1
  have g2 := (polynomial_rings_eq_of_inj_prod_lem _ _ hW ()).2.1
  obtain ⟨coeff_eq_zero_lem_232, linear_recurrence_le_lem_88, h_eq_hyp_4736, -⟩ := K.coord L Ω F t hB X b S M hM β
  obtain ⟨log_height_finrank_ne_zero_lem_6, log_height_finrank_exists_lem_10, -⟩ := K.clear L Ω F t hB X b S M hM β
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using hc.sum_mem_of_ideal_lem_10.2 hβ
  have h_le_hyp_10988 : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc0
  have hbc : b.1 c ≠ 0 := (map_ne_zero _).mpr hc0
  have ha : a ≠ 0 := by
    rintro rfl
    simp at he
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at h_eq_hyp_4736
  obtain ⟨h_eq_hyp_5250, hx1, hx2⟩ := hM.par β
  obtain ⟨c0, h_le_hyp_9722, -, hxy⟩ := hx2 hβ
  have hy1 := (K.coord L Ω F t hB X b S M hM (S.matrix_linear_eq_lem_3368 β)).2.2.1
  have hy0 : M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := fun h => by simp [h] at hy1
  have hz : ArtinGaloisNs1820 b.1 C.m C.z := hc.coord ▸ hc.mid.1
  have hfr : C.red C.z = C.X.x := (hW.frame ()).2
  let P : Place L (C.coreArithmeticDef_86.K ()) := C.pt l
  let φ : F → ℤ := fun a => witt_subspace_eq_zero_lem (fun x => M.Over x β ∧ C.τ x = l) a - (C.artin_galois_prop_lem_12.o Ω () P a +
    (if l = none then M.toCoreArithmeticNs3360.o Ω β.1 β.2 a else 0) +
    if l = some 0 then M.toCoreArithmeticNs3360.o Ω (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2 a else 0)
  have key : ∀ (ξ : Ω) (r : L), b.1 (ξ / c - algebraMap L Ω r) < 1 →
      C.artin_galois_prop_lem_12.o Ω () P (M.par β - algebraMap Ω F ξ) = if l = none then -1 else if l = some r then 1 else 0 := by
    intro ξ r hr
    have hb : b.1 (ξ / c) ≤ 1 := by
      have := b.1.map_add_le hr.le (b.artin_galois_exists_lem_4 r)
      rwa [sub_add_cancel] at this
    have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = C.z - algebraMap Ω F (ξ / c) := by
      rw [hc.coord, Algebra.smul_def, map_inv₀, map_div₀]
      field_simp
    have e2 : C.m (C.z - algebraMap Ω F (ξ / c)) = 1 := by rw [(hz _).2, max_eq_left hb]
    have matrix_linear_eq_lem_9940 : C.red (C.z - algebraMap Ω F (ξ / c)) = C.X.x - algebraMap L C.K r := by
      have h1 := hW.core_arithmetic_eq_lem_7778 (i := ()) (f := C.z) (f' := algebraMap Ω F (ξ / c)) hz.combinatorics_graph_eq_lem_6374.le ((hz.combinatorics_graph_eq_lem_1312 _).le.trans hb)
      have h2 := hW.core_arithmetic_eq_lem_18132 (i := ()) (b.artin_galois_exists_lem_4 r) hr
      exact h1.trans (congrArg₂ (· - ·) hfr h2)
    have matrix_linear_eq_lem_662 := hW.core_arithmetic_eq_lem_3826 hC hR P (c := c⁻¹) (a := M.par β - algebraMap Ω F ξ) (by rw [e1]; exact e2)
    rw [e1] at matrix_linear_eq_lem_662
    have matrix_linear_eq_lem_8308 : C.artin_galois_prop_lem_12.o Ω () P (M.par β - algebraMap Ω F ξ) = (C.pt l).nat_deg_exists_lem (C.X.x - algebraMap L C.K r) :=
      matrix_linear_eq_lem_662.trans (congrArg _ matrix_linear_eq_lem_9940)
    rw [matrix_linear_eq_lem_8308]
    rcases l with _ | l
    · simpa using C.line.inf r
    · simpa using C.line.fin l r
  obtain ⟨e0, k, m, u, he0, -, hm, hu, rfl, -⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have main := core_arithmetic_eq_zero_of_supp_lem φ ?_ he0 hx0 hu.matrix_linear_ne_zero_lem_18 k m ?_ (.inr ?_) ?_ ?_
  · rw [← hV.core_arithmetic_eq_lem_3826 hC hR _ he₁, ← hV.core_arithmetic_eq_lem_3826 hC hR _ he₂]
    have := hW.core_arithmetic_eq_lem_3826 hC hR P he
    exact (sub_eq_zero.mp main).trans (by rw [this])
  · intro a a' ha ha'
    simp only [φ, core_arithmetic_eq_lem_17850 hC _ ha ha', hV.core_arithmetic_eq_lem_16186 hC hR (g1 _) _ ha ha', hW.core_arithmetic_eq_lem_16186 hC hR g2 P ha ha']
    split_ifs <;> ring
  · simp only [φ, hV.core_arithmetic_eq_zero_lem_750 hC hR _ he0, hW.core_arithmetic_eq_zero_lem_750 hC hR P he0,
      core_arithmetic_ne_zero_lem_580 fun x _ => hC.val_fld_270 _ _ x e0 he0]
    simp
  · have h1 := key 0 0 (by simp)
    rw [map_zero, sub_zero] at h1
    have h2 := hV.core_arithmetic_eq_lem_16186 hC hR (g1 _) (S.matrix_linear_eq_lem_3368 β).2 hx0 hy0
    rw [hxy, hV.core_arithmetic_eq_zero_lem_750 hC hR _ h_le_hyp_9722, hV.core_arithmetic_eq_lem_10024 hC hR _ hy1, (hM.par (S.matrix_linear_eq_lem_3368 β)).2.1] at h2
    have matrix_linear_mem_lem_1776 := core_arithmetic_ne_zero_lem_580 (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => log_height_finrank_exists_lem_10 hβ x hx.1
    simp only [φ, h1, hV.core_arithmetic_eq_lem_10024 hC hR _ h_eq_hyp_4736, hx1, matrix_linear_mem_lem_1776]
    rcases l with _ | l
    · simp
    · split_ifs <;> first | omega | contradiction
  · have u1 := hu.2 β (.inl rfl)
    have core_arithmetic_eq_lem_20322 := hu.2 (S.matrix_linear_eq_lem_3368 β) (.inr rfl)
    have h1 := (hI L Ω F t hB X b S M hM β c C.m hc0 hc.sum_mem_of_ideal_lem_10 hc.mid).1 u hu.core_arithmetic_iff_lem_306
    rw [β.2.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (c := 1) (by simpa using u1.2), map_one] at h1
    have h2 := hW.core_arithmetic_ne_zero_lem_508 hC hR g2 P (a := algebraMap Ω F 1) (a' := u) (by simpa [CutOutInWeight.artin_galois_prop_lem_12] using h1)
    rw [hW.core_arithmetic_eq_zero_lem_750 hC hR P one_ne_zero] at h2
    have matrix_linear_mem_lem_1776 := core_arithmetic_ne_zero_lem_580 (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => (hu.1 x hx.1).1
    simp only [φ, h2, hV.core_arithmetic_eq_lem_10024 hC hR _ u1.1, hV.core_arithmetic_eq_lem_10024 hC hR _ core_arithmetic_eq_lem_20322.1, β.2.combinatorics_graph_eq_zero_lem_632 hC u1.2,
      (S.matrix_linear_eq_lem_3368 β).2.combinatorics_graph_eq_zero_lem_632 hC core_arithmetic_eq_lem_20322.2, matrix_linear_mem_lem_1776]
    simp
  · intro ξ hξ
    have hmid := hm ξ hξ
    obtain ⟨d1, d2, -⟩ := log_height_finrank_ne_zero_lem_6 ξ hmid
    have coeff_ne_zero_of_val_lem : M.par β - algebraMap Ω F ξ ≠ 0 := fun h => by simp [h] at d1
    have h_ne_zero_hyp_416 : ξ ≠ 0 := by
      rintro rfl
      simpa using hmid.2 hβ
    refine ⟨coeff_ne_zero_of_val_lem, ?_⟩
    obtain ⟨y, ⟨hy, hyv⟩, h_step_hyp_306⟩ := linear_recurrence_le_lem_88 ξ hmid
    have matrix_linear_mem_lem_1776 : witt_subspace_eq_zero_lem (fun x => M.Over x β ∧ C.τ x = l) (M.par β - algebraMap Ω F ξ) = if C.τ y = l then 1 else 0 := by
      rw [sum_mem_lem_710 _ _ {y}, Finset.sum_singleton]
      · have := (coeff_eq_zero_lem_232 y hy).2
        rw [hyv] at this
        simp [hy, this]
      · intro x hx h0
        refine Finset.mem_singleton.mpr (h_step_hyp_306 x ⟨hx.1, ?_⟩)
        have r1 := h_eq_hyp_5250.1 x hx.1
        have r2 := x.artin_galois_eq_lem_1500 hC.val_fld_270 ξ
        have matrix_linear_le_lem_238 := (x.core_arithmetic_iff_lem_16 hC coeff_ne_zero_of_val_lem (x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 r1 r2)).not.mpr h0
        rw [not_not, x.artin_galois_mem_lem_14 hC r1 r2, x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816] at matrix_linear_le_lem_238
        exact sub_eq_zero.mp matrix_linear_le_lem_238
    have core_arithmetic_eq_lem_18972 : M.par β - algebraMap Ω F ξ - algebraMap Ω F (-ξ) = M.par β := by simp
    have polynomial_rings_le_lem_1078 := hV.core_arithmetic_ne_zero_lem_508 hC hR (g1 _) (S.matrix_linear_eq_lem_3368 β).2 (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
      (by rw [core_arithmetic_eq_lem_18972, hV.ext, Valuation.map_neg]; exact hmid.2 hβ)
    rw [hV.core_arithmetic_eq_zero_lem_750 hC hR _ (neg_ne_zero.mpr h_ne_zero_hyp_416)] at polynomial_rings_le_lem_1078
    simp only [φ, matrix_linear_mem_lem_1776, polynomial_rings_le_lem_1078, hV.core_arithmetic_eq_lem_10024 hC hR _ d1, d2, hx1]
    rcases hτ : C.τ y with _ | r
    · have hlt := (hc.out y hy).mp hτ
      rw [hyv] at hlt
      have h_step_hyp_62116 := hc.mid.1.combinatorics_graph_eq_lem_3662 hc0 0
      rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h_step_hyp_62116
      have core_arithmetic_le_lem_1400 := hW.core_arithmetic_ne_zero_lem_508 hC hR g2 P (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
        (by rw [core_arithmetic_eq_lem_18972, hW.ext, Valuation.map_neg]; exact h_step_hyp_62116.le.trans_lt hlt)
      rw [hW.core_arithmetic_eq_zero_lem_750 hC hR _ (neg_ne_zero.mpr h_ne_zero_hyp_416)] at core_arithmetic_le_lem_1400
      rw [core_arithmetic_le_lem_1400]
      rcases l with _ | l <;> simp
    · rw [key ξ r (hyv ▸ (hc.dir y hy r).mp hτ)]
      rcases l with _ | l
      · simp
      · simp [eq_comm]

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
