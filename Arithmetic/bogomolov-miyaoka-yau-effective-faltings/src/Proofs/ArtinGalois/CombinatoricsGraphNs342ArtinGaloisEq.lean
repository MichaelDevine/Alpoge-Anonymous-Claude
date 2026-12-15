import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem artin_galois_eq_lem_7952 : IsArtinGaloisEqPred1696 := by
  intro G K hL hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c hc
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hR := G.val_fld_1726.mean L Ω t hB
  have cp := zero_le.trans_lt (hc.2 hβ)
  have c0 : c ≠ 0 := (map_ne_zero _).mp cp.ne'
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S M hM β c c0 hc
  obtain ⟨R, V, hW, hz⟩ := (G.matrix_linear_dvd_of_ideal_prime_lem L Ω F t hB b m _ hm.1).2.2.2
  obtain ⟨i⟩ := R.pos
  obtain ⟨rfl, matrix_linear_mem_lem_1776⟩ := hz i
  have matrix_linear_ne_zero_lem_38 := (hW.frame i).2
  rw [matrix_linear_mem_lem_1776] at matrix_linear_ne_zero_lem_38
  let E := IntermediateField.adjoin L {(R.X i).x}
  let A : Submonoid F :=
    { carrier := {a | ∃ e : Ω, V.v i (e • a) = 1 ∧ V.red i (e • a) ∈ E}
      one_mem' := ⟨1, by simp, by rw [one_smul, hW.ideal_iff_lem_106]; exact one_mem E⟩
      mul_mem' := fun ⟨e, h1, h2⟩ ⟨e', h3, h4⟩ => ⟨e * e', by rw [← smul_mul_smul_comm, map_mul, h1, h3, one_mul], by
        rw [← smul_mul_smul_comm, hW.zmod_le_lem_74 _ _ _ h1.le h3.le]
        exact mul_mem h2 h4⟩ }
  have zp : ∀ a ∈ A, ∀ j : ℤ, a ^ j ∈ A := by
    rintro a ⟨e, h1, h2⟩ j
    have e1 : e ^ j • a ^ j = (e • a) ^ j := by rw [Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀]
    exact ⟨e ^ j, by rw [e1, map_zpow₀, h1, one_zpow], by rw [e1, hW.abs_eq_lem_188 h1]; exact zpow_mem h2 j⟩
  have sum_ne_zero_of_abs_lem : ∀ (e : Ω) a, V.v i (e • a - 1) < 1 → a ∈ A := fun e a h =>
    have h1 := CombinatoricsGraphDenseNs.combinatorics_graph_eq_lem_4692 _ h
    ⟨e, h1, by rw [(hW.zmod_iff_lem_40 h1.le (map_one _).le).mpr h, hW.ideal_iff_lem_106]; exact one_mem E⟩
  have lin : ∀ ξ, M.par β - algebraMap Ω F ξ ∈ A := fun ξ => by
    rcases le_or_gt (b.1 (ξ / c)) 1 with h | h
    · obtain ⟨l, hl⟩ := hR.residue b _ h
      have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = M.par β / algebraMap Ω F c - algebraMap Ω F (ξ / c) := by
        rw [Algebra.smul_def, map_inv₀, map_div₀]
        field_simp
      refine ⟨c⁻¹, by rw [e1, (hm.1 _).2, max_eq_left h], ?_⟩
      rw [e1, hW.core_arithmetic_eq_lem_7778 hm.1.combinatorics_graph_eq_lem_6374.le ((hW.ext i _).le.trans h), matrix_linear_ne_zero_lem_38, hW.core_arithmetic_eq_lem_18132 (b.artin_galois_exists_lem_4 l) hl]
      exact sub_mem (IntermediateField.mem_adjoin_simple_self L _) (E.algebraMap_mem l)
    · have h_step_hyp_62758 : algebraMap Ω F ξ ≠ 0 := (map_ne_zero _).mpr fun e => by simp [e] at h
      refine sum_ne_zero_of_abs_lem (-ξ⁻¹) _ ?_
      rw [show (-ξ⁻¹) • (M.par β - algebraMap Ω F ξ) - 1 = (-(ξ / c)⁻¹) •     (M.par β / algebraMap Ω F c) by
        simp only [Algebra.smul_def, map_neg, map_inv₀, map_div₀]
        field_simp
        ring, hW.core_arithmetic_le_lem_834, hm.1.combinatorics_graph_eq_lem_6374, mul_one, Valuation.map_neg, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  obtain ⟨pt, matrix_linear_exists_lem_288⟩ := hL L (R.K i) (R.X i).x (eq_top_iff.mpr fun y _ => by
    obtain ⟨f, hf, rfl⟩ := hW.prop_fld_1048 i y
    rcases hf.eq_or_lt with h | h
    swap
    · exact (hW.core_arithmetic_eq_zero_lem_196 i f hf).mpr h ▸ zero_mem _
    obtain ⟨e, k, n, u, he, -, -, hu, matrix_linear_eq_lem_13958, -⟩ := K.factor L Ω F t hB X b S M hM β f fun e => by simp [e] at h
    have u1 := (hI L Ω F t hB X b S M hM β c _ c0 hc hm).1 u hu.core_arithmetic_iff_lem_306
    rw [β.2.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (c := 1) (by simpa using (hu.2 β (.inl rfl)).2),
      map_one, map_one] at u1
    obtain ⟨d, h1, h2⟩ : f ∈ A := by
      rw [matrix_linear_eq_lem_13958, Algebra.smul_def]
      exact A.mul_mem (sum_ne_zero_of_abs_lem e⁻¹ _ (by simp [Algebra.smul_def, he])) (A.mul_mem (A.mul_mem
        (zp _ (by simpa using lin 0) k) (A.prod_mem fun ξ _ => zp _ (lin ξ) _)) (sum_ne_zero_of_abs_lem 1 u (by rwa [one_smul])))
    obtain ⟨l, convexMeasureDef_642, -, hl⟩ := hW.core_arithmetic_ne_zero_lem_562 hR (e := d) (by rwa [hW.core_arithmetic_le_lem_834, h, mul_one] at h1) hf
    simpa [hl, convexMeasureDef_642] using mul_mem (E.algebraMap_mem l⁻¹) h2)
  choose! r hr using hR.residue b
  refine ⟨⟨R.K i, R.X i, pt, matrix_linear_exists_lem_288, V.v i, V.red i, V.z i, fun x => if b.1 c < b.1 (x.val (M.par β)) then none
    else some (r (x.val (M.par β) / c))⟩, hc, hm, ⟨fun _ => hW.ext i, fun _ _ _ => rfl, fun _ => hW.zmod_le_lem_42 i,
      fun _ => hW.zmod_le_lem_74 i, fun _ => hW.val_iff_lem_208 i, fun _ => hW.core_arithmetic_eq_zero_lem_196 i, fun _ => hW.prop_fld_1048 i,
      fun _ => hW.frame i⟩, matrix_linear_mem_lem_1776, fun x _ => by simp, fun x _ l => ?_⟩
  dsimp only
  split_ifs with h
  · refine iff_of_false id fun h1 => ?_
    have := b.1.map_add_le h1.le (b.artin_galois_exists_lem_4 l)
    rw [sub_add_cancel, map_div₀, div_le_one₀ cp] at this
    exact this.not_gt h
  · have h1 := hr (x.val (M.par β) / c) (by rw [map_div₀, div_le_one₀ cp]; exact not_lt.mp h)
    refine ⟨fun e => Option.some.inj e ▸ h1, fun h2 => congrArg some (not_not.mp fun e => ?_)⟩
    have := b.1.map_sub_lt h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub, b.core_arithmetic_le_lem_50 (sub_ne_zero.mpr e)] at this
    exact lt_irrefl _ this

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
