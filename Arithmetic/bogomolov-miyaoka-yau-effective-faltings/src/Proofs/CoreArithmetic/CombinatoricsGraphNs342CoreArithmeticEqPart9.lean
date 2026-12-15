import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_4238 : IsArtinGaloisEqPred1680 := by
  intro G K hS L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  have hM' := K.fill L Ω F t hB X b S M hM
  have size : ∀ β c m, c ≠ 0 → M.IsCoreArithmeticLePred340 b.1 β c m → m (M.par β) = b.1 c ∧
      (β ∈ S.convexMeasureDef_14 → m (M.par (S.matrix_linear_eq_lem_3368 β)) = M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) * (b.1 c)⁻¹) := by
    intro β c m hc hm
    have h1 := hm.1.combinatorics_graph_eq_lem_3662 hc 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h1
    refine ⟨h1, fun hβ => ?_⟩
    obtain ⟨c0, -, -, hxy⟩ := (hM.par β).2.2 hβ
    rw [eq_mul_inv_iff_mul_eq₀ ((map_ne_zero _).mpr hc), ← h1, mul_comm, ← map_mul, hxy, hm.1.combinatorics_graph_eq_lem_1312,
      ← hV.ext (S.matrix_linear_eq_lem_3368 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have sum_ne_zero_of_abs_lem : ∀ β c m, c ≠ 0 → M.CoreArithmeticNs2922 b.1 β c → M.IsCoreArithmeticLePred340 b.1 β c m → ∀ a ∈ M.CoreArithmeticNs16 β,
      m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1 := by
    intro β c m hc h hm a ha
    obtain ⟨s1, s2⟩ := size β c m hc hm
    have m1 := s1.trans_lt h.1
    have log_sum_prod_exists_lem : m (M.par (S.matrix_linear_eq_lem_3368 β)) < 1 := by
      by_cases hβ : β ∈ S.convexMeasureDef_14
      · rw [s2 hβ, mul_inv_lt_iff₀ (zero_le.trans_lt (h.2 hβ)), one_mul]
        exact h.2 hβ
      · rwa [S.core_arithmetic_iff_lem_156.mp hβ]
    obtain ⟨e, -, a', h1, a'', h2, he⟩ := (K.split L Ω F t hB X b S M hM β).2 a ha
    obtain ⟨x, hx⟩ := hM'.core_arithmetic_le_of_exp_norm_lem β
    have hx' := M.core_arithmetic_iff_lem_572.mpr hx
    have small : ∀ γ, M.Over x γ → ∀ f ∈ M.CoreArithmeticNs16 β, x.suppSumProdDef 0 (M.par γ * f) ∧ b.1 (x.val (M.par γ * f)) < 1 := by
      intro γ hγ f hf
      have r := (hM.par γ).1.1 x hγ
      have f1 := b.1.map_add_le ((hM'.value β f hf).2 x hx).le (b.artin_galois_exists_lem_4 (β.2.val (M.red β.1 f)))
      rw [sub_add_cancel] at f1
      refine ⟨x.matrix_linear_le_lem_176 hC.val_eq_lem_308 r (hf.1 x hx), ?_⟩
      rw [x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 r (hf.1 x hx), map_mul]
      exact mul_lt_one_of_lt_of_le ((K.coord L Ω F t hB X b S M hM γ).1 x hγ).1.1 f1
    obtain ⟨p1, p2⟩ := small β hx a' h1
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := small _ hx' a'' h2
    have v := (hM'.value β a ha).2 x hx
    generalize algebraMap L Ω (β.2.val (M.red β.1 a)) = l at v ⊢
    have r := x.artin_galois_eq_lem_1500 hC.val_fld_270 e
    rw [he, x.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (hC.artinGaloisDef_482 _ _ _ _ _ _ r p1) witt_subspace_eq_lem_336,
      x.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 r p1,
      x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816] at v
    have w := b.1.map_sub_lt (b.1.map_sub_lt v p2) core_arithmetic_exists_lem_182
    rw [show a - algebraMap Ω F l = algebraMap Ω F (e - l) + M.par β * a' + M.par (S.matrix_linear_eq_lem_3368 β) * a'' by
      rw [he, map_sub]
      ring]
    refine m.map_add_lt (m.map_add_lt ?_ ?_) ?_
    · rw [hm.1.combinatorics_graph_eq_lem_1312]
      convert w using 2
      ring
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le m1 (hm.2 _ h1)
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le log_sum_prod_exists_lem (hm.2 _ h2)
  intro β c m hc h hm
  have sep : ∀ γ, γ ≠ β → γ ≠ S.matrix_linear_eq_lem_3368 β → ∃ a ∈ M.CoreArithmeticNs16 γ, m a < 1 ∧ γ.2.val (M.red γ.1 a) = 1 := fun γ h1 h2 => by
    obtain ⟨a, -, a2, a3, polynomial_rings_le_lem_1128⟩ := hS L Ω F t hB X b S M hM β γ ∅ h1 h2
    have := sum_ne_zero_of_abs_lem β c m hc h hm a (a2 β (by simp))
    rw [a3, map_zero, map_zero, sub_zero] at this
    exact ⟨a, a2 γ (by simp), this, polynomial_rings_le_lem_1128⟩
  refine ⟨sum_ne_zero_of_abs_lem β c m hc h hm, ?_, fun γ c' hc' h' hm' => ?_, fun hβ => ?_⟩
  · rintro i rfl
    have := hC.val_fld_5518 L (S.K i)
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := (Set.infinite_range_of_injective
      (sigma_mk_injective (β := fun i => Place L (S.K i)) (i := i))).exists_notMem_finset {β, S.matrix_linear_eq_lem_3368 β}
    obtain ⟨a, a1, a2, a3⟩ := sep ⟨i, P⟩ (fun h => hP (by simp [h])) fun h => hP (by simp [h])
    rw [(hV.core_arithmetic_eq_zero_lem_196 _ _ a2.le).mpr a2, (P.matrix_linear_iff_lem_4 hC (.inl rfl)).mpr (.inl rfl)] at a3
    exact zero_ne_one a3
  · by_contra hn
    obtain ⟨a, a1, a2, a3⟩ := sep γ (not_or.mp hn).1 (not_or.mp hn).2
    have := sum_ne_zero_of_abs_lem γ c' m hc' h' hm' a a1
    rw [a3, map_one, map_one] at this
    exact a2.ne (CombinatoricsGraphDenseNs.combinatorics_graph_eq_lem_4692 m this)
  · have x0 : M.par β ≠ 0 := fun h => hm.1.matrix_linear_ne_zero_lem_18 (by rw [h, zero_div])
    rw [(size β c m hc hm).2 hβ, artin_galois_le_lem_1172 ((map_ne_zero _).mpr x0) (inv_ne_zero ((map_ne_zero _).mpr hc)), log_le_lem_40]
    rfl

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
