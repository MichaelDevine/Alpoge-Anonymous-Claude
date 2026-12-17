import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_sym_2086 : AuxNs3760 := by
  intro G h_step_46992 h_step_8071 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β y hy
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  obtain ⟨-, -, x1, aux_sym_9368⟩ := h_step_46992 L Ω F t hB X b S M hM β
  have h_step_42461 := M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hV β (b.alg_hom_le_lem (β.2.val y))
  suffices h : ∃ a ∈ M.AuxStruct4 β, M.red β.1 a = y - algebraMap L _ (β.2.val y) ∧ (β ∈ S.aux_decl_114 → M.v (S.aux_sym_2786 β).1 a < 1) by
    obtain ⟨a, a1, a2, a3⟩ := h
    refine ⟨_, (M.ring hC β).add_mem a1 h_step_42461, ?_, fun hβ => ?_⟩
    · rw [hV.aux_sym_3771 _ _ _ a1.2.1 h_step_42461.2.1, a2, hV.aux_sym_4371, sub_add_cancel]
    · rw [hV.aux_sym_3771 _ _ _ a1.2.2 h_step_42461.2.2, (hV.aux_sym_2057 _ _ a1.2.2).mpr (a3 hβ), hV.aux_sym_4371, zero_add]
  have h1 := β.2.alg_hom_lem_99 hC hy
  generalize y - algebraMap L _ (β.2.val y) = y' at h1
  rcases eq_or_ne y' 0 with rfl | aux_sym_3129
  · exact ⟨0, (M.ring hC β).zero_mem, hV.aux_eq_zero_lem_566 _, fun _ => by simp⟩
  obtain ⟨f, hf, rfl⟩ := hV.fld_1338 β.1 y'
  have f1 := (hV.aux_iff_lem_2068 hf).mpr aux_sym_3129
  obtain ⟨e, k, m, u, he, -, hm, hu, aux_sym_10896, -⟩ := hF L Ω F t hB X b S M hM β f fun h => by simp [h] at f1
  have cl := fun ξ hξ => (h_step_8071 L Ω F t hB X b S M hM β).1 ξ (hm ξ hξ)
  have aux_sym_6612 := (hV.aux_iff_lem_2068 x1.le).mp x1
  obtain ⟨p1, j, p2⟩ : M.v β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 ∧
      ∃ j : ℤ, M.red β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = M.red β.1 (M.par β) ^ j :=
    Finset.prod_induction _ (fun g => M.v β.1 g = 1 ∧ ∃ j : ℤ, M.red β.1 g = M.red β.1 (M.par β) ^ j)
      (fun g g' ⟨h1, j, h2⟩ ⟨h3, j', h4⟩ => ⟨by rw [map_mul, h1, h3, one_mul], j + j', by
        rw [hV.aux_sym_6601 _ _ _ h1.le h3.le, h2, h4, zpow_add₀ aux_sym_6612]⟩) ⟨map_one _, 0, by rw [hV.aux_lem_22769, zpow_zero]⟩
      fun ξ hξ => ⟨by rw [map_zpow₀, (cl ξ hξ).1, one_zpow], m ξ, by rw [hV.aux_eq_lem_1979 (cl ξ hξ).1, (cl ξ hξ).2.1]⟩
  generalize (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at *
  obtain ⟨u1, aux_sym_8753⟩ := hu.2 β (.inl rfl)
  have aux_sym_9900 : ∀ i : ℤ, M.v β.1 (M.par β ^ i) = 1 := fun i => by rw [map_zpow₀, x1, one_zpow]
  have be : b.1 e = 1 := by rwa [aux_sym_10896, hV.aux_eq_lem_1998, map_mul, map_mul, aux_sym_9900, p1, u1, mul_one, mul_one, mul_one] at f1
  have e1 : M.red β.1 f = M.red β.1 (e • (M.par β ^ (k + j) * u)) := by
    have h0 := (hV.ext β.1 e).trans be
    have h2 := hV.aux_le_lem_6363 (aux_sym_9900 k).le p1.le
    rw [aux_sym_10896, Algebra.smul_def, Algebra.smul_def, hV.aux_sym_6601 _ _ _ h0.le (hV.aux_le_lem_6363 h2 u1.le),
      hV.aux_sym_6601 _ _ _ h0.le (hV.aux_le_lem_6363 (aux_sym_9900 _).le u1.le), hV.aux_sym_6601 _ _ _ h2 u1.le,
      hV.aux_sym_6601 _ _ _ (aux_sym_9900 _).le u1.le, hV.aux_sym_6601 _ _ _ (aux_sym_9900 k).le p1.le, p2, hV.aux_eq_lem_1979 x1, hV.aux_eq_lem_1979 x1,
      zpow_add₀ aux_sym_6612]
  obtain ⟨l, aux_sym_7933, -, hl⟩ := hV.alg_hom_ne_zero_lem_35 (G.fld_761.mean L Ω t hB) be (hV.aux_le_lem_6363 (aux_sym_9900 (k + j)).le u1.le)
  have h2 := h1.resolve_left aux_sym_3129
  rw [e1, hl, β.2.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 aux_sym_7933, hV.aux_sym_6601 _ _ _ (aux_sym_9900 _).le u1.le, hV.aux_eq_lem_1979 x1,
    hC.aux_sym_7194 _ _ _ _ _ (zpow_ne_zero _ aux_sym_6612) (β.2.aux_ne_zero_lem_919 hC aux_sym_8753), β.2.aux_eq_lem_11419 hC.aux_sym_7194 aux_sym_6612,
    (hM.par β).2.1, β.2.aux_eq_zero_lem_2154 hC aux_sym_8753] at h2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + j by omega)
  rw [hn, zpow_natCast] at e1
  refine ⟨_, ?_, e1.symm, fun hβ => ?_⟩
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hV β be.le)
      ((M.ring hC β).mul_mem (M.aux_mem_lem_1924 hC β (hM.par β).1 n) hu.aux_lem_8092)
  · rw [hV.aux_eq_lem_1998, be, map_mul, hu.aux_eq_lem_3950, one_mul, mul_one, map_pow, pow_lt_one_iff (by omega)]
    exact (iff_of_nnreal_lem_11 ((map_ne_zero (M.v (S.aux_sym_2786 β).1)).mpr fun h => by simp [h] at x1)).mp (aux_sym_9368 hβ).1

end aux_sym_5167.AuxNs6291.aux_sym_141
