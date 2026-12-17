import Proofs.Scheme.SchemeDerivationAlgHom
import Proofs.Valuation.ValuationNormExists

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_sym_10149.val {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t] {c : aux_sym_3833 K t} (h : aux_sym_10149 c) :
    ∃ k : K, (c : F) = algebraMap K F k ∧ aux_sym_6 c = ‖k‖ := by
  obtain ⟨k, e⟩ := h
  exact ⟨k, e, by rw [aux_sym_6, e, aux_eq_lem_7830]⟩

theorem aux_lem_17836 : One := by
  intro K F _ _ _ _ _ _ D a la h2 hR hG hD
  haveI := hR.aux_sym_8914
  obtain ⟨C, hx, hz, -⟩ := hR.aux_decl_285 h2
  have s1 : aux_sym_2891 a = (C.z - 1 : aux_sym_3833 K (a 1)) := by rw [aux_sym_2891, ← hz]; rfl
  have s2 : auxDef_11174 a = (C.x - aux_decl_268 K (a 1) : aux_sym_3833 K (a 1)) := by rw [auxDef_11174, ← hx]; rfl
  obtain ⟨μ, aux_sym_1713, hμ⟩ := aux_lem_11678 (C.z - 1) (C.x - aux_decl_268 K (a 1))
  have m1 := (le_max_left _ _).trans hμ.ge
  have aux_sym_1112 := (le_max_right _ _).trans hμ.ge
  have aux_sym_9946 : aux_sym_6 (2 : aux_sym_3833 K (a 1)) < aux_sym_6 (μ ^ 4) := by
    rw [C.aux_sym_6544, aux_lem_21375, ← pow_one (1 / 2 : ℝ), ← aux_eq_lem_16378 (1 / 4) 4 1 (by norm_num)]
    refine pow_lt_pow_left₀ (lt_of_not_ge fun b => hD ⟨?_, ?_⟩) (aux_lt_lem_1122 _).le four_ne_zero
    · rw [s1]; exact aux_lem_12193 (m1.trans b)
    · rw [s2]; exact aux_lem_12193 (aux_sym_1112.trans b)
  obtain ⟨φ, b, δ, N⟩ := C.aux_sym_225 aux_sym_1713 aux_sym_9946.le m1 aux_sym_1112
  have aux_sym_2139 := N.aux_sym_2139
  have hφ : aux_sym_6 φ < 1 := by
    have := (aux_sym_1713.pow 4).aux_sym_9148 ((congrArg aux_sym_6 N.two.symm).trans_lt aux_sym_9946)
    rw [aux_lem_21375] at this
    exact lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rwa [one_pow])
  have aux_sym_7014 : C.z - 1 = μ * b := by linear_combination N.hz
  have aux_sym_619 : C.x - aux_decl_268 K (a 1) = μ * (b + φ * δ) := by linear_combination N.hx
  rw [aux_sym_7014] at s1 hμ
  rw [aux_sym_619] at s2 hμ
  obtain ⟨n, cn, hσ, hn⟩ : ∃ n, aux_sym_10149 n ∧ aux_sym_6 (μ * b - n * (1 + aux_decl_268 K (a 1))) < 1 ∧
      (n = 0 ∧ aux_sym_6 μ < 1 ∨ aux_sym_6 n = 1 ∧ aux_sym_6 (1 + n) = 1) := by
    rcases hG with ⟨v, v1, v2, v3, -⟩ | ⟨d1, d2⟩
    · rw [v1, s1] at v3
      refine ⟨aux_sym_5653 v v1.le, of_norm_lem_8 _ _, v3.aux_sym_344 h2 one_pos, Or.inr ⟨(norm_eq_lem_38 _ _).trans v1, ?_⟩⟩
      have e : aux_sym_6 (aux_sym_5653 v v1.le - 1 : aux_sym_3833 K (a 1)) = 1 := by
        rw [← aux_eq_lem_7830 (t := a 1), map_sub, map_one] at v2; exact v2
      refine (aux_eq_lem_6371 ?_).trans e
      rw [e, show 1 + aux_sym_5653 v v1.le - (aux_sym_5653 v v1.le - 1) = (2 : aux_sym_3833 K (a 1)) by ring, C.aux_sym_6544]; norm_num
    · rw [s1] at d1
      rw [s2] at d2
      refine ⟨0, aux_sym_10149.aux_sym_256, ?_, Or.inl ⟨rfl, hμ.trans_lt (max_lt (d1.aux_sym_344 h2 one_pos) (d2.aux_sym_344 h2 one_pos))⟩⟩
      rw [zero_mul, sub_zero]; exact d1.aux_sym_344 h2 one_pos
  obtain ⟨hm, v, c, g, s, aux_sym_3836, cc, cg, aux_sym_8261, aux_sym_8738, hs⟩ := N.aux_sym_62 hφ (fun h => (max_lt (aux_sym_1713.aux_sym_117 N.aux_sym_3731 h)
    (aux_sym_1713.aux_sym_117 N.aux_sym_3731 (aux_lt_lem_234 h ((aux_le_lem_6500 _ _).trans_lt hφ)))).ne hμ.symm) cn hσ hn
  obtain ⟨j, aux_sym_4629, aux_sym_7117⟩ := (show aux_sym_10149 ((v - φ * (c + g)) * (1 + μ * (v - φ * g))) by cn).aux_sym_196 two_pos
  have hj : aux_sym_6 (j ^ 2 - v) < 1 := (congrArg aux_sym_6 (by rw [aux_sym_7117]; ring)).trans_lt
    (aux_lt_lem_538 ((aux_le_lem_6500 μ ((v - φ * (c + g)) * (v - φ * g))).trans_lt hm) ((aux_le_lem_6500 φ (c + g)).trans_lt hφ))
  have aux_sym_9867 : aux_sym_6 j = 1 := by
    have := (aux_eq_lem_6371 (hj.trans_eq aux_sym_8261.symm)).trans aux_sym_8261
    rw [aux_lem_21375] at this
    exact (pow_eq_one_iff_of_nonneg (aux_sym_3290 _) two_ne_zero).1 this
  obtain ⟨i, aux_sym_1143, -⟩ := aux_sym_4629.aux_sym_148 (g := 1) (aux_eq_lem_4886.trans aux_sym_9867.symm).le
  have aux_sym_9502 : aux_sym_6 (v - φ * (c + g)) = 1 := (aux_eq_lem_6371 (by
    rw [aux_sym_8261, sub_sub_cancel_left, aux_eq_lem_9090]; exact (aux_le_lem_6500 _ _).trans_lt hφ)).trans aux_sym_8261
  have n1 : aux_sym_6 (μ * (v - φ * (c + g))) = aux_sym_6 μ := by rw [aux_sym_1713.aux_lem_30898, aux_sym_9502, mul_one]
  have aux_sym_6544 : aux_sym_6 (μ * φ * j) = aux_sym_6 (μ * φ) := by rw [(aux_sym_1713.mul aux_sym_2139).aux_lem_30898, aux_sym_9867, mul_one]
  obtain ⟨α, a1, a2⟩ := (show aux_sym_10149 (μ * φ ^ 2) by cn).val
  obtain ⟨v₁, aux_sym_8407, aux_sym_6691⟩ := (show aux_sym_10149 (μ * (v - φ * (c + g))) by cn).val
  obtain ⟨v₂, c1, -⟩ := (show aux_sym_10149 (μ * (v - φ * g)) by cn).val
  obtain ⟨ρ, d1, d2⟩ := (show aux_sym_10149 (μ * φ * j) by cn).val
  have inj := (algebraMap K F).injective
  refine ⟨α, v₁, v₂, ρ, (i * s : aux_sym_3833 K (a 1)), inj ?_, ?_, ?_, ?_, inj ?_, ?_, aux_lem_13007 ?_, aux_lem_12193 ?_⟩
  · rw [map_pow, map_ofNat, ← a1]
    exact (congrArg Subtype.val (show (μ * φ ^ 2) ^ 4 = 2 by linear_combination -N.two)).trans
      (map_ofNat (aux_sym_3833 K (a 1)).subtype 2)
  · rw [← a2, ← aux_sym_6691, n1]; exact aux_sym_1713.aux_sym_117 N.aux_sym_3731 ((congrArg aux_sym_6 (pow_two φ)).trans_lt ((aux_le_lem_6500 _ _).trans_lt hφ))
  · rw [← aux_sym_6691, n1]; exact hm
  · rw [← d2, aux_sym_6544, ← aux_eq_lem_7830 (t := a 1), map_sub, ← aux_sym_8407, ← c1]
    exact (congrArg aux_sym_6 (show μ * (v - φ * (c + g)) - μ * (v - φ * g) = μ * φ * -c by ring)).trans_le (aux_le_lem_6500 _ _)
  · rw [map_pow, map_mul, map_mul, map_add, map_one, ← a1, ← aux_sym_8407, ← c1, ← d1]
    exact congrArg Subtype.val (show (μ * φ * j) ^ 2 = μ * φ ^ 2 * (μ * (v - φ * (c + g))) * (1 + μ * (v - φ * g)) by
      linear_combination μ ^ 2 * φ ^ 2 * aux_sym_7117)
  · rw [s1, ← aux_sym_8407, ← c1, ← d1]
    exact congrArg Subtype.val (show μ * b = μ * (v - φ * (c + g)) * aux_decl_268 K (a 1) + μ * (v - φ * g) + μ * φ * j * (i * s) by
      linear_combination μ * aux_sym_8738 + μ * φ * s * aux_sym_1143)
  · exact (congrArg aux_sym_6 (show (i * s) ^ 2 - aux_decl_268 K (a 1) = i ^ 2 * (s ^ 2 - v * aux_decl_268 K (a 1) - (j ^ 2 - v) * aux_decl_268 K (a 1)) by
      linear_combination -(1 + j * i) * aux_decl_268 K (a 1) * aux_sym_1143)).trans_lt
      ((aux_le_lem_6008 _ _).trans_lt (aux_lt_lem_538 hs ((aux_le_lem_6500 _ _).trans_lt hj)))
  · rw [s1, s2, ← d2, aux_sym_6544]
    exact (congrArg aux_sym_6 (show μ * (b + φ * δ) - μ * b = μ * φ * δ by ring)).trans_le (aux_le_lem_6500 _ _)

end aux_sym_5167.AuxNs1900
