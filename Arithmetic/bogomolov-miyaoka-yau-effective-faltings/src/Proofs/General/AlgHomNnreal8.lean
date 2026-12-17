import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_28532 : auxDef_3710 := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs e l n s hO h
  have hC := T.aux_sym_6199.aux_sym_5632
  have n1 := (hE _ e.2).1
  have aux_sym_3044 : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt ((hc e).aux_sym_6549.2 n1)).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp aux_sym_3044
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have hV := (hc e).verts
  have aux_sym_7014 : (C e).m (C e).z = 1 := (hc e).coord ▸ (hc e).mid.1.aux_eq_lem_16600
  have z0 : (C e).z ≠ 0 := fun h => by simp [h] at aux_sym_7014
  have aux_sym_9587 : M.gen X e.1 = (C e).z / X.D (C e).z := by
    rw [AuxStruct121.gen, if_pos n1, (hc e).coord, div_eq_inv_mul (M.par e.1) (algebraMap Ω F _), ← map_inv₀,
      ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero _).mpr (inv_ne_zero c0))]
  obtain ⟨κ, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ : ∃ κ, (M.aux_sym_374 I sp p).gen X (S.aux_decl_74 C e l) = M.gen X e.1 * κ ∧ (C e).m κ = 1 ∧
      ((C e).pt l).aux_sym_61 ((C e).red κ) = 0 := by
    have r1 : (C e).red 1 = 1 := hV.aux_lem_22769 ()
    have g1 : ∀ γ ∈ I.auxDef_223.aux_decl_114, (M.aux_sym_374 I sp p).gen X γ = p γ / X.D (p γ) := fun γ h =>
      congrArg (· / _) (if_pos h)
    have g2 : ∀ γ ∉ I.auxDef_223.aux_decl_114, (M.aux_sym_374 I sp p).gen X γ = 1 / X.D (p γ) := fun γ h => congrArg (· / _) (if_neg h)
    rw [aux_sym_9587]
    rcases l with _ | l
    · refine ⟨-1, ?_, by simp, ?_⟩
      · refine (g1 _ ((hs.nodes.2 e _).mpr (.inl rfl))).trans ?_
        rw [hs.inf, X.D.leibniz_inv, smul_eq_mul]
        by_cases h : X.D (C e).z = 0
        · simp [h]
        · field_simp
      · rw [show (C e).red (-1) = -(C e).red 1 from hV.aux_eq_lem_4339 (i := ()) (by simp), r1, aux_sym_9762.aux_eq_zero_lem_41 _ hC.aux_sym_7194]
    by_cases h : l = 0
    · refine ⟨1, ?_, by simp, by rw [r1, aux_sym_9762.aux_lem_603 _ hC.aux_sym_7194]⟩
      refine (g1 _ ((hs.nodes.2 e _).mpr (.inr (by rw [h])))).trans ?_
      rw [hs.fin, h]
      simp
    · refine ⟨(C e).z⁻¹, ?_, by simp [aux_sym_7014], ?_⟩
      · refine (g2 _ fun h' => by simpa [h] using (hs.nodes.2 e _).mp h').trans ?_
        rw [hs.fin, map_sub, X.D.map_algebraMap, sub_zero]
        field_simp
      · have := (C e).line.fin l 0
        rw [if_neg h, map_zero, sub_zero] at this
        rw [show (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ from hV.aux_eq_lem_11444 (i := ()) aux_sym_7014,
          aux_sym_9762.aux_eq_lem_15486 _ hC.aux_sym_7194 ((hV.aux_iff_lem_2068 (i := ()) aux_sym_7014.le).mp aux_sym_7014),
          show (C e).aux_decl_222.red () (C e).z = (C e).X.x from (hV.frame ()).2, this, neg_zero]
  have m1 := (hc e).mid.2 _ hO
  have aux_sym_1112 := (T.fld_1108 L Ω F t₀ hB X b S M hM e.1 _ _ c0 (hc e).aux_sym_6549 (hc e).mid).1 _ hO
  have aux_sym_9946 := ((hV.aux_iff_lem_1135 (i := ()) m1 ((hV.ext () _).trans_le (b.alg_hom_le_lem _))).mpr aux_sym_1112).trans
    (hV.aux_sym_4371 () _)
  have aux_sym_3185 : (C e).m (κ ^ n) ≤ 1 := by simp [aux_sym_5555]
  have aux_sym_5270 : (C e).red κ ≠ 0 := (hV.aux_iff_lem_2068 (i := ()) aux_sym_5555.le).mp aux_sym_5555
  have aux_sym_8362 : (C e).red (s * (M.gen X e.1 * κ) ^ n) =
      algebraMap L (C e).K (e.1.2.val (aux_decl_441 X M n e.1 s)) * (C e).red κ ^ n := by
    rw [mul_pow, ← mul_assoc]
    exact (hV.aux_sym_6601 () _ _ m1 aux_sym_3185).trans (congrArg₂ (· * ·) aux_sym_9946 (hV.aux_eq_lem_5221 (i := ()) aux_sym_5555.le n))
  change ((C e).pt l).val ((C e).red (s * (M.aux_sym_374 I sp p).gen X (S.aux_decl_74 C e l) ^ n)) ≠ 0
  have aux_sym_543 : ((C e).pt l).aux_sym_61 (algebraMap L (C e).K (e.1.2.val (aux_decl_441 X M n e.1 s)) * (C e).red κ ^ n) = 0 := by
    rw [aux_sym_9762.alg_hom_eq_lem_51 _ hC.aux_sym_7194 hC.fld_124 h, aux_sym_9762.aux_lem_108 _ hC.aux_sym_7194 aux_sym_5270, aux_sym_3657, mul_zero]
  rw [aux_sym_5336, aux_sym_8362]
  exact (aux_sym_9762.aux_iff_lem_31 _ hC (mul_ne_zero ((map_ne_zero _).mpr h) (pow_ne_zero _ aux_sym_5270)) (.inr aux_sym_543.ge)).mpr aux_sym_543

end aux_sym_5167.AuxNs6225.Loc
