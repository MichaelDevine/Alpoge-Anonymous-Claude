module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

namespace Arithmetic2.Deduction.BinaryValues

open MvPolynomial

namespace PolynomialRingsNs2054

theorem deg_le_lem_74 (z : ℚ × ℚ) : CombinatoricsGraphNs350 (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) z = z.swap := by
  simp [CombinatoricsGraphNs350, ev, renameEquiv_apply, Prod.swap]

theorem small (h_step_hyp_58062 : IsNatDegExistsPred16) (hG : ArtinGaloisNs1996) (hCS : IsPolynomialRingsLtPred150) (h_mem_hyp_3486 : IsNatDegLePred8) (h_mem_hyp_232 : IsNatDegExistsPred18)
    (hSE : IsNatDegLePred4) (hQF : IsPolynomialRingsEqZeroPred20) {f : BinaryPolynomial} {lam μ : ℚ} {a : ℝ} (htop : CoreArithmeticNs54 f lam μ)
    (val_fld_4140 : 0 < lam) (h_le_hyp_9244 : lam ≤ 1) (ha : 0 < a) (hk : 1 ≤ sumDef_10 f lam μ a)
    (hirr : lam = 1 → Irrational a) (hnum : ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r)) :
    CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 lam a) (IsAbsEqZeroPred28 f) ∨ CoreArithmeticNs198 f ∨ (IsPolyExistsPred6 f ∧ sumDef_10 f lam μ a = 1) := by
  rcases h_step_hyp_58062 f lam μ a htop val_fld_4140 h_le_hyp_9244 ha hk hnum with
    h | ⟨rfl, rfl, h2⟩ | ⟨rfl, hμ, IsPolyCoeffNatDegLePred6⟩ | ⟨rfl, hμ, core_arithmetic_eq_lem_1694, IsPolyCoeffNatDegLePred6⟩ | ⟨rfl, h1, ht⟩
  · exact Or.inl (hG f lam μ a htop val_fld_4140 h_le_hyp_9244 ha hk h)
  · exact Or.inl (hCS f a htop ha h2)
  · have hi := hirr rfl
    generalize hm : sumDef_10 f 1 μ a = k at *
    subst hμ
    exact Or.inl (h_mem_hyp_3486 f k a htop ha hi IsPolyCoeffNatDegLePred6 hk hm)
  · have hi := hirr rfl
    generalize hm : sumDef_10 f 1 μ a = k at *
    subst hμ
    rcases h_mem_hyp_232 f k a htop IsPolyCoeffNatDegLePred6 core_arithmetic_eq_lem_1694 hm with h | ⟨b, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hSE f k a b hi IsPolyCoeffNatDegLePred6 core_arithmetic_eq_lem_1694 hb)
  · exact Or.inr (Or.inr ⟨hQF f lam htop val_fld_4140 ht, h1⟩)

theorem polynomial_rings_exists_lem_156 {lam : ℚ} {a : ℝ} (val_fld_4140 : 0 < lam) (ha : 0 < a)
    (hden : ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r)) :
    ¬ ((1 / lam).num = 1 ∧ ∃ r : ℚ, (a ^ (-(1 / lam : ℝ))) ^ (1 / lam).den = r) := by
  rintro ⟨h1, r, hr⟩
  have hpos : 0 < lam.num := Rat.num_pos.2 val_fld_4140
  have hd : lam.den = 1 := by
    rw [one_div, Rat.num_inv, Int.sign_eq_one_of_pos hpos, one_mul] at h1
    exact_mod_cast h1
  have hcast : ((1 / lam).den : ℝ) = lam := by
    simp only [one_div, Rat.den_inv, hpos.ne', ↓reduceIte]
    rw [Rat.cast_def, hd, Nat.cast_one, div_one, Nat.cast_natAbs, Int.cast_abs,
      abs_of_pos (by exact_mod_cast hpos)]
  have h_eq_hyp_8736 : (lam : ℝ) ≠ 0 := by exact_mod_cast val_fld_4140.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, hcast,
    show -(1 / (lam : ℝ)) * lam = -1 by field_simp, Real.rpow_neg_one] at hr
  exact hden ⟨hd, r⁻¹, by rw [Rat.cast_inv, ← hr, inv_inv]⟩

theorem polynomial_rings_prop_lem_1258 (val_fld_5846 : IsAbsLePred84) (hT : IsMatrixLinearExistsPred6) (hST : IsPolynomialRingsLtPred54) {f : BinaryPolynomial} {lam : ℚ} {a : ℝ}
    {P : Prop} (val_fld_4140 : 0 < lam) (ha : 0 < a)
    (h : CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 (1 / lam) (a ^ (-(1 / lam : ℝ)))) (IsAbsEqZeroPred28 (rename (Equiv.swap 0 1) f)) ∨
      CoreArithmeticNs198 (rename (Equiv.swap 0 1) f) ∨ (IsPolyExistsPred6 (rename (Equiv.swap 0 1) f) ∧ P)) :
    CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 lam a) (IsAbsEqZeroPred28 f) ∨ CoreArithmeticNs198 f ∨ (IsPolyExistsPred6 f ∧ P) := by
  have h_step_hyp_59584 : renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) f = rename (Equiv.swap 0 1) f :=
    renameEquiv_apply _ _ _
  have h0 : CombinatoricsGraphNs350 (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) 0 = 0 := by
    rw [deg_le_lem_74]; rfl
  rcases h with ⟨κ, c, hκ, hc, hS⟩ | h | ⟨h, hP⟩
  · obtain ⟨inf_place_fld_8, c₀, h_le_hyp_8596, hc₀, hsub⟩ := hST lam a κ c val_fld_4140 ha hκ
    refine Or.inl ⟨inf_place_fld_8, c₀, h_le_hyp_8596, hc₀, ?_⟩
    have hsurj : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, CombinatoricsGraphNs350 (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1))
        ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) :=
      fun z => ⟨z.swap, by rw [deg_le_lem_74]; rfl⟩
    have mvpoly_poly_submodule_exists_lem_6 := (hT _ f (IsMatrixLinearExistsPred266 (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c) h0).2.2.2.2.2.2 hsurj
      (by rwa [h_step_hyp_59584])
    refine (val_fld_5846 f).1 (IsMatrixLinearExistsPred266 lam a inf_place_fld_8 c₀) _ ?_ mvpoly_poly_submodule_exists_lem_6
    intro z hz
    exact ⟨z.swap, hsub hz, by rw [deg_le_lem_74, Prod.swap_swap]⟩
  · exact Or.inr (Or.inl ((hT _ f Set.univ h0).2.2.2.1 (by rwa [h_step_hyp_59584])))
  · exact Or.inr (Or.inr ⟨(hT _ f Set.univ h0).2.2.2.2.1 (by rwa [h_step_hyp_59584]), hP⟩)

end PolynomialRingsNs2054

theorem abs_eq_lem_246 : IsPolynomialRingsEqPred502 := by
  intro val_fld_5846 hT hSM hST h_step_hyp_58062 hG hCS h_mem_hyp_3486 h_mem_hyp_232 hSE hQF f lam μ a htop val_fld_4140 ha hk hden hnum
  rcases le_or_gt lam 1 with hle | hgt
  · refine PolynomialRingsNs2054.small h_step_hyp_58062 hG hCS h_mem_hyp_3486 h_mem_hyp_232 hSE hQF htop val_fld_4140 hle ha hk ?_ hnum
    rintro rfl ⟨r, rfl⟩
    exact hden ⟨Rat.den_one, r, rfl⟩
  · obtain ⟨h_mem_hyp_2526, hm⟩ := hSM f lam μ a htop val_fld_4140 ha
    have hlt : 1 / lam < 1 := by rw [div_lt_one val_fld_4140]; exact hgt
    refine PolynomialRingsNs2054.polynomial_rings_prop_lem_1258 val_fld_5846 hT hST val_fld_4140 ha ?_
    rw [← hm]
    refine PolynomialRingsNs2054.small h_step_hyp_58062 hG hCS h_mem_hyp_3486 h_mem_hyp_232 hSE hQF h_mem_hyp_2526 (by positivity) hlt.le
      (Real.rpow_pos_of_pos ha _) (hm ▸ hk) (fun h => absurd h hlt.ne)
      (PolynomialRingsNs2054.polynomial_rings_exists_lem_156 val_fld_4140 ha hden)

end Arithmetic2.Deduction.BinaryValues
