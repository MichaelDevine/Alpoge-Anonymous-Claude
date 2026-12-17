module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs4518

open MvPolynomial

namespace MvpolyNs

theorem aux_eq_lem_16544 (z : ℚ × ℚ) : aux_sym_3472 (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) z = z.swap := by
  simp [aux_sym_3472, ev, renameEquiv_apply, Prod.swap]

theorem small (h_step_51366 : polyDef_128) (hG : AuxNs4317) (hCS : auxDef_13357) (h_step_45050 : polyDef_87) (h_step_2522 : polyDef_170)
    (hSE : polyDef_41) (hQF : auxDef_8658) {f : aux_sym_3199} {lam μ : ℚ} {a : ℝ} (htop : AuxNs103 f lam μ)
    (aux_sym_6910 : 0 < lam) (h_step_32984 : lam ≤ 1) (ha : 0 < a) (hk : 1 ≤ aux_sym_199 f lam μ a)
    (hirr : lam = 1 → Irrational a) (hnum : ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r)) :
    AuxNs3832 (auxDef_6577 lam a) (auxDef_10555 f) ∨ AuxNs397 f ∨ (polyAlgHomAevalDef_5 f ∧ aux_sym_199 f lam μ a = 1) := by
  rcases h_step_51366 f lam μ a htop aux_sym_6910 h_step_32984 ha hk hnum with
    h | ⟨rfl, rfl, h2⟩ | ⟨rfl, hμ, aux_sym_8921⟩ | ⟨rfl, hμ, aux_sym_969, aux_sym_8921⟩ | ⟨rfl, h1, ht⟩
  · exact Or.inl (hG f lam μ a htop aux_sym_6910 h_step_32984 ha hk h)
  · exact Or.inl (hCS f a htop ha h2)
  · have hi := hirr rfl
    generalize hm : aux_sym_199 f 1 μ a = k at *
    subst hμ
    exact Or.inl (h_step_45050 f k a htop ha hi aux_sym_8921 hk hm)
  · have hi := hirr rfl
    generalize hm : aux_sym_199 f 1 μ a = k at *
    subst hμ
    rcases h_step_2522 f k a htop aux_sym_8921 aux_sym_969 hm with h | ⟨b, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hSE f k a b hi aux_sym_8921 aux_sym_969 hb)
  · exact Or.inr (Or.inr ⟨hQF f lam htop aux_sym_6910 ht, h1⟩)

theorem aux_eq_lem_2891 {lam : ℚ} {a : ℝ} (aux_sym_6910 : 0 < lam) (ha : 0 < a)
    (hden : ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r)) :
    ¬ ((1 / lam).num = 1 ∧ ∃ r : ℚ, (a ^ (-(1 / lam : ℝ))) ^ (1 / lam).den = r) := by
  rintro ⟨h1, r, hr⟩
  have hpos : 0 < lam.num := Rat.num_pos.2 aux_sym_6910
  have hd : lam.den = 1 := by
    rw [one_div, Rat.num_inv, Int.sign_eq_one_of_pos hpos, one_mul] at h1
    exact_mod_cast h1
  have hcast : ((1 / lam).den : ℝ) = lam := by
    simp only [one_div, Rat.den_inv, hpos.ne', ↓reduceIte]
    rw [Rat.cast_def, hd, Nat.cast_one, div_one, Nat.cast_natAbs, Int.cast_abs,
      abs_of_pos (by exact_mod_cast hpos)]
  have h_step_49895 : (lam : ℝ) ≠ 0 := by exact_mod_cast aux_sym_6910.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, hcast,
    show -(1 / (lam : ℝ)) * lam = -1 by field_simp, Real.rpow_neg_one] at hr
  exact hden ⟨hd, r⁻¹, by rw [Rat.cast_inv, ← hr, inv_inv]⟩

theorem aux_lem_20495 (aux_sym_9614 : auxDef_6153) (hT : auxDef_181) (hST : auxDef_4371) {f : aux_sym_3199} {lam : ℚ} {a : ℝ}
    {P : Prop} (aux_sym_6910 : 0 < lam) (ha : 0 < a)
    (h : AuxNs3832 (auxDef_6577 (1 / lam) (a ^ (-(1 / lam : ℝ)))) (auxDef_10555 (rename (Equiv.swap 0 1) f)) ∨
      AuxNs397 (rename (Equiv.swap 0 1) f) ∨ (polyAlgHomAevalDef_5 (rename (Equiv.swap 0 1) f) ∧ P)) :
    AuxNs3832 (auxDef_6577 lam a) (auxDef_10555 f) ∨ AuxNs397 f ∨ (polyAlgHomAevalDef_5 f ∧ P) := by
  have h_step_52730 : renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) f = rename (Equiv.swap 0 1) f :=
    renameEquiv_apply _ _ _
  have h0 : aux_sym_3472 (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) 0 = 0 := by
    rw [aux_eq_lem_16544]; rfl
  rcases h with ⟨κ, c, hκ, hc, hS⟩ | h | ⟨h, hP⟩
  · obtain ⟨aux_sym_6518, c₀, h_step_30784, hc₀, hsub⟩ := hST lam a κ c aux_sym_6910 ha hκ
    refine Or.inl ⟨aux_sym_6518, c₀, h_step_30784, hc₀, ?_⟩
    have hsurj : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, aux_sym_3472 (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1))
        ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) :=
      fun z => ⟨z.swap, by rw [aux_eq_lem_16544]; rfl⟩
    have aux_sym_2720 := (hT _ f (auxDef_6577 (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c) h0).2.2.2.2.2.2 hsurj
      (by rwa [h_step_52730])
    refine (aux_sym_9614 f).1 (auxDef_6577 lam a aux_sym_6518 c₀) _ ?_ aux_sym_2720
    intro z hz
    exact ⟨z.swap, hsub hz, by rw [aux_eq_lem_16544, Prod.swap_swap]⟩
  · exact Or.inr (Or.inl ((hT _ f Set.univ h0).2.2.2.1 (by rwa [h_step_52730])))
  · exact Or.inr (Or.inr ⟨(hT _ f Set.univ h0).2.2.2.2.1 (by rwa [h_step_52730]), hP⟩)

end MvpolyNs

theorem aux_sym_1788 : auxDef_4594 := by
  intro aux_sym_9614 hT hSM hST h_step_51366 hG hCS h_step_45050 h_step_2522 hSE hQF f lam μ a htop aux_sym_6910 ha hk hden hnum
  rcases le_or_gt lam 1 with hle | hgt
  · refine MvpolyNs.small h_step_51366 hG hCS h_step_45050 h_step_2522 hSE hQF htop aux_sym_6910 hle ha hk ?_ hnum
    rintro rfl ⟨r, rfl⟩
    exact hden ⟨Rat.den_one, r, rfl⟩
  · obtain ⟨h_step_32622, hm⟩ := hSM f lam μ a htop aux_sym_6910 ha
    have hlt : 1 / lam < 1 := by rw [div_lt_one aux_sym_6910]; exact hgt
    refine MvpolyNs.aux_lem_20495 aux_sym_9614 hT hST aux_sym_6910 ha ?_
    rw [← hm]
    refine MvpolyNs.small h_step_51366 hG hCS h_step_45050 h_step_2522 hSE hQF h_step_32622 (by positivity) hlt.le
      (Real.rpow_pos_of_pos ha _) (hm ▸ hk) (fun h => absurd h hlt.ne)
      (MvpolyNs.aux_eq_lem_2891 aux_sym_6910 ha hden)

end aux_sym_5167.AuxNs288.AuxNs4518
