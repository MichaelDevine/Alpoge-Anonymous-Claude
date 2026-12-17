import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_18488 : auxDef_13792 := by
  intro hC hK hD L Ω F _ _ _ _ _ _ b S V hb hV β hβ C g g' a ha a' ha' aux_sym_9003 s2 aux_sym_6212 s1 r hr
  have k := hK L Ω F b S V hb hV
  have aux_sym_5026 : V.red β.1 a ≠ 0 := fun h0 => by rw [h0, aux_sym_9762.aux_sym_210] at aux_sym_9003; exact zero_ne_one aux_sym_9003
  have ra' : V.red (S.aux_sym_2786 β).1 a' ≠ 0 := fun h0 => by rw [h0, aux_sym_9762.aux_sym_210] at aux_sym_6212; exact zero_ne_one aux_sym_6212
  have hu : a + a' ∈ V.Loc β C := (valuationSubringDef V hC β C).add_mem ha ha'
  have e1 : V.red β.1 (a + a') = V.red β.1 a := by
    rw [hV.aux_sym_3771 _ _ _ ha.2.1 ha'.2.1, (hV.aux_sym_2057 _ _ s1.le).2 s1, add_zero]
  have e2 : V.red (S.aux_sym_2786 β).1 (a + a') = V.red (S.aux_sym_2786 β).1 a' := by
    rw [hV.aux_sym_3771 _ _ _ ha.2.2 ha'.2.2, (hV.aux_sym_2057 _ _ s2.le).2 s2, zero_add]
  have u1 := (hV.aux_iff_lem_2068 hu.2.1).2 (e1 ▸ aux_sym_5026)
  have aux_sym_8753 := (hV.aux_iff_lem_2068 hu.2.2).2 (e2 ▸ ra')
  have u0 : a + a' ≠ 0 := fun h => by simp [h] at u1
  have hs := g.slope _ u0
  rw [if_pos hβ, k.aux_sym_7887 β _ 1 (by simpa using u1), k.aux_sym_7887 (S.aux_sym_2786 β) _ 1 (by simpa using aux_sym_8753), one_smul, e1, e2, aux_sym_9003,
    aux_sym_6212] at hs
  obtain ⟨c, c0, hc⟩ := hD Ω F C (a + a') 2 ![r, 1, a] u0 (fun x hx => ⟨hu.1 x hx, fun j => by
    fin_cases j
    exacts [hr.1 x hx, (valuationSubringDef V hC β C).one_mem.1 x hx, ha.1 x hx]⟩) hs
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => b (c j)) Finset.univ_nonempty
  have aux_sym_4629 : 0 < b (c j) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 c0
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (hj i (Finset.mem_univ _))
  have le : ∀ i, b (c i / c j) ≤ 1 := fun i => by rw [map_div₀]; exact (div_le_one₀ aux_sym_4629).2 (hj i (Finset.mem_univ _))
  have one : ∃ i, b (c i / c j) = 1 := ⟨j, by rw [map_div₀, div_self aux_sym_4629.ne']⟩
  have hc' : ∀ x, C x → x.aux_decl_218 0 ((algebraMap Ω F (c 0 / c j) * r + algebraMap Ω F (c 1 / c j) +
      algebraMap Ω F (c 2 / c j) * a) / (a + a')) := fun x hx => by
    have := x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1816 hC.fld_124 (c j)⁻¹) (hc x hx)
    rw [add_zero] at this
    convert this using 1
    rw [Fin.sum_univ_three]
    simp only [Algebra.smul_def, map_div₀, map_inv₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have cm := fun i => alg_hom_mem_lem_27 V hC hV β C (le i)
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → Ω, ∀ i, c i / c j = d i := ⟨_, fun _ => rfl⟩
  simp only [hd] at le one hc' cm
  set N := algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) + algebraMap Ω F (d 2) * a with hN
  let R := valuationSubringDef V hC β C
  have h_step_10881 : N ∈ V.Loc β C := R.add_mem (R.add_mem (R.mul_mem (cm 0) hr) (cm 1)) (R.mul_mem (cm 2) ha)
  have hr' : N / (a + a') ∈ V.Loc β C :=
    ⟨hc', by rw [map_div₀, u1, div_one]; exact h_step_10881.2.1, by rw [map_div₀, aux_sym_8753, div_one]; exact h_step_10881.2.2⟩
  have hq : (a + a') * (N / (a + a')) = N := mul_div_cancel₀ _ u0
  generalize N / (a + a') = q at hr' hq
  rcases (le 0).lt_or_eq with h | h
  · exfalso
    have aux_sym_10448 : ∀ (i) (y z : F), V.v i y < 1 → V.v i z ≤ 1 → V.v i (y * z) < 1 := fun i y z h1 h2 => by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
    have l1 := aux_sym_10448 β.1 _ r (by rwa [hV.ext]) hr.2.1
    have aux_sym_1247 := aux_sym_10448 (S.aux_sym_2786 β).1 _ r (by rwa [hV.ext]) hr.2.2
    have aux_sym_6544 := aux_sym_10448 _ _ _ s2 (cm 2).2.2
    have aux_sym_8466 := aux_lem_16572 hC hV (β := S.aux_sym_2786 β) ⟨hu.2.2, Or.inr (e2 ▸ aux_sym_6212.ge)⟩ hr'.2.2 (g'.value q (by rwa [aux_eq_lem_14890])).1
    have m : b (d 1) < 1 := (alg_hom_iff_lem_44 (β := S.aux_sym_2786 β) hC hb hV).1 (by
      convert aux_lem_6051 hC hV (aux_lem_6051 hC hV aux_sym_8466 (aux_lem_3412 hV aux_sym_1247)) (aux_lem_3412 hV aux_sym_6544) using 1
      rw [hq, hN]; ring)
    have aux_sym_1492 : V.v (S.aux_sym_2786 β).1 q < 1 := by
      have := Valuation.map_add_lt _ (Valuation.map_add_lt _ aux_sym_1247 ((hV.ext _ _).trans_lt m)) aux_sym_6544
      rwa [mul_comm a, ← hN, ← hq, map_mul, aux_sym_8753, one_mul] at this
    have aux_sym_10744 : V.AuxNs6466 β q := (aux_iff_lem_1017 hC).2 ⟨hr'.2.1, (g.value q hr').1, by
      rw [aux_eq_lem_10310 hb g g' hr']; exact ((aux_iff_lem_1017 hC).1 (aux_lem_3412 hV aux_sym_1492)).2.2⟩
    have aux_sym_1323 : V.v β.1 (q - algebraMap Ω F (d 2)) < 1 := by
      have := Valuation.map_sub_lt _ (Valuation.map_add_lt _ l1 ((hV.ext _ _).trans_lt m)) (aux_sym_10448 _ _ _ s1 (cm 2).2.1)
      have aux_sym_7858 : algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) - a' * algebraMap Ω F (d 2) =
          (a + a') * (q - algebraMap Ω F (d 2)) := by rw [mul_sub, hq, hN]; ring
      rwa [aux_sym_7858, map_mul, u1, one_mul] at this
    have n : b (d 2) < 1 := (alg_hom_iff_lem_44 (β := β) hC hb hV).1 (by simpa using aux_lem_6051 hC hV aux_sym_10744 (aux_lem_3412 hV aux_sym_1323))
    obtain ⟨i, hi⟩ := one
    fin_cases i
    exacts [h.ne hi, m.ne hi, n.ne hi]
  · have d0 : algebraMap Ω F (d 0) ≠ 0 := (_root_.map_ne_zero _).2 fun h0 => by simp [h0] at h
    have im := alg_hom_mem_lem_27 V hC hV β C (c := (d 0)⁻¹) (by simp [h])
    refine ⟨-(d 1) / d 0, by simpa [h] using le 1, _, R.mul_mem (R.sub_mem hr' (cm 2)) im, _, R.mul_mem hr' im, ?_⟩
    simp only [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -hq - hN

end aux_sym_5167.AuxNs6291.AuxNs6813
