module
public import Proofs.Matrix.MatrixLogFinsetLe4
import Proofs.Measure.MeasureIntegralMatrixEq7
import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6798
open aux_sym_10020 aux_sym_279 aux_sym_10033 AuxStruct26.Sub
variable {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) {P : Nat.Primes} {E' E'' : AuxStruct29 (A.res P).M k}

theorem aux_eq_lem_3410 (h : E.AuxNs3959 P E') (h' : E.AuxNs3959 P E'') : E' = E'' := by
  obtain ⟨hg, hz, hR⟩ := h
  obtain ⟨hg', hz', hR'⟩ := h'
  cases E'
  cases E''
  congr
  exacts [funext fun v => (hg v).trans (hg' v).symm, funext fun v => (hz v).trans (hz' v).symm,
    hR.trans hR'.symm]

private theorem aux_lem_12989 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {z : M.F} {r : ℕ} (h : AuxNs2652 z r) :
    z.AuxNs381 r := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => eq_top_iff.2 (hlo.ge.trans (z.anti ha)), fun a ha => eq_bot_iff.2 ?_⟩
  have hr : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hc a, ← hhi]
  exact z.anti (by exact_mod_cast hr)

theorem aux_eq_lem_6193 (h : E.AuxNs3959 P E') : E'.aux_sym_5734 = E.aux_sym_5734 := by simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, h.2.2]

theorem aux_lem_26122 (h : E.AuxNs3959 P E') {p : ℤ × ℤ} (hp : E'.aux_sym_10349 (p.1, p.2)) : E.aux_sym_10349 (aux_sym_154 p) := by
  obtain ⟨hp0, aux_sym_7039⟩ := hp
  refine ⟨fun h0 => hp0 ?_, fun v aux_sym_6589 => aux_sym_7039 v ?_⟩
  · simp only [aux_sym_154, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h0
    simp [h0.1, h0.2]
  · simp only [aux_sym_10033.AuxStruct29.aux_sym_378, aux_sym_154, E.cast v, aux_sym_9362, Matrix.map_apply] at aux_sym_6589
    have hu : E.aux_sym_9587 v 0 0 * p.1 + E.aux_sym_9587 v 0 1 * p.2 = 0 := by exact_mod_cast aux_sym_6589
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378, h.1 v, aux_sym_9362, Matrix.map_apply]
    exact_mod_cast congrArg (Int.cast : ℤ → aux_sym_7243 P) hu

def aux_sym_3781 (E' : AuxStruct29 (A.res P).M k) (e : ℕ) : ℝ := aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)

theorem aux_le_lem_10636 (h : E.AuxNs3959 P E') (e : ℕ) : 0 ≤ aux_sym_3781 E E' e :=
  sub_nonneg.2 (by simpa [A.aux_sym_9838] using aux_sym_3844.aux_le_lem_1915 (aux_le_lem_9334 E h e))

open Classical in
def aux_sym_3986 (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.AuxNs3959 P E' then ∑ j ∈ Finset.range (2 * E.aux_sym_5734), aux_sym_3781 E h.choose (j + 1) else 0

theorem finset_sum_eq_lem_163 (h : E.AuxNs3959 P E') : aux_sym_3986 E P = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), aux_sym_3781 E E' (j + 1) := by
  have hex : ∃ E'', E.AuxNs3959 P E'' := ⟨E', h⟩
  rw [aux_sym_3986, dite_eq_left hex, aux_eq_lem_3410 E hex.choose_spec h]

theorem aux_sym_9086 (P : Nat.Primes) : 0 ≤ aux_sym_3986 E P := by
  unfold aux_sym_3986
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => aux_le_lem_10636 E h.choose_spec (j + 1), le_rfl]

theorem aux_lem_3925 (d : AuxNs273 A) (P : Nat.Primes) :
    aux_sym_3986 E P ≤ ∑ j ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_9836 P (aux_decl_425 E (j + 1)) (aux_decl_34 E (j + 1)) := by
  unfold aux_sym_3986
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => aux_le_lem_8828 E d h.choose_spec (j + 1),
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem aux_eq_lem_14687 (h : E.AuxNs3959 P E') {p : ℚ × ℚ} {p' : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    aux_sym_2804 (E'.aux_sym_228.aux_sym_347 p') ^ 2 = aux_sym_2804 (E.aux_sym_228.aux_sym_347 p) ^ 2 + 2 * aux_sym_3986 E P := by
  have hE := E.finset_sum_mem_lem_51 hp
  have h_step_42058 := E'.finset_sum_mem_lem_51 hp'
  simp only [aux_eq_lem_6193 E h, h.2.1, aux_sym_279.aux_eq_lem_3563, (A.res P).mass] at h_step_42058
  rw [A.mass] at hE
  simp only [finset_sum_eq_lem_163 E h, aux_sym_3781, Finset.sum_sub_distrib]
  linarith

theorem aux_le_lem_2621 (h : E.AuxNs3959 P E') (p : ℤ × ℤ) (e : ℕ) :
    AuxStruct315.rel ((E'.aux_decl_973 e).map (aux_sym_8762 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.aux_decl_973 e).map (aux_sym_8762 (aux_sym_154 p) e))) ≤ aux_sym_3781 E E' e := by
  have hq : aux_sym_9362 ℚ (aux_sym_8762 p e) = aux_sym_8762 (aux_sym_154 p) e := eq_of_ring_hom_lem_368 (Int.castRingHom ℚ) p e
  have hK : aux_sym_9362 (aux_sym_7243 P) (aux_sym_8762 p e) = aux_sym_8762 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) e :=
    eq_of_ring_hom_lem_368 (Int.castRingHom (aux_sym_7243 P)) p e
  rw [← hq, ← hK]
  refine (AuxStruct315.aux_le_lem_9646 _ (A.aux_sym_8319 P _ _).1).trans ?_
  rw [← aux_sym_3844.aux_eq_lem_6490]
  refine (ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) (AuxStruct318.aux_le_lem_1306 _ _ _ _)).trans_eq ?_
  rw [aux_sym_3844.aux_eq_lem_7888 (aux_le_lem_9334 E h e), A.aux_sym_9838]
  rfl

theorem aux_eq_lem_7220 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (D : AuxStruct29 M k) {p : K × K} (hp : D.aux_sym_10349 p) (j : ℕ) :
    (D.aux_sym_347 p).step (D.aux_sym_5734 - j) = (D.aux_decl_973 (j + 1)).map (aux_sym_8762 p (j + 1)) := by
  have hc : ⌈((D.aux_sym_5734 : ℝ) - j)⌉ = (D.aux_sym_5734 : ℤ) - j := by
    exact_mod_cast Int.ceil_intCast ((D.aux_sym_5734 : ℤ) - j)
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_9223 D hp, show D.aux_sym_204 (D.aux_sym_5734 - j) = j + 1 by simp only [aux_sym_10033.AuxStruct29.aux_sym_204, hc]; omega]

theorem dist_lem_5 (h : E.AuxNs3959 P E') {p : ℤ × ℤ} (hp' : E'.aux_sym_10349 (p.1, p.2)) :
    dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))) (E'.aux_sym_347 (p.1, p.2)) ^ 2 ≤ 4 * E.aux_sym_5734 * aux_sym_3986 E P := by
  have hoff := aux_lem_26122 E h hp'
  have h_step_10213 := aux_eq_lem_6193 E h
  have hxl : AuxNs2652 (E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P))) E.aux_sym_5734 :=
    h_step_10213 ▸ E'.aux_eq_lem_13012 hp' ▸ E'.aux_lem_3719 hp'.1
  have aux_sym_4173 : AuxNs2652 (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))) E.aux_sym_5734 :=
    E.aux_eq_lem_13012 hoff ▸ aux_sym_279.aux_lem_9393 P (E.aux_lem_3719 hoff.1)
  have h_step_47938 : aux_sym_6440.aux_sym_181 (E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P))) =
      aux_sym_6440.aux_sym_181 (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))) := by
    rw [aux_sym_279.aux_eq_lem_3563, ← E.aux_eq_lem_13012 hoff, E.sum_eq_lem_765 hoff.1, ← E'.aux_eq_lem_13012 hp',
      E'.sum_eq_lem_765 hp'.1]
    simp only [h.2.1, aux_sym_279.aux_eq_lem_3563]
  have hxw := aux_lem_12989 hxl
  have hyw := aux_lem_12989 aux_sym_4173
  set x := E'.aux_sym_347 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P))
  set y := A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p)) with hy
  have hsum : ∫ a, AuxStruct315.rel (x.step a) (y.step a) ≤ aux_sym_3986 E P := by
    have h_step_6298 := integral_finset_eq_lem_2 (f := fun a => AuxStruct315.rel (x.step a) (y.step a)) one_pos
      (r := E.aux_sym_5734) (fun a => by simp only [div_one, one_mul]; rw [hxl.1 a, aux_sym_4173.1 a])
      (fun a ha => AuxStruct315.aux_sym_7315 ((hyw.low a (by simpa using ha)).symm ▸ le_top))
      (fun a ha => AuxStruct315.aux_sym_7315 ((hxw.high a (by simpa using ha)).symm ▸ bot_le))
    simp only [one_mul, mul_one] at h_step_6298
    rw [h_step_6298.trans (finset_sum_eq_lem_166 E.aux_sym_5734 fun a => AuxStruct315.rel (x.step a) (y.step a)), finset_sum_eq_lem_163 E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← h_step_10213, aux_eq_lem_7220 E' hp' j, hy, aux_sym_279.aux_sym_4084, h_step_10213, aux_eq_lem_7220 E.toAuxStruct29 hoff j]
    exact aux_le_lem_2621 E h p (j + 1)
  have hd := (aux_sym_6440.integral_dist_le_lem_3 hxw hyw).1
  rw [aux_sym_6440.integral_eq_lem_40 h_step_47938] at hd
  rw [dist_comm]
  nlinarith [(Nat.cast_nonneg E.aux_sym_5734 : (0 : ℝ) ≤ E.aux_sym_5734)]

end AuxNs6798
end aux_sym_4249
