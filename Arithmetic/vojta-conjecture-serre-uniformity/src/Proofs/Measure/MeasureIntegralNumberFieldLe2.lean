import Proofs.NumberField.NumberFieldRingHomZmod

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs2286
variable {A : AuxStruct6}

theorem le_of_matrix_lem_131 (π : A.aux_sym_7730) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.AuxStruct4) (S : A.M.Sub κ) :
    A.B.red π (S.aux_sym_254 (aux_sym_137 t)) ≤ (A.B.red π S).aux_sym_254 (t.map π.aux_sym_81) := by
  rw [← AuxStruct26.Sub.iff_of_matrix_lem_2]
  exact (A.B.matrix_fld_2 π t _).trans ((A.B.red π).monotone (AuxStruct26.Sub.le_of_matrix_lem_3 _ _))

theorem aux_le_lem_5376 (π : A.aux_sym_7730) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (AuxNs6798.lam z R) ≤ AuxNs6798.lam (fun v => A.auxDef_6224 π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := le_of_matrix_lem_131 π (fun (_ : Unit) i => if i = j then (1 : A.AuxStruct4) else 0) ((z j.1).step (R j.1 - j.2))
  have e₁ : aux_sym_137 (fun (_ : Unit) i => if i = j then (1 : A.AuxStruct4) else 0) = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [aux_sym_137, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.AuxStruct4) else 0) π.aux_sym_81 =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem aux_le_lem_9334 {k : ℕ} (E : A.B.AuxNs3693 k) {π : A.aux_sym_7730} {E' : aux_sym_10033.AuxStruct29 (A.aux_sym_81 π).M k} (h : E.AuxNs3959 π E') (e : ℕ) :
    A.B.red π (E.aux_decl_973 e) ≤ E'.aux_decl_973 e := by
  rw [AuxNs6798.aux_eq_lem_5943 E.toAuxStruct29 E.cast E.one, AuxNs6798.aux_eq_lem_5943 E' h.1 E.one, h.2.2, funext h.2.1]
  have h₁ := le_of_matrix_lem_131 π (aux_sym_9362 A.AuxStruct4 (AuxNs6798.co E.aux_sym_9587 E.R e)) (AuxNs6798.lam E.z E.R)
  have e₁ : aux_sym_137 (aux_sym_9362 A.AuxStruct4 (AuxNs6798.co E.aux_sym_9587 E.R e)) = aux_sym_9362 A.F (AuxNs6798.co E.aux_sym_9587 E.R e) := by
    ext i j
    simp [aux_sym_137, aux_sym_9362]
  have e₂ : (aux_sym_9362 A.AuxStruct4 (AuxNs6798.co E.aux_sym_9587 E.R e)).map π.aux_sym_81 = aux_sym_9362 _ (AuxNs6798.co E.aux_sym_9587 E.R e) := by
    ext i j
    simp [aux_sym_9362]
  rw [e₁, e₂] at h₁
  exact h₁.trans (AuxStruct26.Sub.aux_lem_427 _ (aux_le_lem_5376 π E.z E.R))

theorem aux_le_lem_2621 {k : ℕ} (E : A.B.AuxNs3693 k) {π : A.aux_sym_7730} {E' : aux_sym_10033.AuxStruct29 (A.aux_sym_81 π).M k} (h : E.AuxNs3959 π E') (s : A.AuxStruct4)
    (e : ℕ) :
    AuxStruct315.rel ((E'.aux_decl_973 e).map (aux_sym_8762 (π.aux_sym_81 s, 1) e) : (A.aux_sym_81 π).M.Sub Unit)
      (A.aux_sym_27 π ((E.aux_decl_973 e).map (aux_sym_8762 ((s : A.F), 1) e))) ≤ aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) := by
  have low := A.B.matrix_fld_2 π (aux_sym_8762 (s, 1) e) (E.aux_decl_973 e)
  rw [aux_sym_10033.eq_of_ring_hom_lem_368, aux_sym_137, aux_sym_10033.eq_of_ring_hom_lem_368, map_one, map_one] at low
  refine (AuxStruct315.aux_le_lem_9646 _ low).trans ?_
  rw [← aux_sym_3844.aux_eq_lem_6490, ← A.B.aux_sym_9838 π (E.aux_decl_973 e), ← aux_sym_3844.aux_eq_lem_7888 (aux_le_lem_9334 E h e)]
  exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) (AuxStruct318.aux_le_lem_1306 _ _ _ _)

theorem aux_sym_90 {k : ℕ} (E : A.B.AuxNs3693 k) {π : A.aux_sym_7730} {E' : aux_sym_10033.AuxStruct29 (A.aux_sym_81 π).M k} (h : E.AuxNs3959 π E') {s : A.AuxStruct4}
    (hs : E'.aux_sym_10349 (π.aux_sym_81 s, 1)) : E.aux_sym_10349 ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.aux_sym_9587 v 0 0 : A.AuxStruct4) * s + (E.aux_sym_9587 v 0 1 : A.AuxStruct4) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast v, aux_sym_9362] using h₀
  simpa [aux_sym_10033.AuxStruct29.aux_sym_378, h.1 v, aux_sym_9362] using congrArg π.aux_sym_81 int

end AuxNs2286

open AuxNs2286 in
theorem aux_lem_11009 : AuxNs2286 := by
  intro A k E π E' s h hs'
  have hp := aux_sym_90 E h hs'
  have h_step_10213 : E'.aux_sym_5734 = E.aux_sym_5734 := by rw [aux_sym_10033.AuxStruct29.aux_sym_5734, h.2.2, aux_sym_10033.AuxStruct29.aux_sym_5734]
  have hx : AuxNs3783 (E'.aux_sym_347 (π.aux_sym_81 s, 1)) 1 E.aux_sym_5734 :=
    aux_iff_lem_984.2 (h_step_10213 ▸ E'.aux_eq_lem_13012 hs' ▸ E'.aux_lem_3719 hs'.1)
  have hy : AuxNs3783 (A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), 1))) 1 E.aux_sym_5734 :=
    aux_iff_lem_984.2 (AuxStruct6.aux_lem_9393 π (E.aux_eq_lem_13012 hp ▸ E.aux_lem_3719 hp.1))
  have mean : (E'.aux_sym_347 (π.aux_sym_81 s, 1)).aux_sym_181 = (A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), 1))).aux_sym_181 := by
    rw [AuxStruct6.aux_eq_lem_3563, ← E.aux_eq_lem_13012 hp, ← E'.aux_eq_lem_13012 hs', E.sum_eq_lem_765 hp.1, E'.sum_eq_lem_765 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact AuxStruct6.aux_eq_lem_3563 π (E.z v)
  have l1 : ∫ a, AuxStruct315.rel ((E'.aux_sym_347 (π.aux_sym_81 s, 1)).step a) ((A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 (j + 1)) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (j + 1))) := by
    rw [integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hy.aux_sym_7862.low a (mul_one (E.aux_sym_5734 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hx.2.2 a (mul_one (E.aux_sym_5734 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [AuxNs6798.finset_sum_eq_lem_166 _
      fun a => AuxStruct315.rel ((E'.aux_sym_347 (π.aux_sym_81 s, 1)).step a) ((A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [AuxStruct6.aux_sym_4084, AuxNs6798.aux_eq_lem_7220 E.toAuxStruct29 hp, ← h_step_10213, AuxNs6798.aux_eq_lem_7220 E' hs']
    exact aux_le_lem_2621 E h s _
  have law := (aux_sym_6440.integral_dist_le_lem_3 hx.aux_sym_7862 hy.aux_sym_7862).1
  rw [aux_sym_6440.integral_eq_lem_40 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.aux_sym_5734.cast_nonneg (α := ℝ))]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
