module
public import Proofs.Measure.MeasureMatrixTendstoMem3
import Proofs.Measure.MeasureIntegrableIntegral92
import Proofs.Convex.ConvexMatrixTendstoMem2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxNs227
set_option warn.classDefReducibility false
universe u

namespace aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem convex_lem_18 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.aux_sym_3447 S) :=
  AuxNs227.convex_lem_18 hS ho
private theorem aux_le_lem_4858 (S : T.Sub ι) : 0 ≤ T.aux_sym_332 S := ENNReal.toReal_nonneg
private theorem AuxNs94.ennreal_eq_lem_26 (h : T.AuxNs94 S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.aux_sym_332 S) := by
  rw [aux_eq_lem_2998 h hφ, ennreal_eq_lem_12 h hφ]

private theorem aux_lem_4478 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {r : ℝ}
    (h : ∀ φ, 0 ≤ φ → T.aux_sym_3447 S φ = φ * r) : T.AuxNs94 S := by
  have hr : aux_sym_7793 T S = r := tendsto_nhds_unique (tendsto_nhds_lem_233 hS ho)
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun φ hφ => by
      simp only [h φ hφ.le, mul_div_cancel_left₀ _ hφ.ne']))
  refine ⟨hS, ho, fun t ht => le_antisymm ?_ (le_inf (T.aux_sym_2354 t ht S hS) ((aux_sym_4375 t hS aux_mem_lem_2553).2 ho))⟩
  refine T.strict ?_
  have e := T.rel_add (le_inf (T.aux_sym_2354 t ht S hS) ((aux_sym_4375 t hS aux_mem_lem_2553).2 ho)) inf_le_left
  rw [T.fld_2898, ennreal_eq_lem_22 hS ho ht, hr, ← ennreal_eq_lem_6 ho ht, h t ht] at e
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (add_zero _).symm))

theorem aux_iff_lem_1072 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.AuxNs94 S ↔ ∀ φ, 0 ≤ φ → T.aux_sym_3447 S φ = φ * T.aux_sym_332 S :=
  ⟨fun h φ hφ => by rw [aux_sym_3447, h.ennreal_eq_lem_26 hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (aux_le_lem_4858 S))],
    aux_lem_4478 hS ho⟩
theorem aux_lem_29874 : T.AuxNs94 (T.o.pow ι) ∧ T.aux_sym_332 (T.o.pow ι) = Fintype.card ι := by
  refine ⟨⟨aux_mem_lem_2553, le_rfl, fun t ht => inf_eq_right.2 (T.aux_sym_2354 t ht _ aux_mem_lem_2553)⟩, ?_⟩
  rw [aux_sym_332, ennreal_card_eq_lem_3 zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem aux_lem_25738 : T.AuxNs94 (⊥ : T.Sub ι) ∧ T.aux_sym_332 (⊥ : T.Sub ι) = 0 :=
  ⟨⟨T.bot_mem' ι, bot_le, fun _ _ => by rw [bot_inf_eq, aux_eq_lem_13946]⟩, by rw [aux_sym_332, T.aux_sym_7315 bot_le, ENNReal.toReal_zero]⟩
theorem AuxNs94.aux_decl_208 (h : T.AuxNs94 S) (h' : T.AuxNs94 S') : T.AuxNs94 (S ⊓ S') :=
  ⟨(T.C ι).inf_mem h.1 h'.1, inf_le_left.trans h.2.1, fun t ht => by
    rw [inf_inf_distrib_right, h.2.2 t ht, h'.2.2 t ht, aux_eq_lem_5686 t h.1 h'.1]⟩
theorem AuxNs94.aux_sym_1331 (h : T.AuxNs94 S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (hB : T.AuxNs94 B) :
    T.AuxNs94 (S ⊓ B.aux_sym_254 g) := by
  refine ⟨T.aux_sym_1331 g S h.1 B hB.1, inf_le_left.trans h.2.1, fun t ht => ?_⟩
  have le : T.aux_sym_9569 t (T.o.pow ι) ≤ (T.aux_sym_9569 t (T.o.pow κ)).aux_sym_254 g := AuxStruct26.Sub.iff_of_matrix_lem_2.1 <| by
    rw [← aux_sym_10593 t g aux_mem_lem_2553]
    exact (aux_sym_4375 t (T.matrix_fld_28 g _ aux_mem_lem_2553) aux_mem_lem_2553).2 (le_of_matrix_lem_27 g le_rfl)
  rw [eq_of_matrix_lem_327 t g h.1 hB.1, ← h.2.2 t ht, ← hB.2.2 t ht, AuxStruct26.Sub.eq_of_matrix_lem_9]
  exact le_antisymm (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans le)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))
theorem AuxNs94.aux_sym_6126 (h : T.AuxNs94 S) {B : T.Sub κ} (hB : T.AuxNs94 B) :
    T.AuxNs94 (S.aux_sym_6126 B) ∧ T.aux_sym_332 (S.aux_sym_6126 B) = T.aux_sym_332 S + T.aux_sym_332 B := by
  refine ⟨⟨T.fld_1739 S h.1 B hB.1, by rw [AuxStruct26.Sub.aux_eq_lem_568]; exact AuxStruct26.Sub.aux_le_lem_2000 h.2.1 hB.2.1, fun t ht => ?_⟩, ?_⟩
  · rw [AuxStruct26.Sub.aux_eq_lem_568, aux_eq_lem_5407 t aux_mem_lem_2553 aux_mem_lem_2553, AuxStruct26.Sub.aux_eq_lem_6102, h.2.2 t ht, hB.2.2 t ht, aux_eq_lem_5407 t h.1 hB.1]
  · rw [aux_sym_332, AuxStruct26.Sub.aux_eq_lem_568, aux_eq_lem_5407 1 aux_mem_lem_2553 aux_mem_lem_2553, T.aux_eq_lem_368, ENNReal.toReal_add
      (aux_ne_lem_109 h.2.1 zero_le_one) (aux_ne_lem_109 hB.2.1 zero_le_one), aux_sym_332, aux_sym_332]
theorem AuxNs94.aux_eq_lem_154 (h : T.AuxNs94 S) (h' : T.AuxNs94 S') (le : S ≤ S') (e : T.aux_sym_332 S' ≤ T.aux_sym_332 S) : S = S' := by
  refine le_antisymm le (aux_le_lem_7928 h'.1 h.1 fun φ => T.strict ?_)
  have := aux_eq_lem_4163 le φ
  rw [h'.ennreal_eq_lem_26 φ.cast_nonneg, h.ennreal_eq_lem_26 φ.cast_nonneg] at this
  have key : T.rel S' (T.aux_sym_3054 φ S) + ENNReal.ofReal (φ * T.aux_sym_332 S) ≤ 0 + ENNReal.ofReal (φ * T.aux_sym_332 S) := by
    rw [zero_add, ← this]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left e φ.cast_nonneg)
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top key)
theorem AuxNs94.aux_eq_lem_9031 (h : T.AuxNs94 S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.aux_sym_9569 t S) = ENNReal.ofReal (t * T.aux_sym_332 S) := ennreal_eq_lem_12 h ht
private theorem AuxNs94.ennreal_eq_lem_25 (h : T.AuxNs94 S) (h' : T.AuxNs94 S') (le : S' ≤ S) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.aux_sym_3054 φ S') = ENNReal.ofReal (φ * (T.aux_sym_332 S - T.aux_sym_332 S')) := by
  have := aux_eq_lem_4163 le φ
  rw [h.ennreal_eq_lem_26 hφ, h'.ennreal_eq_lem_26 hφ] at this
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (aux_le_lem_4858 _)), this,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
theorem AuxNs94.ennreal_le_lem_30 (h : T.AuxNs94 S) (h' : T.AuxNs94 S') {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel S (T.aux_sym_3054 φ S') ≤ ENNReal.ofReal (φ * (T.aux_sym_332 S - T.aux_sym_332 (S ⊓ S'))) :=
  (T.aux_le_lem_9646 S (sup_le_sup_right inf_le_right _)).trans_eq (h.ennreal_eq_lem_25 (h.aux_decl_208 h') inf_le_left hφ)

private theorem tendsto_nhds_lem_191 (hS : S ∈ T.C ι) :
    T.AuxNs1647 (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.aux_sym_9569 (-t) S) (T.aux_decl_279 S) ∧
      ∀ φ, Tendsto (fun t : ℝ≥0 => T.rel (T.aux_decl_279 S) (T.aux_sym_3054 φ (T.o.pow ι ⊓ T.aux_sym_9569 (-t) S))) atTop (𝓝 0) :=
  tendsto_nhds_of_nnreal_lem_14 (fun _ => (T.C ι).inf_mem aux_mem_lem_2553 (T.aux_sym_7336 _ S hS))
    (fun _ _ st => inf_le_inf_left _ (aux_sym_9837 (neg_le_neg (NNReal.coe_le_coe.2 st)) hS)) aux_mem_lem_2553
    fun _ => inf_le_left
private theorem aux_eq_lem_1396 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (T.aux_decl_279 S) (T.aux_sym_9569 φ (T.o.pow ι)) = T.rel S (T.aux_sym_9569 φ S) := by
  have lim := ((tendsto_nhds_lem_191 hS).2 φ).add ((tendsto_nhds_lem_269 hS ho hφ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [zero_add] at lim
  have e : Tendsto (fun _ : ℝ≥0 => T.rel (T.aux_decl_279 S) (T.aux_sym_9569 φ (T.o.pow ι))) atTop (𝓝 (T.rel S (T.aux_sym_9569 φ S))) :=
    lim.congr fun t => by
      simp only [Function.comp_apply, id, aux_eq_lem_4490 hS]
      exact (aux_eq_lem_4163 ((tendsto_nhds_lem_191 hS).1.2.1 _ ⟨t, rfl⟩) φ).symm
  exact tendsto_nhds_unique tendsto_const_nhds e
private theorem aux_eq_lem_7421 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.aux_sym_332 (T.aux_decl_279 S) = aux_sym_7793 T S := by
  rw [aux_sym_332, aux_eq_lem_1396 hS ho zero_le_one, aux_sym_7793]
theorem tendsto_nhds_le_lem_5 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.AuxNs94 (T.aux_decl_279 S) ∧ S ≤ T.aux_decl_279 S ∧
    Tendsto (fun φ => T.aux_sym_3447 S φ / φ) atTop (𝓝 (T.aux_sym_332 (T.aux_decl_279 S))) := by
  have sp := (tendsto_nhds_lem_191 hS).1
  have le : S ≤ T.aux_decl_279 S := (sp.2.1 _ ⟨0, rfl⟩).trans' (le_inf ho (by rw [NNReal.coe_zero, neg_zero, aux_eq_lem_845 hS]))
  refine ⟨aux_lem_4478 sp.1 (sp.2.2 _ aux_mem_lem_2553 fun _ ⟨_, e⟩ => e ▸ inf_le_left) (r := aux_sym_7793 T S) fun φ hφ => ?_, le, ?_⟩
  · rw [aux_sym_3447, aux_eq_lem_1396 hS ho hφ, ennreal_eq_lem_22 hS ho hφ, ENNReal.toReal_ofReal (mul_nonneg hφ (aux_le_lem_602 S))]
  · rw [aux_eq_lem_7421 hS ho]
    exact tendsto_nhds_lem_233 hS ho
theorem aux_lem_10835 (hS : S ∈ T.C ι) (h' : T.AuxNs94 S') (le : S ≤ S') : T.aux_decl_279 S ≤ S' := by
  refine (tendsto_nhds_lem_191 hS).1.2.2 _ h'.1 ?_
  rintro _ ⟨t, rfl⟩
  have hX := (T.C ι).inf_mem aux_mem_lem_2553 (T.aux_sym_7336 (-t) S' h'.1)
  refine (inf_le_inf_left _ ((aux_sym_4375 _ hS h'.1).2 le)).trans ((aux_sym_4375 t hX h'.1).1 ?_)
  rw [aux_eq_lem_5686 t aux_mem_lem_2553 (T.aux_sym_7336 _ S' h'.1), ← aux_lem_19528 _ _ h'.1, add_neg_cancel, aux_eq_lem_845 h'.1, inf_comm,
    h'.2.2 t t.2]
theorem aux_eq_lem_12753 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.aux_decl_279 (S ⊓ S') = T.aux_decl_279 S ⊓ T.aux_decl_279 S' := by
  have hi := (T.C ι).inf_mem hS hS'
  have p := (tendsto_nhds_le_lem_5 hS ho).1.aux_decl_208 (tendsto_nhds_le_lem_5 hS' ho').1
  have hs : T.aux_decl_279 S ⊔ T.aux_decl_279 S' ∈ T.C ι := (T.C ι).sup_mem (tendsto_nhds_le_lem_5 hS ho).1.1 (tendsto_nhds_le_lem_5 hS' ho').1.1
  have aux_sym_6886 := tendsto_nhds_le_lem_5 hi (inf_le_left.trans ho)
  refine aux_sym_6886.1.aux_eq_lem_154 p ?_ ?_
  · exact le_inf (aux_lem_10835 hi (tendsto_nhds_le_lem_5 hS ho).1 (inf_le_left.trans (tendsto_nhds_le_lem_5 hS ho).2.1))
      (aux_lem_10835 hi (tendsto_nhds_le_lem_5 hS' ho').1 (inf_le_right.trans (tendsto_nhds_le_lem_5 hS' ho').2.1))
  · have := aux_eq_lem_9364 (tendsto_nhds_le_lem_5 hS ho).1.1 (tendsto_nhds_le_lem_5 hS ho).1.2.1 (tendsto_nhds_le_lem_5 hS' ho').1.1 (tendsto_nhds_le_lem_5 hS' ho').1.2.1
    have m := aux_le_lem_4595 ((T.C ι).sup_mem hS hS') hs (sup_le (tendsto_nhds_le_lem_5 hS ho).1.2.1 (tendsto_nhds_le_lem_5 hS' ho').1.2.1)
      (sup_le_sup (tendsto_nhds_le_lem_5 hS ho).2.1 (tendsto_nhds_le_lem_5 hS' ho').2.1)
    have := aux_eq_lem_9364 hS ho hS' ho'
    rw [← aux_eq_lem_1506 (tendsto_nhds_le_lem_5 hS ho).1, ← aux_eq_lem_1506 (tendsto_nhds_le_lem_5 hS' ho').1, aux_eq_lem_7421 hS ho, aux_eq_lem_7421 hS' ho'] at *
    rw [aux_eq_lem_1506 p, aux_eq_lem_7421 hi (inf_le_left.trans ho)]
    linarith
theorem aux_eq_lem_4086 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.aux_decl_279 ((T.aux_decl_279 S).map g) = T.aux_decl_279 (S.map g) := by
  have p := tendsto_nhds_le_lem_5 hS ho
  have hm := T.matrix_fld_28 g _ p.1.1
  have hm' := tendsto_nhds_le_lem_5 hm (le_of_matrix_lem_27 g p.1.2.1)
  have hn := tendsto_nhds_le_lem_5 (T.matrix_fld_28 g S hS) (le_of_matrix_lem_27 g ho)
  refine (hn.1.aux_eq_lem_154 hm'.1 (aux_lem_10835 (T.matrix_fld_28 g S hS) hm'.1 ((AuxStruct26.Sub.aux_lem_91 g p.2.1).trans hm'.2.1)) ?_).symm
  have k := mem_of_matrix_lem_20 g hS
  have k' := mem_of_matrix_lem_20 g p.1.1
  have a := eq_of_matrix_lem_705 g hS ho
  have b := eq_of_matrix_lem_705 g p.1.1 p.1.2.1
  have := aux_le_lem_4595 k k' (inf_le_left.trans p.1.2.1) (inf_le_inf_right _ p.2.1)
  rw [aux_eq_lem_7421 hm (le_of_matrix_lem_27 g p.1.2.1), aux_eq_lem_7421 (T.matrix_fld_28 g S hS) (le_of_matrix_lem_27 g ho)]
  rw [← aux_eq_lem_1506 p.1, aux_eq_lem_7421 hS ho] at b
  linarith
theorem eq_of_matrix_lem_511 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    T.aux_sym_332 (T.aux_decl_279 S) = T.aux_sym_332 (T.aux_decl_279 (S.map g)) + T.aux_sym_332 (T.aux_decl_279 (S ⊓ AuxStruct26.Sub.aux_sym_254 g ⊥)) := by
  rw [aux_eq_lem_7421 hS ho, aux_eq_lem_7421 (T.matrix_fld_28 g S hS) (le_of_matrix_lem_27 g ho), aux_eq_lem_7421 (mem_of_matrix_lem_20 g hS) (inf_le_left.trans ho),
    eq_of_matrix_lem_705 g hS ho]
theorem aux_eq_lem_11492 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    T.aux_sym_332 (T.aux_decl_279 (S ⊔ S')) + T.aux_sym_332 (T.aux_decl_279 (S ⊓ S')) = T.aux_sym_332 (T.aux_decl_279 S) + T.aux_sym_332 (T.aux_decl_279 S') := by
  rw [aux_eq_lem_7421 ((T.C ι).sup_mem hS hS') (sup_le ho ho'), aux_eq_lem_7421 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho),
    aux_eq_lem_7421 hS ho, aux_eq_lem_7421 hS' ho', aux_eq_lem_9364 hS ho hS' ho']

theorem integral_card_lt_of_integrable_lem {A : ℝ → T.Sub ι} (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.AuxNs1647 (Set.range fun b => T.aux_sym_9569 (-b) (A b)) n ∧
      T.toAuxStruct262.aux_sym_10069 n = ∫ b, (T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :=
  AuxNs227.integral_card_lt_of_integrable_lem hA anti int
set_option linter.unusedVariables false in
theorem aux_lem_31335 {A : ℝ → T.Sub ι} (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A)
    (top : ∃ b, A b = T.o.pow ι) {n : T.Sub ι} (h : T.AuxNs1647 (Set.range fun b => T.aux_sym_9569 (-b) (A b)) n)
    (hn : n ∈ T.L ι) : IsLUB (Set.range fun b => T.aux_sym_9569 (-b) (A b)) n := by
  obtain ⟨b, hb⟩ := top
  obtain ⟨N, hN, lub⟩ := aux_lem_298 (G := Set.range fun b => T.aux_sym_9569 (-b) (A b))
    (by rintro _ ⟨c, rfl⟩; exact T.aux_sym_7336 _ _ (hA c).1) ⟨b, congrArg (fun X => T.aux_sym_9569 (-b) X) hb⟩ hn h.2.1
  exact (le_antisymm (lub.2 h.2.1) (h.2.2 N (T.fld_1412 ι hN) lub.1)) ▸ lub
end aux_sym_223

end aux_sym_4249
