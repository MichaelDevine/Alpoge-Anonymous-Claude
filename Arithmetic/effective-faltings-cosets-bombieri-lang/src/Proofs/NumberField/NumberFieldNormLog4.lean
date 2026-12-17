module
public import Proofs.NumberField.NumberFieldMvpolyFinset6
public import Proofs.Scheme.SchemeSheafNumberField2
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956
open AuxNs745

private theorem aux_lem_3156 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, aux_sym_6589⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, aux_sym_6589⟩

private theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [AuxStruct13.val, ha]

private theorem aux_eq_lem_1755 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hc, aux_sym_6400 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

private theorem le_of_number_field_lem_65 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) {a c : ℕ}
    (h : a ≤ c) : w.bound (aux_decl_18 a) ≤ w.bound (aux_decl_18 c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : aux_decl_18 c = aux_decl_18 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (aux_decl_18 a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (aux_decl_18 a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem aux_lem_24828 : AuxNs745 := by
  intro hPL G G' h_step_51950 hL hC h_step_44540 g P T s t b hP hT hs ht hb hF F _ _ z w hz hw
  have hG := h_step_51950.1
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn := aux_le_lem_3229 hP
  obtain ⟨h_step_24276, hSc⟩ := hC E g (show Fintype.card (Fin P.n) ≤ g by simpa using hn)
  let S : Set P.K := {f | aux_sym_9536 g (P.x ∘ T) f}
  have : Fintype S := h_step_24276.fintype
  have h_step_31628 : Fintype.card S ≤ G g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let g₁ := G^[4] g
  have h_step_34859 : g ≤ g₁ := hG.aux_sym_582 4 g
  have h_step_35149 : G g₁ ≤ G' g := h_step_51950.le (i := 5) (Function.iterate_succ_apply' G 4 g).ge (by norm_num)
  have hsize : ∀ u : Fin P.n → S, aux_sym_9536 (G^[3] g) (P.x ∘ T) (P.aux_sym_10671 fun i => (u i : P.K)) ∧
      aux_sym_9536 (G^[4] g) (P.x ∘ T) (b * P.aux_sym_10671 fun i => (u i : P.K)) :=
    fun u => aux_lem_18224 hG hL hP hT hb fun i => (u i).2
  have hcard : Fintype.card (Fin P.n → S) ≤ g₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.up (hG.aux_sym_32 (i := 1) (by simpa using h_step_31628) (hn.trans (hG.aux_sym_582 1 g))) (by norm_num)
  have h_step_14620 : E.AuxStruct302 g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans h_step_34859, by simpa using hs.trans h_step_34859,
      fun l => aux_lem_3156 h_step_34859 (ht l)⟩
  have hFc : E.AuxStruct302 g₁ fun u : Fin P.n → S => b * P.aux_sym_10671 fun i => (u i : P.K) :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans h_step_34859, hcard, fun u => (hsize u).2⟩
  have aux_sym_1515 : ∀ O : ValuationSubring E.K, AuxNs711 O t →
      ∃ u : Fin P.n → S, 1 ≤ O.valuation (b * P.aux_sym_10671 fun i => (u i : P.K)) := by
    intro O hO
    obtain ⟨u, hu, h1⟩ := hF O hO
    exact ⟨fun i => ⟨u i, hu i⟩, h1⟩
  have hgen : auxDef_12161 (G g₁) E.y z := fun f hf => hz f (aux_lem_3156 h_step_35149 hf)
  obtain ⟨j, hj⟩ := h_step_44540 E g₁ (Fin s) (Fin P.n → S) t _ h_step_14620 hFc aux_sym_1515 F z w hgen
    fun l => (hw l).trans (le_of_number_field_lem_65 hPL w h_step_34859)
  set u : Fin P.n → P.K := fun i => (j i : P.K)
  have h_step_11398 : b ∈ z.A := hz b (aux_lem_3156 (h_step_51950.le (i := 0) le_rfl (by norm_num)) hb)
  have h_step_46070 : P.aux_sym_10671 u ∈ z.A := hz _ (aux_lem_3156 (h_step_51950.le (i := 3) le_rfl (by norm_num)) (hsize j).1)
  have aux_sym_2961 := (hPL F).1 w
  have aux_sym_7560 := (hPL F).2.1 w
  have hj' : 1 ≤ w.bound (aux_decl_18 (G g₁)) * (w.norm (z.val b) * w.norm (z.val (P.aux_sym_10671 u))) := by
    rw [← (aux_sym_2961 _ _).1, ← aux_eq_lem_1755 z h_step_11398 h_step_46070]
    exact hj
  have hB1 : 1 ≤ w.bound (aux_decl_18 (G g₁)) := (aux_sym_7560 _ 1).1
  have hnb := (aux_sym_2961 (z.val b) 1).2.2.1
  have h_step_15334 := (aux_sym_2961 (z.val (P.aux_sym_10671 u)) 1).2.2.1
  have hpos : 0 < w.norm (z.val b) * w.norm (z.val (P.aux_sym_10671 u)) := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have aux_sym_989 : 0 < w.norm (z.val b) := lt_of_le_of_ne hnb fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have h_step_35628 : 0 < w.norm (z.val (P.aux_sym_10671 u)) :=
    lt_of_le_of_ne h_step_15334 fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  refine ⟨u, fun i => (j i).2, fun h0 => ?_, ?_⟩
  · rw [h0, aux_sym_290, ((aux_sym_2961 0 1).2.2.2.1).2 rfl] at h_step_35628
    exact lt_irrefl _ h_step_35628
  · have aux_sym_5417 : 0 ≤ Real.log (w.bound (aux_decl_18 (G g₁))) + Real.log (w.norm (z.val b)) +
        Real.log (w.norm (z.val (P.aux_sym_10671 u))) := by
      rw [← Real.log_mul (by positivity) aux_sym_989.ne', ← Real.log_mul (by positivity) h_step_35628.ne']
      exact Real.log_nonneg (by rw [mul_assoc]; exact hj')
    have h_step_45557 := Real.log_le_log (by positivity) (le_of_number_field_lem_65 hPL w h_step_35149)
    linarith

end aux_sym_5167.AuxNs416
