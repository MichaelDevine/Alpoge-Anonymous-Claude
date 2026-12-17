module
public import Proofs.NumberField.NumberFieldPolyRingHomNeZero2
public import Proofs.Polynomial.PolyTraceRingHom4
public import Proofs.Computability.ComputableLe6
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq10

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ} {Ω : Type}

section Degrees

variable {R : Type} [CommRing R] (hG : aux_sym_8606 G) (hb : s.AuxNs5898 (G^[0] b)) (t : AuxNs1848 s R)
include hG hb

private theorem aux_le_lem_8462 (c : s.σ.Γ) : (auxDef_12916 R).aux_sym_3472.size (t.aux_sym_4716 c) ≤ G^[8] b :=
  (auxDef_12916 R).aux_le_lem_1474 hG (hb.model.aux_le_lem_3215 hG) fun _ => aux_le_lem_10174 _

private theorem aux_le_lem_7684 (η : s.auxDef_1933) : (auxDef_12916 R).aux_decl_80.size (t.auxDef_6200 η) ≤ G^[1] b :=
  (poly_eq_lem_38 _).trans_le ((t.aux_lem_20263 η).2.trans (hb.aux_lem_12650 hG η))

private theorem aux_le_lem_3750 (c : s.σ.Γ) :
    (auxDef_12916 R).aux_sym_3472.size (derivative (t.aux_sym_4716 c) ^ s.σ.auxDef_1669) ≤ G^[13] b :=
  (auxDef_12916 R).aux_sym_3472.aux_sym_32 hG ((auxDef_12916 R).aux_decl_80.aux_sym_3250 hG (aux_le_lem_8462 hG hb t c))
    (hG.up (hb.model.aux_le_lem_3215 hG) (by norm_num))

private theorem aux_le_lem_9802 (η : s.auxDef_1933) : (auxDef_12916 R).aux_sym_3472.size (t.aux_sym_6956 η) ≤ G^[13] b := by
  rcases η with c | v
  · exact aux_le_lem_3750 hG hb t c
  · have hc : (auxDef_12916 R).aux_decl_80.size (t.aux_sym_4650 (.inr v)) ≤ G^[3] b :=
      (auxDef_12916 R).aux_decl_80.aux_sym_351 hG ((auxDef_12916 R).aux_sym_7420 hG (aux_le_lem_10174 _))
        ((auxDef_12916 R).aux_decl_80.aux_lem_490 hG (aux_le_lem_7684 hG hb t _) ((auxDef_12916 R).aux_sym_7420 hG (aux_le_lem_10174 _)))
    have aux_sym_6589 : (auxDef_12916 R).aux_decl_80.size (polyDef_109 t.aux_sym_177 v) ≤ G^[5] b :=
      (auxDef_12916 R).le_of_card_lem_11 hG (hG.card_le_lem_283 hb.branch.values) (fun _ => aux_le_lem_10174 _) v
    exact hG.up ((auxDef_12916 R).aux_decl_80.aux_sym_7420 hG ((auxDef_12916 R).aux_lem_23831 hG aux_sym_6589 (hG.up hc (by norm_num))))
      (by norm_num)

end Degrees

namespace AuxStruct320

private theorem poly_ne_zero_lem_18 (hG : aux_sym_8606 G) (hb : s.AuxNs5898 b) (V : AuxStruct320 s d Ω)
    (t : AuxNs1848 s V.AuxNs109) (h_step_32086 : ∀ c o, (t.aux_sym_4716 c).map (mapRingHom (V.aux_sym_42 o)) = (V.C o).G c)
    (hπ : ∀ o, (AuxNs4401.polyCoeffSumDef_2 t.branch).map (V.aux_sym_42 o) = (V.C o).π)
    (h_step_42392 : AuxNs4401.AuxNs364 t.branch t.core) (η : s.auxDef_1933) :
    ∃ (U : V.AuxNs109[X][Y]) (D : V.AuxNs109[X]), (∀ o, D.map (V.aux_sym_42 o) ≠ 0) ∧ t.aux_sym_4716 (s.auxDef_10157 η) ∣
      U * (derivative (t.aux_sym_4716 (s.auxDef_10157 η)) ^ s.σ.auxDef_1669 * Polynomial.C (derivative (t.auxDef_6200 η))) -
        Polynomial.C (D.comp (t.aux_sym_4650 η)) ∧
      (auxDef_12916 _).aux_sym_3472.size U ≤ (aux_sym_1727 G)^[64] b ∧ D.natDegree ≤ (aux_sym_1727 G)^[64] b := by
  have hH : aux_sym_8606 (aux_sym_1727 G) := hG.aux_sym_9103 1
  have aux_sym_989 : s.AuxNs5898 ((aux_sym_1727 G)^[0] b) := hb
  have hρ : t.aux_sym_91 η * t.aux_sym_8676 η = 1 := by
    rcases η with c | v
    · simp [AuxNs1848.aux_sym_91, AuxNs1848.aux_sym_8676]
    · exact h_step_42392.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.auxDef_1669 := lt_of_lt_of_le (by norm_num) s.σ.aux_le_lem_2594
  have aux_sym_8036 : ∀ o, aevalAeval ((V.C o).aux_sym_10431 (s.auxDef_10157 η)) ((V.C o).aux_sym_2797 (s.auxDef_10157 η))
      ((derivative (t.aux_sym_4716 (s.auxDef_10157 η)) ^ s.σ.auxDef_1669 * Polynomial.C (derivative (t.auxDef_6200 η))).map
        (mapRingHom (V.aux_sym_42 o))) ≠ 0 := fun o => by
    have hP := ((V.C o).aux_sym_4741 (s.auxDef_10157 η)).aux_sym_356.2.1
    rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, h_step_32086, map_mul, map_pow, Polynomial.map_C,
      aevalAeval_C]
    refine mul_ne_zero (pow_ne_zero _ hP) ?_
    rcases η with c | v
    · simp [AuxNs1848.auxDef_6200]
    · have h_step_9073 : (t.auxDef_6200 (.inr v)).map (V.aux_sym_42 o) = (V.C o).π := hπ o
      rw [coe_mapRingHom, ← derivative_map, h_step_9073]
      intro h0
      have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
        (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
      have hD : derivative (V.C o).π = 0 :=
        transcendental_iff.1 ((V.C o).aux_lem_18760 s.σ.aux_decl_918) _ h0
      have := derivative_eq_zero.1 hD
      have := s.β.d_pos
      omega
  have hE : (auxDef_12916 _).aux_sym_3472.size
      (derivative (t.aux_sym_4716 (s.auxDef_10157 η)) ^ s.σ.auxDef_1669 * Polynomial.C (derivative (t.auxDef_6200 η))) ≤ (aux_sym_1727 G)^[14] b :=
    (auxDef_12916 _).aux_sym_3472.aux_sym_351 hH (aux_le_lem_3750 hH aux_sym_989 t _)
      (hH.up ((auxDef_12916 _).aux_decl_80.aux_sym_7420 hH ((auxDef_12916 _).aux_sym_3250 hH (aux_le_lem_7684 hH aux_sym_989 t η)))
        (by norm_num))
  obtain ⟨U, D, hU, h_step_30864, hdvd, hD⟩ := (auxDef_12916 _).aux_ne_zero_lem_630 hH (c := t.aux_decl_415 η) hn (s.aux_lt_lem_867 η)
    (t.aux_lem_31578 _) (t.aux_lem_20263 η) hρ (hH.up (aux_sym_989.model.aux_le_lem_3215 hH) (by norm_num))
    (hH.up (aux_sym_989.aux_lem_12650 hH η) (by norm_num)) (hH.up (aux_le_lem_8462 hH aux_sym_989 t _) (by norm_num)) hE
    (hH.up (aux_le_lem_7684 hH aux_sym_989 t η) (by norm_num)) (aux_le_lem_10174 _) (aux_le_lem_10174 _) (aux_le_lem_10174 _)
  exact ⟨U, D, fun o => hD _ _ (V.aux_sym_42 o) _ _ (by rw [h_step_32086]; exact ((V.C o).aux_sym_4741 _).aux_lem_11925) (aux_sym_8036 o), hdvd,
    hU, (poly_eq_lem_38 D).symm.trans_le h_step_30864⟩

end AuxStruct320

theorem AuxNs1083.aux_eq_lem_14677 (hG : aux_sym_8606 G) (hs : s.AuxNs670) (hb : s.AuxNs5898 b)
    (V : AuxNs1083 hT s d Ω) {U aux_sym_7085 q aux_sym_4614 : V.AuxNs109} (hU : U * aux_sym_7085 = 1) (hq : q * aux_sym_4614 = 1) :
    ∃ t : AuxNs1848 s V.AuxNs109, t.U = U ∧ t.aux_sym_7085 = aux_sym_7085 ∧ t.q = q ∧ t.aux_sym_4614 = aux_sym_4614 ∧
      (∀ o, (V.C o).AuxNs1843 (V.f o) (t.ringHomDef_94 (V.aux_sym_42 o))) ∧
      ∀ o, (t.ringHomDef_94 (V.aux_sym_42 o)).AuxNs5898 (auxDef_12916 _) (aux_sym_1727^[2] G b) := by
  classical
  have hH : aux_sym_8606 (aux_sym_1727 G) := hG.aux_sym_9103 1
  have aux_sym_989 : s.AuxNs5898 ((aux_sym_1727 G)^[0] b) := hb
  obtain ⟨x, y, aux_sym_10258, w, W, h_step_20283, h_step_3386, h_step_34942, h_step_32086, hπ, aux_sym_1515, hw0, h_step_39649, h_step_16388, h_step_50749⟩ := V.aux_ne_zero_lem_112 hs
  let t₀ : AuxNs1848 s V.AuxNs109 := ⟨x, y, aux_sym_10258, U, aux_sym_7085, q, aux_sym_4614, 0, 0, 0, 0⟩
  choose Uc D hD hUc h_step_49844 hDs using AuxStruct320.poly_ne_zero_lem_18 hG hb V.toAuxStruct320 t₀ h_step_32086 hπ h_step_3386
  choose l hl hln using fun η => AuxNs2579.poly_le_of_number_field_lem (D η) (hD η)
  have key : ∀ η, t₀.aux_sym_4716 (s.auxDef_10157 η) ∣
      (Polynomial.C (Polynomial.C (t₀.aux_sym_91 η)) * t₀.aux_sym_6956 η * Uc η) *
        (derivative (t₀.aux_sym_4716 (s.auxDef_10157 η)) ^ s.σ.auxDef_1669 * Polynomial.C (derivative (t₀.auxDef_6200 η))) -
      Polynomial.C (Polynomial.C (t₀.aux_sym_91 η)) * t₀.aux_sym_6956 η * Polynomial.C ((D η).comp (t₀.aux_sym_4650 η)) := fun η => by
    have := (hUc η).mul_left (Polynomial.C (Polynomial.C (t₀.aux_sym_91 η)) * t₀.aux_sym_6956 η)
    convert this using 1
    ring
  let t : AuxNs1848 s V.AuxNs109 := ⟨x, y, aux_sym_10258, U, aux_sym_7085, q, aux_sym_4614,
    fun η => Polynomial.C (Polynomial.C (t₀.aux_sym_91 η)) * t₀.aux_sym_6956 η * Uc η, D, l, fun η => (D η).natDegree⟩
  have h_step_35614 : t.AuxNs5487 := ⟨h_step_20283, h_step_3386, h_step_34942, hU, hq, hl, key⟩
  have h_step_26664 : ∀ η, (auxDef_12916 V.AuxNs109).aux_sym_3472.size (t.aux_sym_9082 η) ≤ (aux_sym_1727 G)^[66] b := fun η =>
    (auxDef_12916 _).aux_sym_3472.aux_sym_351 hH
      ((auxDef_12916 _).aux_sym_3472.aux_sym_351 hH ((auxDef_12916 _).aux_decl_80.aux_sym_7420 hH ((auxDef_12916 _).aux_sym_7420 hH (aux_le_lem_10174 _)))
        (hH.up (aux_le_lem_9802 hH aux_sym_989 t₀ η) (by norm_num)))
      (hH.up (h_step_49844 η) (by norm_num))
  have hj : ∀ {n : ℕ}, n ≤ (aux_sym_1727 G)^[66] b → n ≤ aux_sym_1727^[2] G b := fun h => hG.aux_le_lem_2422 (k := 1) (by norm_num) h
  have h_step_17915 : ∀ η, (D η).natDegree ≤ (aux_sym_1727 G)^[66] b := fun η => hH.up (hDs η) (by norm_num)
  refine ⟨t, rfl, rfl, rfl, rfl, fun o => ⟨h_step_35614.map (V.aux_sym_42 o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨w o, hw0 o, fun c c' j => ?_⟩⟩, fun o => ⟨fun _ => aux_le_lem_10174 _, fun _ => aux_le_lem_10174 _,
      fun _ _ _ => aux_le_lem_10174 _, aux_le_lem_10174 _, aux_le_lem_10174 _, aux_le_lem_10174 _, aux_le_lem_10174 _,
      fun η => hj ((le_of_poly_lem_119 (auxDef_12916 V.AuxNs109) _ _).trans (h_step_26664 η)),
      fun η => hj ((le_of_poly_lem_89 (auxDef_12916 V.AuxNs109) _ _).trans ((poly_eq_lem_38 _).trans_le (h_step_17915 η))),
      fun η => hj ((le_of_poly_lem_89 (auxDef_12916 V.AuxNs109) _ _).trans
        ((poly_eq_lem_38 _).trans_le ((hln η).trans (h_step_17915 η)))),
      fun η => hj (h_step_17915 η)⟩⟩
  · exact (AuxNs1848.aux_eq_lem_865 _ _ c).trans (h_step_32086 c o)
  · exact (AuxNs4401.eq_of_ring_hom_lem_428 _ _).trans (hπ o)
  · exact funext fun i => aux_sym_1515 o i
  · have h := h_step_50749 o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.aux_sym_702, h_step_39649] at h
    rw [AuxNs1848.aux_eq_lem_6479]
    exact h
  · have h := h_step_50749 o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.aux_sym_2695.ne c' j l hl
    rw [s.σ.aux_sym_8720, h_step_16388] at h
    rw [AuxNs1848.aux_eq_lem_6479]
    exact h

end aux_sym_5167.aux_sym_3096
