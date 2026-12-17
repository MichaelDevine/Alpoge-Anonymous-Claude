module
public import Proofs.NumberField.NumberFieldPoly5
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Polynomial.PolyTraceRingHom4
public import Proofs.Computability.ComputableLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe37
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe25
public import Proofs.NumberField.NumberFieldPolyRingHomNeZero2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ} {Ω : Type}

private theorem aux_le_lem_6686 (hG : aux_sym_8606 G) {x k : ℕ} (hk : k ≤ 5) (hx : x ≤ aux_sym_1727^[k] G ((aux_sym_1727^[5] G)^[1] b)) :
    x ≤ aux_sym_1727^[6] G b :=
  hG.aux_le_lem_2422 (by norm_num) (hG.aux_le_lem_10429 hk hx)

private theorem le_of_poly_lem_129 {R : Type} [CommRing R] (ν : AuxStruct2 R) (hG : aux_sym_8606 G) {k : ℕ} (hk : k ≤ 5) {q : R[X]}
    (hq : ν.aux_decl_80.size q ≤ aux_sym_1727^[k] G ((aux_sym_1727^[5] G)^[1] b)) : ∀ z ∈ coeffDef_19 q, ν.size z ≤ aux_sym_1727^[6] G b := by
  rintro _ ⟨i, rfl⟩
  exact hG.aux_le_lem_2422 (by norm_num) (ν.aux_le_lem_10105 (hG.aux_sym_9103 5) (hG.aux_le_lem_10429 hk hq) i)

private theorem le_of_poly_lem_60 {R : Type} [CommRing R] (ν : AuxStruct2 R) (hG : aux_sym_8606 G) {k : ℕ} (hk : k ≤ 5)
    {q : R[X][Y]} (hq : ν.aux_sym_3472.size q ≤ aux_sym_1727^[k] G ((aux_sym_1727^[5] G)^[1] b)) :
    ∀ z ∈ polyCoeffDef_23 q, ν.size z ≤ aux_sym_1727^[6] G b := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hG.aux_le_lem_2422 (by norm_num)
    (ν.aux_le_lem_10105 (hG.aux_sym_9103 5) (ν.aux_decl_80.aux_le_lem_10105 (hG.aux_sym_9103 5) (hG.aux_le_lem_10429 hk hq) j) i)

theorem AuxNs1083.AuxNs5898.aux_lem_28477 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (hd : d ≤ b)
    {V : AuxNs1083 hT s d Ω} (hV : V.AuxNs5898 b) {t : AuxNs1848 s V.AuxNs109}
    (ht : ∀ o, (V.C o).AuxNs1843 (V.f o) (t.ringHomDef_94 (V.aux_sym_42 o)))
    (hU : ∀ o, (auxDef_6454 (V.X o).F (V.J o)).size (V.aux_sym_42 o t.U) ≤ b) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : AuxNs484 V.AuxNs109, ∀ o, (P.ringHomDef_94 (V.aux_sym_42 o)).AuxNs5487 (t.ringHomDef_94 (V.aux_sym_42 o)) A B s.auxDef_6500 ∧
      (∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.aux_sym_42 o t.U) ≤ 1 →
        ∀ z ∈ (P.ringHomDef_94 (V.aux_sym_42 o)).aux_sym_69 (t.ringHomDef_94 (V.aux_sym_42 o)) A s.auxDef_6500, FinitePlace.mk l z ≤ 1) ∧
      (P.ringHomDef_94 (V.aux_sym_42 o)).AuxNs5898 (auxDef_12916 _) (aux_sym_1727^[6] G b) ∧
      ∀ z ∈ (P.ringHomDef_94 (V.aux_sym_42 o)).aux_sym_69 (t.ringHomDef_94 (V.aux_sym_42 o)) A s.auxDef_6500,
        (auxDef_6454 (V.X o).F (V.J o)).size z ≤ aux_sym_1727^[6] G b := by
  have key : ∀ o, AuxNs5820 (s.σ.auxDef_1669 * s.σ.auxDef_1669) ((V.C o).aux_sym_8730 A B) ∧
      IsCoprime ((V.C o).aux_sym_8730 A B) ((V.C o).aux_sym_8326 A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).aux_lem_14495 (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).aux_sym_354), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.aux_exists_lem_190 A B (fun o => (key o).1) (fun o => (key o).2)
  obtain ⟨w, hw, h_step_40688⟩ := AuxNs2579.poly_le_of_number_field_lem P.n fun o => (hP o).nonzero.aux_sym_356
  let P' : AuxNs484 V.AuxNs109 := { P with fld_1584 := w, fld_462 := P.n.natDegree }
  have hcan : ∀ o, (V.C o).AuxNs3973 A B (P'.ringHomDef_94 (V.aux_sym_42 o)) := fun o =>
    ⟨(hP o).num, (hP o).den, (hP o).n_eq, hw.map _, (hP o).polar, (hP o).eqn, (hP o).lcInv, (hP o).wronskian,
      (hP o).degree_lt, (hP o).aux_sym_1393⟩
  have hb : b ≤ (aux_sym_1727^[5] G)^[1] b := (hG.aux_sym_9103 5).aux_sym_582 1 b
  have hs' : s.AuxNs5898 ((aux_sym_1727^[5] G)^[1] b) := hs.mono hb
  have h_step_41736 : ∀ o, (V.C o).AuxNs193 (V.J o) ((aux_sym_1727^[5] G)^[1] b) := fun o => by
    rw [Function.iterate_one]
    exact AuxStruct320.AuxNs5898.aux_lem_377 hG hs hd hV.aux_sym_3527 o
  have hn : ∀ o, (auxDef_6454 (V.X o).F (V.J o)).aux_decl_80.size (P'.ringHomDef_94 (V.aux_sym_42 o)).n ≤ aux_sym_1727^[6] G b := fun o =>
    aux_le_lem_6686 hG (k := 1) (by norm_num) (AuxNs3311.AuxNs193.aux_le_lem_356 hG hs' (h_step_41736 o) (hcan o))
  have hnd : P.n.natDegree ≤ aux_sym_1727^[6] G b := AuxNs2579.ring_hom_lem_12.poly_le_lem_3 fun o =>
    ((auxDef_6454 (V.X o).F (V.J o)).poly_le_lem_43 _).trans (hn o)
  refine ⟨P', fun o => ⟨AuxNs3311.AuxNs3973.aux_sym_4513 (hcan o) (ht o) (key o).1, fun l hl hp hU' z hz => ?_,
    ?_, fun z hz => ?_⟩⟩
  · have hf : ∀ i, V.f o i ∈ (V.X o).aux_decl_422 l hl i.1.1 := fun i => by
      rw [← (V.C o).aux_eq_lem_15319 (V.admissible o) hl hT]
      exact AuxNs6782.aux_iff_lem_59.1 ((V.reduced o i.1).mem i.2) l
    have hc : (V.C o).AuxNs3973 ((V.C o).pair l).1 ((V.C o).pair l).2 (P'.ringHomDef_94 (V.aux_sym_42 o)) := by
      rw [hp]
      exact hcan o
    have hle := AuxNs3311.AuxNs3973.aux_lem_507 (V.admissible o) hl hc (ht o) hf hU'
    rw [hp] at hle
    exact hle z hz
  · set ν := auxDef_6454 (V.X o).F (V.J o)
    refine ⟨(le_of_poly_lem_85 ν _).trans
        (aux_le_lem_6686 hG (by norm_num) (AuxNs3311.AuxNs193.aux_le_lem_1043 hG (h_step_41736 o) (hcan o))),
      (le_of_poly_lem_85 ν _).trans
        (aux_le_lem_6686 hG (by norm_num) (AuxNs3311.AuxNs193.aux_le_lem_7298 hG (h_step_41736 o) (hcan o))),
      (le_of_poly_lem_85 ν _).trans
        (aux_le_lem_6686 hG (by norm_num) (AuxNs3311.AuxNs193.aux_le_lem_2678 hG hs' (h_step_41736 o) (hcan o))),
      (le_of_poly_lem_85 ν _).trans
        (aux_le_lem_6686 hG (by norm_num) (AuxNs3311.AuxNs193.aux_le_lem_6264 hG hs' (h_step_41736 o) (hcan o))),
      (le_of_poly_lem_97 ν _).trans (hn o), ?_, hnd,
      (le_of_poly_lem_97 ν _).trans
        (aux_le_lem_6686 hG (by norm_num) (AuxNs3311.AuxNs193.le_of_poly_lem_134 hG hs' (h_step_41736 o) (hcan o) (key o).1.aux_decl_332)),
      (le_of_poly_lem_85 ν _).trans
        (aux_le_lem_6686 hG (by norm_num) (AuxNs3311.AuxNs193.aux_le_lem_6422 hG hs' (h_step_41736 o) (hcan o))),
      aux_le_lem_10174 _⟩
    rw [poly_eq_lem_38]
    exact natDegree_map_le.trans (h_step_40688.trans hnd)
  · set ν := auxDef_6454 (V.X o).F (V.J o)
    simp only [AuxNs484.aux_sym_69, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
    rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
    · exact hG.aux_le_lem_1728 6 (hU o)
    · rw [(ht o).aux_sym_4716 A] at hz
      exact le_of_poly_lem_60 ν hG (k := 0) (by norm_num) (hG.aux_le_lem_1728 0 ((h_step_41736 o).aux_sym_4716 A)) z hz
    · exact le_of_poly_lem_60 ν hG (by norm_num) (AuxNs3311.AuxNs193.aux_le_lem_1043 hG (h_step_41736 o) (hcan o)) z hz
    · exact le_of_poly_lem_60 ν hG (by norm_num) (AuxNs3311.AuxNs193.aux_le_lem_7298 hG (h_step_41736 o) (hcan o)) z hz
    · exact le_of_poly_lem_60 ν hG (by norm_num)
        (AuxNs3311.AuxNs193.aux_le_lem_2678 hG hs' (h_step_41736 o) (hcan o)) z hz
    · exact le_of_poly_lem_60 ν hG (by norm_num)
        (AuxNs3311.AuxNs193.aux_le_lem_6264 hG hs' (h_step_41736 o) (hcan o)) z hz
    · exact le_of_poly_lem_129 ν hG (k := 1) (by norm_num) (AuxNs3311.AuxNs193.aux_le_lem_356 hG hs' (h_step_41736 o) (hcan o)) z hz
    · exact le_of_poly_lem_129 ν hG (by norm_num)
        (AuxNs3311.AuxNs193.le_of_poly_lem_134 hG hs' (h_step_41736 o) (hcan o) (key o).1.aux_decl_332) z hz
    · exact le_of_poly_lem_129 ν hG (by norm_num)
        (AuxNs3311.AuxNs193.aux_le_lem_3355 hG hs' (h_step_41736 o) (hcan o)) z hz
    · exact le_of_poly_lem_60 ν hG (by norm_num) (AuxNs3311.AuxNs193.aux_le_lem_10501 hG hs' (h_step_41736 o) (ht o)
        (fun a => (hV.basis o a).mono hb) A i) z hz

end aux_sym_5167.aux_sym_3096
