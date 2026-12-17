module
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Measure.MeasureIntegralPoly7
public import Proofs.Finset.EnnrealFinsetMultisetLe
import Proofs.Measure.MeasurePolyMatrixEq23
import Proofs.Measure.MeasurePolyMatrixEq15
import Proofs.Measure.MeasurePolyMatrixEq22
import Proofs.Polynomial.PolyMatrixSubmoduleLe2
import Proofs.Matrix.MatrixSubmoduleFinsetEq4
import Proofs.Polynomial.PolyMatrixFinset9

@[expose] public section

open Polynomial Filter Topology
open scoped BigOperators
noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs4286

open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_10033.AuxNs777

section AuxNs1889

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

def detDef_15 (D : aux_sym_10033.AuxStruct29 M k) (v : Fin k) : aux_sym_10033.AuxStruct29 M 1 where
  g := fun _ => D.g v
  det := fun _ => D.det v
  aux_sym_6434 := fun a b hab => absurd (Subsingleton.elim a b) hab
  z := fun _ => D.z v
  R := fun _ => D.R v
  int := fun _ => D.int v

theorem aux_eq_lem_3597 (D : aux_sym_10033.AuxStruct29 M k) (v : Fin k) (N : ℕ) :
    (detDef_15 D v).aux_decl_973 N = (aux_sym_640 (D.z v) (D.R v)).aux_sym_254 (matrixDef_76 (D.g v) (2 * D.R v) N) := by
  rw [AuxStruct29.i_inf_eq_lem_3]
  show (⨅ _ : Fin 1, (aux_sym_640 (D.z v) (D.R v)).aux_sym_254 (matrixDef_76 (D.g v) (2 * D.R v) N)) = _
  exact iInf_const

theorem aux_le_lem_1547 (D : aux_sym_10033.AuxStruct29 M k) (v : Fin k) (N : ℕ) : D.aux_decl_973 N ≤ (detDef_15 D v).aux_decl_973 N :=
  le_iInf fun _ => iInf_le _ v

theorem aux_lem_32312 (D : aux_sym_10033.AuxStruct29 M k) {v w : Fin k} (h : w ≠ v) :
    (detDef_15 D v).aux_sym_10349 (D.g w 0 1, -D.g w 0 0) := by
  have aux_sym_8036 : D.g v 0 0 * D.g w 0 1 + D.g v 0 1 * -D.g w 0 0 ≠ 0 := by
    intro h0
    exact D.aux_sym_6434 (Ne.symm h) (by linear_combination h0)
  refine ⟨fun h0 => aux_sym_8036 ?_, fun _ => aux_sym_8036⟩
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [h1, h2]
  ring

theorem card_multiset_lem_4 (D : aux_sym_10033.AuxStruct29 M k) (v : Fin k) (r : Multiset (Fin k)) (hr : ∀ w ∈ r, w ≠ v)
    (n : ℕ) :
    ((detDef_15 D v).aux_decl_973 (n + Multiset.card r)).aux_sym_254 (polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 D r) n (n + Multiset.card r)) =
      (detDef_15 D v).aux_decl_973 n := by
  induction r using Multiset.induction_on generalizing n with
  | empty =>
    simp only [aux_sym_9833.polyMultisetProdDef_2, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero, aux_sym_7607]
    exact AuxStruct26.Sub.aux_lem_27450 _
  | cons w r ih =>
    have hw : w ≠ v := hr w (Multiset.mem_cons_self w r)
    have ih' := ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu)) n
    have aux_sym_8159 : aux_sym_9833.polyMultisetProdDef_2 D (w ::ₘ r) = polyMatrixDef_9 (D.g w) 0 * aux_sym_9833.polyMultisetProdDef_2 D r := by
      simp only [aux_sym_9833.polyMultisetProdDef_2, Multiset.map_cons, Multiset.prod_cons]
    have hmul : polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 D (w ::ₘ r)) n (n + Multiset.card r + 1) =
        auxDef_4167 (D.g w 0 0) (D.g w 0 1) (n + Multiset.card r) *
          polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 D r) n (n + Multiset.card r) := by
      rw [aux_sym_1805, eq_of_poly_lem_68 _ (by have := aux_sym_9833.poly_card_le_lem_9 D r; omega), aux_sym_8159]
      rfl
    rw [Multiset.card_cons, ← add_assoc, hmul, ← AuxStruct26.Sub.aux_eq_lem_255,
      (detDef_15 D v).aux_eq_lem_15587 (aux_lem_32312 D hw), ih']

theorem le_of_card_multiset_lem_3 (D : aux_sym_10033.AuxStruct29 M k) {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m)
    (r : Multiset (Fin k)) : aux_sym_9833.cardMultisetDef D e m N ≤ aux_sym_9833.cardMultisetDef D e (m + r) N := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons w r ih =>
    rw [Multiset.add_cons]
    exact ih.trans (aux_sym_9833.le_of_card_multiset_lem_4 D (by rw [Multiset.card_add]; omega) w)

theorem card_multiset_lem_2 (D : aux_sym_10033.AuxStruct29 M k) (e : ℕ) (a b : Multiset (Fin k)) (n : ℕ) :
    aux_sym_9833.cardMultisetDef D e (a + b) n =
      (aux_sym_9833.cardMultisetDef D e a (n + Multiset.card b)).aux_sym_254 (polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 D b) n (n + Multiset.card b)) := by
  have hP : aux_sym_9833.polyMultisetProdDef_2 D (a + b) = aux_sym_9833.polyMultisetProdDef_2 D a * aux_sym_9833.polyMultisetProdDef_2 D b := by
    simp only [aux_sym_9833.polyMultisetProdDef_2, Multiset.map_add, Multiset.prod_add]
  rw [aux_sym_9833.cardMultisetDef, aux_sym_9833.cardMultisetDef, AuxStruct26.Sub.aux_eq_lem_255,
    eq_of_poly_lem_68 _ (by have := aux_sym_9833.poly_card_le_lem_9 D b; omega), ← hP,
    show n + Multiset.card b + Multiset.card a = n + Multiset.card (a + b) by rw [Multiset.card_add]; ring]

theorem aux_eq_lem_5238 (D : aux_sym_10033.AuxStruct29 M k) {e : ℕ} (he : e ≤ 2 * D.aux_sym_5734 + 1) (N : ℕ) :
    aux_sym_9833.cardMultisetDef D e (aux_sym_9833.finsetMultisetDef D) N = D.aux_sym_10797 e N := by
  have hcard : Multiset.card (aux_sym_9833.finsetMultisetDef D) = 2 * D.aux_sym_5734 := by
    rw [aux_sym_9833.finsetMultisetDef, Multiset.card_bind, aux_sym_10033.AuxStruct29.aux_sym_5734, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have aux_sym_8200 : aux_sym_9833.polyMultisetProdDef_2 D (aux_sym_9833.finsetMultisetDef D) = D.aux_sym_6066 := by
    simp [aux_sym_9833.polyMultisetProdDef_2, aux_sym_9833.finsetMultisetDef, Multiset.map_bind, Multiset.prod_bind, aux_sym_10033.AuxStruct29.aux_sym_6066,
      Finset.prod_eq_multiset_prod]
  simp only [aux_sym_9833.cardMultisetDef, aux_sym_8200, aux_sym_10033.AuxStruct29.aux_sym_10797, min_eq_left he]
  rw [hcard]

theorem ne_zero_of_multiset_lem (D : aux_sym_10033.AuxStruct29 M k) (r : Multiset (Fin k)) : aux_sym_9833.polyMultisetProdDef_2 D r ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.1 h0
  apply AuxNs784.aux_lem_26783 D w
  have h1 := congrArg (fun f => f.coeff 1) hw
  have h2 := congrArg (fun f => f.coeff 0) hw
  simp [polyMatrixDef_9] at h1 h2
  simp [h1, h2]

theorem card_multiset_eq_lem (D : aux_sym_10033.AuxStruct29 M k) (r : Multiset (Fin k)) {n : ℕ} (A : M.Sub (Fin n)) :
    aux_sym_3844.aux_sym_6360 (A.map (polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 D r) n (n + Multiset.card r))) = aux_sym_3844.aux_sym_6360 A := by
  rw [aux_sym_3844.eq_of_matrix_lem_354 (polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 D r) n (n + Multiset.card r)) A,
    eq_of_poly_lem_5 (ne_zero_of_multiset_lem D r) n _ (aux_sym_9833.poly_card_le_lem_9 D r), inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398,
    add_zero]

variable [Infinite K]

theorem of_multiset_lem_2 (D : aux_sym_10033.AuxStruct29 M k) {e : ℕ} (he : e ≤ 2 * D.aux_sym_5734) {m : Multiset (Fin k)}
    (hm : m ≤ aux_sym_9833.finsetMultisetDef D) {p : K × K} (hp : D.aux_sym_10349 p) {N : ℕ} (hN : e ≤ N) :
    (aux_sym_9833.cardMultisetDef D e m N).map (aux_sym_8762 p N) = (D.aux_decl_973 e).map (aux_sym_8762 p e) := by
  refine le_antisymm ?_ ?_
  · have h1 : aux_sym_9833.cardMultisetDef D e m N ≤ D.aux_sym_10797 e N := by
      have := le_of_card_multiset_lem_3 D (e := e) (N := N) (m := m) (by omega) (aux_sym_9833.finsetMultisetDef D - m)
      rwa [add_tsub_cancel_of_le hm, aux_eq_lem_5238 D (by omega)] at this
    refine (AuxStruct26.Sub.aux_lem_91 _ h1).trans ?_
    rw [← D.aux_eq_lem_3714 e hp]
    exact le_iSup (fun e' => ((D.aux_sym_7152 e).b e').map (aux_sym_8762 p e')) N
  · obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
      by_cases h1 : p.1 = 0
      · refine ⟨0, 1, ?_⟩
        have h2 : p.2 ≠ 0 := fun h2 => hp.1 (Prod.ext h1 h2)
        simpa using h2
      · exact ⟨1, 0, by simpa using h1⟩
    induction N, hN using Nat.le_induction with
    | base =>
      have h0 := le_of_card_multiset_lem_3 D (e := e) (N := e) (m := 0) (by simp) m
      rw [zero_add, aux_sym_9833.aux_eq_lem_14909] at h0
      exact AuxStruct26.Sub.aux_lem_91 _ h0
    | succ j hj ih =>
      refine ih.trans ?_
      rw [← AuxStruct26.Sub.eq_of_matrix_lem_555 (isUnit_iff_ne_zero.2 hαβ), ← AuxNs1519.aux_lem_30142, ← AuxStruct26.Sub.aux_eq_lem_195]
      exact AuxStruct26.Sub.aux_lem_91 _ (aux_sym_9833.le_of_card_multiset_lem_5 D (by omega) α β)

theorem eq_of_multiset_lem_13 (D : aux_sym_10033.AuxStruct29 M k) {e : ℕ} (he : e ≤ 2 * D.aux_sym_5734) {m : Multiset (Fin k)}
    (hm : m ≤ aux_sym_9833.finsetMultisetDef D) {N : ℕ} (hN : e ≤ N) :
    aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef D e m (N + 1)) = aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef D e m N) + D.aux_sym_7793 e := by
  obtain ⟨p, hp⟩ := AuxNs784.aux_lem_23348 D
  have hq : D.aux_sym_10349 (-p.1, -p.2) := by
    refine ⟨fun h => hp.1 ?_, fun w h => hp.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      exact Prod.ext h1 h2
    · simp only [aux_sym_10033.AuxStruct29.aux_sym_378] at h ⊢
      linear_combination -h
  have hC : (aux_sym_9833.cardMultisetDef D e m (N + 1)).aux_sym_254 (auxDef_4167 p.2 (-p.1) N) = aux_sym_9833.cardMultisetDef D e m N :=
    aux_sym_9833.eq_of_card_multiset_lem D (α := p.2) (β := -p.1) hq (by omega)
  have aux_sym_8036 : (p.2, -p.1) ≠ (0 : K × K) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    exact hp.1 (Prod.ext h2 h1)
  have aux_sym_5181 : aux_sym_9833.cardMultisetDef D e m (N + 1) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_8762 p (N + 1)) ⊥ =
      (aux_sym_9833.cardMultisetDef D e m N).map (auxDef_4167 p.2 (-p.1) N) := by
    rw [aux_eq_lem_10214 hp.1 N, inf_comm, ← AuxStruct26.Sub.aux_eq_lem_36, hC]
  have hinj : aux_sym_3844.aux_sym_6360 ((aux_sym_9833.cardMultisetDef D e m N).map (auxDef_4167 p.2 (-p.1) N)) = aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef D e m N) := by
    rw [aux_sym_3844.eq_of_matrix_lem_354 (auxDef_4167 p.2 (-p.1) N) (aux_sym_9833.cardMultisetDef D e m N), AuxNs1519.aux_eq_lem_16261 aux_sym_8036 N,
      inf_bot_eq, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]
  rw [aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_8762 p (N + 1)) (aux_sym_9833.cardMultisetDef D e m (N + 1)), aux_sym_5181, hinj,
    of_multiset_lem_2 D he hm hp (by omega), D.aux_eq_lem_6395 hp e]
  ring

theorem eq_of_multiset_lem_10 (D : aux_sym_10033.AuxStruct29 M k) {e : ℕ} (he : e ≤ 2 * D.aux_sym_5734) {m : Multiset (Fin k)}
    (hm : m ≤ aux_sym_9833.finsetMultisetDef D) {N : ℕ} (hN : e ≤ N) :
    aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef D e m N) = aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef D e m e) + (N - e : ℕ) * D.aux_sym_7793 e := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [eq_of_multiset_lem_13 D he hm hj, ih, show j + 1 - e = (j - e) + 1 by omega]
    push_cast
    ring

end AuxNs1889

open aux_sym_4249.aux_sym_279

theorem multiset_le_lem {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.aux_sym_5734) (v : Fin k)
    (m : Multiset (Fin k)) (hm : m + Multiset.replicate (2 * E.R v) v ≤ aux_sym_9833.finsetMultisetDef E.toAuxStruct29) :
    (E.R v : ℝ) * (E.aux_sym_7152 e).aux_sym_332 - (E.aux_sym_7152 e).matrixDef_241 (E.g v) (E.z v) (E.R v) ≤
      aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e (m + Multiset.replicate (2 * E.R v) v) e) -
        aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m e) := by
  classical
  set m' := m + Multiset.replicate (2 * E.R v) v with hm'
  set aux_sym_5108 := aux_sym_9833.finsetMultisetDef E.toAuxStruct29 - m' with h_step_12352
  have hsum : m' + aux_sym_5108 = aux_sym_9833.finsetMultisetDef E.toAuxStruct29 := add_tsub_cancel_of_le hm
  have hmn : m ≤ aux_sym_9833.finsetMultisetDef E.toAuxStruct29 := le_trans (Multiset.le_add_right m _) hm
  have h_step_45713 : Multiset.count v (aux_sym_9833.finsetMultisetDef E.toAuxStruct29) = 2 * E.R v := by
    rw [aux_sym_9833.finsetMultisetDef, Multiset.count_bind]
    show ∑ w, Multiset.count v (Multiset.replicate (2 * E.R w) w) = _
    simp [Multiset.count_replicate]
  have h_step_49739 : Multiset.count v m' = Multiset.count v m + 2 * E.R v := by
    rw [hm', Multiset.count_add, Multiset.count_replicate_self]
  have hcle := Multiset.count_le_of_le v hm
  have hvm : ∀ w ∈ m, w ≠ v := by
    rintro w hw rfl
    have := Multiset.count_pos.2 hw
    omega
  have h_step_714 : ∀ w ∈ aux_sym_5108, w ≠ v := by
    rintro w hw rfl
    have h1 := Multiset.count_pos.2 hw
    rw [h_step_12352, Multiset.count_sub] at h1
    omega
  have hconst : ∀ N, e ≤ N → aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m' N) - aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m N) =
      aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m' e) - aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m e) := by
    intro N hN
    rw [eq_of_multiset_lem_10 E.toAuxStruct29 he hm hN, eq_of_multiset_lem_10 E.toAuxStruct29 he hmn hN]
    ring
  have hB : ∀ n, e ≤ n + Multiset.card aux_sym_5108 →
      aux_sym_3844.aux_sym_6360 ((E.aux_sym_7152 e).b n) - aux_sym_3844.aux_sym_6360 ((E.aux_sym_7152 e).b n ⊓
          (aux_sym_640 (E.z v) (E.R v)).aux_sym_254 (matrixDef_76 (E.g v) (2 * E.R v) n)) ≤
        aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m' e) - aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m e) := by
    intro n hn
    change aux_sym_3844.aux_sym_6360 (E.aux_sym_10797 e n) - aux_sym_3844.aux_sym_6360 (E.aux_sym_10797 e n ⊓
      (aux_sym_640 (E.z v) (E.R v)).aux_sym_254 (matrixDef_76 (E.g v) (2 * E.R v) n)) ≤ _
    have hF : aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m (n + Multiset.card aux_sym_5108) ≤
        (aux_sym_640 (E.z v) (E.R v)).aux_sym_254 (matrixDef_76 (E.g v) (2 * E.R v) (n + Multiset.card aux_sym_5108)) := by
      calc aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m (n + Multiset.card aux_sym_5108)
          ≤ ((detDef_15 E.toAuxStruct29 v).aux_decl_973 (n + Multiset.card aux_sym_5108 + Multiset.card m)).aux_sym_254
              (polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 E.toAuxStruct29 m) (n + Multiset.card aux_sym_5108)
                (n + Multiset.card aux_sym_5108 + Multiset.card m)) :=
            AuxStruct26.Sub.aux_lem_427 _ ((E.aux_le_lem_6530 (by omega)).trans (aux_le_lem_1547 E.toAuxStruct29 v _))
        _ = _ := by rw [card_multiset_lem_4 E.toAuxStruct29 v m hvm, aux_eq_lem_3597]
    have h_step_36822 : aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m (n + Multiset.card aux_sym_5108) ≤
        aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m' (n + Multiset.card aux_sym_5108) := le_of_card_multiset_lem_3 E.toAuxStruct29 (by omega) _
    have hH : E.aux_sym_10797 e n = (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m' (n + Multiset.card aux_sym_5108)).aux_sym_254
        (polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 E.toAuxStruct29 aux_sym_5108) n (n + Multiset.card aux_sym_5108)) := by
      rw [← aux_eq_lem_5238 E.toAuxStruct29 (by omega) n, ← hsum, card_multiset_lem_2]
    have hY : (E.aux_sym_10797 e n).map (polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 E.toAuxStruct29 aux_sym_5108) n (n + Multiset.card aux_sym_5108)) ≤
        aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m' (n + Multiset.card aux_sym_5108) := by
      rw [hH]
      exact AuxStruct26.Sub.le_of_matrix_lem_3 _ _
    have h_step_16762 : (E.aux_sym_10797 e n).map (polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 E.toAuxStruct29 aux_sym_5108) n (n + Multiset.card aux_sym_5108)) ⊓
          (aux_sym_640 (E.z v) (E.R v)).aux_sym_254 (matrixDef_76 (E.g v) (2 * E.R v) (n + Multiset.card aux_sym_5108)) =
        (E.aux_sym_10797 e n ⊓ (aux_sym_640 (E.z v) (E.R v)).aux_sym_254 (matrixDef_76 (E.g v) (2 * E.R v) n)).map
          (polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 E.toAuxStruct29 aux_sym_5108) n (n + Multiset.card aux_sym_5108)) := by
      rw [← AuxStruct26.Sub.eq_of_matrix_lem_378, ← aux_eq_lem_3597, ← aux_eq_lem_3597, card_multiset_lem_4 E.toAuxStruct29 v aux_sym_5108 h_step_714 n]
    have h_step_1591 := aux_sym_3844.aux_eq_lem_14465 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m' (n + Multiset.card aux_sym_5108))
      ((aux_sym_640 (E.z v) (E.R v)).aux_sym_254 (matrixDef_76 (E.g v) (2 * E.R v) (n + Multiset.card aux_sym_5108)))
    have h_step_54232 := aux_sym_3844.aux_eq_lem_14465
      ((E.aux_sym_10797 e n).map (polyMatrixCoeffDef_3 (aux_sym_9833.polyMultisetProdDef_2 E.toAuxStruct29 aux_sym_5108) n (n + Multiset.card aux_sym_5108)))
      ((aux_sym_640 (E.z v) (E.R v)).aux_sym_254 (matrixDef_76 (E.g v) (2 * E.R v) (n + Multiset.card aux_sym_5108)))
    have hsup := aux_sym_3844.aux_sym_4351.monotone (sup_le_sup_right hY
      ((aux_sym_640 (E.z v) (E.R v)).aux_sym_254 (matrixDef_76 (E.g v) (2 * E.R v) (n + Multiset.card aux_sym_5108))))
    have hinf := aux_sym_3844.aux_sym_4351.monotone (le_inf h_step_36822 hF)
    rw [h_step_16762, card_multiset_eq_lem, card_multiset_eq_lem] at h_step_54232
    have hc := hconst (n + Multiset.card aux_sym_5108) (by omega)
    linarith
  have hg : (E.g v).det ≠ 0 := E.det v
  have hap : Pairwise fun a b : Fin 1 => E.g v 0 0 * E.g v 0 1 ≠ E.g v 0 1 * E.g v 0 0 :=
    fun a b hab => absurd (Subsingleton.elim a b) hab
  have T1 := (E.aux_sym_7152 e).tendsto_nhds_lem_122 (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => aux_sym_640 (E.z v) (E.R v))
  have aux_sym_1183 := (E.aux_sym_7152 e).tendsto_nhds_lem_122 (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => (⊤ : A.M.Sub (Fin (2 * E.R v))))
  rw [Fin.sum_univ_one] at T1 aux_sym_1183
  simp only [Fin.sum_univ_one, iInf_const, AuxStruct26.Sub.eq_of_matrix_lem_10, inf_top_eq] at T1 aux_sym_1183
  have hlim := le_of_tendsto (aux_sym_1183.sub T1) (eventually_atTop.2 ⟨e, fun n hn => by
    have := hB (n + 2 * E.R v) (by omega)
    show aux_sym_3844.aux_sym_6360 ((E.aux_sym_7152 e).b (n + 2 * E.R v)) - aux_sym_3844.aux_sym_6360 ((E.aux_sym_7152 e).b n) -
      (aux_sym_3844.aux_sym_6360 ((E.aux_sym_7152 e).b (n + 2 * E.R v) ⊓
        (aux_sym_640 (E.z v) (E.R v)).aux_sym_254 (matrixDef_76 (E.g v) (2 * E.R v) (n + 2 * E.R v))) -
          aux_sym_3844.aux_sym_6360 ((E.aux_sym_7152 e).b n)) ≤
        aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m' e) - aux_sym_3844.aux_sym_6360 (aux_sym_9833.cardMultisetDef E.toAuxStruct29 e m e)
    linarith⟩)
  have aux_sym_5952 := (E.aux_sym_7152 e).aux_eq_lem_8157 hg (2 * E.R v)
  unfold AuxNs4727.matrixDef_241
  push_cast at aux_sym_5952
  linarith

end aux_sym_10207.aux_sym_4778.AuxNs4286

