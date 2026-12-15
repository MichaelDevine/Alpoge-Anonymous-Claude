import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceEq

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting Encodable PolynomialRingsComputabilityNs

namespace PolynomialRingsNs2246

variable {α β : Type} [Primcodable α] [Primcodable β]

def bound (c : SearchProcedure) : ℕ := (c.map fun m => m.2.sum).sum + 1

def polynomialRingsDef_1126 (L : List ℕ) : SearchProcedure := (false, [0]) :: L.map fun e => (true, [2 * e + 1])

def artinGaloisDef_976 (L : List ℕ) : SearchProcedure := [(false, [0]), (true, L.map fun e => 2 * e + 1)]

def absDef_100 (m : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap fun i => (List.range m).map fun j => (i, j)

theorem polynomial_rings_le_lem_562 (c : SearchProcedure) (m : Bool × List ℕ) (hm : m ∈ c) (i : ℕ) (hi : i ∈ m.2) : i < bound c := by
  have h1 : i ≤ m.2.sum := List.le_sum_of_mem hi
  have h2 : m.2.sum ≤ (c.map fun m => m.2.sum).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
  unfold bound
  omega

theorem combinatorics_graph_eq_lem_1748 (c : SearchProcedure) {y y' : ℕ → ℂ} (h : ∀ m ∈ c, ∀ i ∈ m.2, y i = y' i) : c.val y = c.val y' := by
  unfold SearchProcedure.val
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.map_congr_left (h m hm)]

theorem polynomial_rings_prop_lem_1898 {S : Type} [CommRing S] (g : ℕ → S) (c : SearchProcedure) :
    aeval (R := ℤ) g (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val g := by
  have h := convex_measure_eq_lem_6240 (R := MvPolynomial ℕ ℤ) (S := S) (aeval (R := ℤ) g).toRingHom c X
  simpa [Function.comp_def] using h

theorem polynomial_rings_prop_lem_170 (c : SearchProcedure) (z : ℕ → ℂ) :
    aeval (R := ℤ) z (aeval (R := ℤ) (fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)) (c.val X)) =
      c.val fun i => z (2 * i + 1) := by
  have h1 := convex_measure_eq_lem_6240 (R := MvPolynomial ℕ ℤ) (S := MvPolynomial ℕ ℤ)
    (aeval (R := ℤ) fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)).toRingHom c X
  have h2 := convex_measure_eq_lem_6240 (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) z).toRingHom c fun i => X (2 * i + 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def, aeval_X] at h1 h2
  rw [h1]
  exact h2

theorem polynomial_rings_eq_lem_400 (L : List ℕ) (z : ℕ → ℂ) :
    (polynomialRingsDef_1126 L).val z = z 0 - (L.map fun e => z (2 * e + 1)).sum := by
  induction L with
  | nil => simp [polynomialRingsDef_1126, SearchProcedure.val]
  | cons e L ih =>
    simp only [polynomialRingsDef_1126, SearchProcedure.val, List.map_cons, List.map_nil, List.sum_cons, List.prod_cons, List.prod_nil,
      Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, neg_mul] at ih ⊢
    linear_combination ih

theorem polynomial_rings_eq_lem_5332 (L : List ℕ) (z : ℕ → ℂ) :
    (artinGaloisDef_976 L).val z = z 0 - (L.map fun e => z (2 * e + 1)).prod := by
  simp [artinGaloisDef_976, SearchProcedure.val, List.map_map, Function.comp_def, sub_eq_add_neg]

theorem eval_det (m : ℕ) (z : ℕ → ℂ) :
    aeval z (Matrix.of fun i j : Fin m => (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det =
      (Matrix.of fun i j : Fin m => z (2 * encode ((i : ℕ), (j : ℕ)) + 1)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp

theorem witt_subspace_iff_lem_66 {m i j : ℕ} (hi : i < m) (hj : j < m) : (i, j) ∈ absDef_100 m :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

theorem polynomial_rings_lt_lem_264 (l : List ℕ) (g : ℕ → ℂ) (k : ℕ) :
    (l.map g).getD k 0 = if k < l.length then g (l.getD k 0) else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

section Computability

theorem computable_eq_lem_1238 {c : α → SearchProcedure} (hc : Computable c) : Computable fun a => bound (c a) := by
  unfold bound
  exact Computable.succ.comp (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map hc (h := fun _ m => m.2.sum)
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (Computable.snd.comp Computable.snd))))

theorem computable_eq_lem_1228 {l : α → List β} (hl : Computable l) :
    Computable fun a => polynomialRingsDef_1126 ((l a).map encode) := by
  unfold polynomialRingsDef_1126
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
    (h := fun _ e => (true, [2 * e + 1]))
    ((Computable.const true).pair (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (Computable.const []) (by fun_prop)))) (Computable.const _)

theorem computable_eq_lem_1006 {l : α → List β} (hl : Computable l) :
    Computable fun a => artinGaloisDef_976 ((l a).map encode) := by
  unfold artinGaloisDef_976
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (Computable.const []) ((Computable.const true).pair
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => 2 * e + 1) (by fun_prop)))) (Computable.const _)

theorem computable_eq_lem_466 {n : α → ℕ} (hn : Computable n) : Computable fun a => absDef_100 (n a) := by
  unfold absDef_100
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_28 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 hn) (h := fun a i => (List.range (n a)).map fun j => (i, j))
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 (hn.comp Computable.fst)) (h := fun p j => (p.2, j))
      ((Computable.snd.comp Computable.fst).pair Computable.snd))

end Computability

end PolynomialRingsNs2246

end Arithmetic2.SearchHeights
