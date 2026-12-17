module

public import Proofs.Measure.MeasureZmodPrime113
public import Proofs.Measure.MeasurePrimeFilterEq11

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_6479
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

theorem card_eq_lem_126 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (by rw [ZMod.card])
theorem aux_le_lem_5593 : (2 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).two_le
theorem ne_of_zmod_lem_6 (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have := (Fact.out : p.Prime).two_le
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ, card_eq_lem_126]; omega) :
      ({s, t} : Finset _).card < Finset.univ.card)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩
theorem aux_lem_12694 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, hst, -⟩ := ne_of_zmod_lem_6 s s
  obtain ⟨u, aux_sym_10045, htu⟩ := ne_of_zmod_lem_6 s t
  exact ⟨t, u, hst, aux_sym_10045, htu⟩
theorem sum_eq_lem_539 (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  simp [card_eq_lem_126]

variable {X Y Z L : AuxNs112 a}

theorem aux_eq_lem_15095 (X Y : AuxNs112 a) : aux_sym_1324 X Y = aux_sym_1324 Y X := aux_sym_876 _ _
theorem eq_of_nnreal_lem_351 (s t : ℝ≥0) (X Y : AuxNs112 a) :
    aux_sym_1324 (s • X) (t • Y) = s * t * aux_sym_1324 X Y := aux_sym_3973 s t (X.f 0) (Y.f 0)
theorem eq_of_nnreal_lem_153 (s : ℝ≥0) (X Y : AuxNs112 a) : aux_sym_1324 (s • X) Y = s * aux_sym_1324 X Y :=
  aux_sym_1725 s (X.f 0) (Y.f 0)
theorem eq_of_nnreal_lem_357 (t : ℝ≥0) (X Y : AuxNs112 a) : aux_sym_1324 X (t • Y) = t * aux_sym_1324 X Y :=
  eq_of_nnreal_lem_359 t (X.f 0) (Y.f 0)
theorem aux_lem_31733 (X : AuxNs112 a) : aux_sym_1324 X X = aux_sym_2804 (X.f 0) ^ 2 := aux_sym_2604 _
theorem aux_eq_lem_4898 (h : AuxNs415 X Y) (s) : aux_sym_6129 (X.aux_sym_9018 s) (Y.aux_sym_9018 s) = aux_sym_1324 X Y / 2 := by
  classical
  rw [h.aux_eq_lem_5563, if_pos rfl]
theorem aux_eq_lem_16243 (h : AuxNs415 X Y) {s t} (hst : s ≠ t) :
    aux_sym_6129 (X.aux_sym_9018 s) (Y.aux_sym_9018 t) = -aux_sym_1324 X Y / 2 := by
  classical
  rw [h.aux_eq_lem_5563, if_neg hst]
theorem aux_eq_lem_3986 (X : AuxNs112 a) (s) : aux_sym_2804 (X.aux_sym_9018 s) ^ 2 = aux_sym_1324 X X / 2 := by
  rw [← aux_sym_2604]
  exact aux_eq_lem_4898 X.aux_sym_9629 s
theorem aux_lem_21263 (h : AuxNs415 X Y) {s t} (hst : s ≠ t) : aux_sym_5591 (Y.aux_sym_9018 s) (Y.aux_sym_9018 t) (X.aux_sym_9018 s) := by
  rw [aux_sym_5591, aux_eq_lem_4898 h, aux_eq_lem_16243 h hst]
  ring
theorem dist_eq_lem_58 (h : AuxNs415 X Y) (s) :
    dist (X.aux_sym_9018 s) (Y.aux_sym_9018 s) ^ 2 = (aux_sym_1324 X X + aux_sym_1324 Y Y - 2 * aux_sym_1324 X Y) / 2 := by
  rw [dist_lem, aux_eq_lem_3986, aux_eq_lem_3986, aux_eq_lem_4898 h]
  ring
theorem dist_eq_lem_80 (h : AuxNs415 X Y) (s t) :
    dist (X.aux_sym_9018 s) (Y.aux_sym_9018 s) = dist (X.aux_sym_9018 t) (Y.aux_sym_9018 t) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_eq_lem_58 h, dist_eq_lem_58 h])

variable [Algebra (ZMod p) K]

def aux_sym_5829 (X : AuxNs112 a) (v : OnePoint K) : M.F := X.aux_sym_9018 (Function.invFun (aux_sym_138 p) v)

theorem aux_eq_lem_8440 (X : AuxNs112 a) (s) : aux_sym_5829 X (aux_sym_138 p s) = X.aux_sym_9018 s := by
  rw [aux_sym_5829, Function.leftInverse_invFun (aux_sym_138 p).injective]
variable [Infinite K] [CharP K p] [PerfectRing K p]

def aux_sym_5632 (X : AuxNs112 a) : aux_sym_3096 p M := aux_sym_48 p (Finset.univ.map (aux_sym_138 p)) (aux_sym_5829 X)

def aux_sym_377 (X : AuxNs112 a) (η : aux_sym_3096 p M) : ℝ := AuxNs4528.AuxNs6552 (Finset.univ.map (aux_sym_138 p)) (aux_sym_5829 X) η

theorem aux_lem_15331 (X : AuxNs112 a) (η : aux_sym_3096 p M) :
    aux_sym_377 X η = ∑ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (X.aux_sym_9018 s) η - η.aux_sym_92 := by
  rw [aux_sym_377, AuxNs4528.AuxNs6552, Finset.sum_map]
  simp only [aux_eq_lem_8440]
theorem aux_eq_lem_6962 (X : AuxNs112 a) (t) : (aux_sym_5632 X).aux_sym_347 t = X.star 1 t := by
  simp [aux_sym_5632, aux_eq_lem_14502, AuxNs112.star, aux_sym_6767]
  rfl
theorem aux_lem_17049 (X : AuxNs112 a) : aux_sym_2804 (aux_sym_5632 X) = X.S := by
  rw [AuxNs112.S, ← aux_eq_lem_6962, AuxNs4528.aux_eq_lem_8989]
theorem finset_lem_58 (X : AuxNs112 a) : AuxNs4528.AuxNs3240 (Finset.univ.map (aux_sym_138 p)) (aux_sym_5829 X) (aux_sym_5632 X) :=
  aux_lem_17755 p _ _
theorem aux_sym_2988 (X : AuxNs112 a) {η : aux_sym_3096 p M} (h : η.AuxNs1207) : aux_sym_377 X η ≤ aux_sym_6129 η (aux_sym_5632 X) :=
  (finset_lem_58 X).le η h
theorem aux_eq_lem_6322 (X : AuxNs112 a) : aux_sym_377 X (aux_sym_5632 X) = X.S ^ 2 :=
  aux_lem_17049 X ▸ (finset_lem_58 X).eq
theorem aux_decl_410 {R : AuxNs112 a} (h : AuxNs415 X R) :
    X.S ^ 2 - R.S ^ 2 - 2 * (aux_sym_377 X (aux_sym_5632 R) - aux_sym_377 R (aux_sym_5632 R)) ≤
      2 * ((p + 1) * dist (X.aux_sym_9018 OnePoint.infty) (R.aux_sym_9018 OnePoint.infty)) ^ 2 := by
  have e := ((finset_lem_58 R).aux_decl_410 (finset_lem_58 X)).2
  have hs : ∑ s, dist (aux_sym_5829 R (aux_sym_138 p s)) (aux_sym_5829 X (aux_sym_138 p s)) =
      (p + 1) * dist (X.aux_sym_9018 OnePoint.infty) (R.aux_sym_9018 OnePoint.infty) := by
    rw [← sum_eq_lem_539]
    exact Finset.sum_congr rfl fun s _ => by rw [aux_eq_lem_8440, aux_eq_lem_8440, dist_comm, dist_eq_lem_80 h]
  rw [Finset.sum_map, hs, aux_lem_17049, aux_lem_17049] at e
  exact e
end aux_sym_4249.aux_sym_1256.aux_sym_6479
