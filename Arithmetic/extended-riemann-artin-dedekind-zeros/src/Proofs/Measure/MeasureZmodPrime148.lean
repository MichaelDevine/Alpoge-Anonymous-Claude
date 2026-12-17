module

public import Proofs.Measure.MeasureAlgHomZmod5
import Proofs.Measure.MeasurePrimeFilterLe8
import Proofs.Measure.MeasureZmodPrimeNe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5992
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X P L : AuxNs112 a}
private abbrev aux_decl_114 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    Finset (OnePoint K) :=
  Finset.univ.map (aux_sym_138 p)
private abbrev aux_sym_5829 (X : AuxNs112 a) (v : OnePoint K) : M.F := X.aux_sym_9018 (Function.invFun (aux_sym_138 p) v)
section
omit [Infinite K] [CharP K p] [PerfectRing K p]
private theorem aux_mem_lem_1669 (s : OnePoint (ZMod p)) : aux_sym_138 p s ∈ aux_decl_114 K p :=
  Finset.mem_map_of_mem _ (Finset.mem_univ s)
private theorem card_eq_lem_4 : ((aux_decl_114 K p).card : ℝ) = p + 1 := by
  simp only [aux_decl_114, finset_card_eq_lem_37, Nat.cast_add, Nat.cast_one]
private theorem aux_eq_lem_10927 (X : AuxNs112 a) :
    ∀ v ∈ aux_decl_114 K p, aux_sym_2804 (aux_sym_5829 X v) = aux_sym_2804 (X.aux_sym_9018 OnePoint.infty) :=
  Finset.forall_mem_map.2 fun s _ => by simp only [aux_sym_5829, eq_of_zmod_lem_284]; exact AuxNs112.aux_eq_lem_4830 X s _
private theorem aux_eq_lem_13684 (h : AuxNs415 L X) :
    ∀ v ∈ aux_decl_114 K p, aux_sym_6129 (aux_sym_5829 L v) (aux_sym_5829 X v) = aux_sym_1324 L X / 2 :=
  Finset.forall_mem_map.2 fun s _ => by simp only [aux_sym_5829, eq_of_zmod_lem_284]; exact h.aux_eq_lem_4255 s
end
private theorem aux_eq_lem_9334 (X : AuxNs112 a) : X.S = aux_sym_2804 (aux_sym_48 p (aux_decl_114 K p) (aux_sym_5829 X)) := by
  rw [AuxNs112.aux_eq_lem_11036, finset_eq_of_zmod_lem_10]
private theorem aux_exists_lem_401 (h : L.AuxNs5483) :
    ∃ w : aux_sym_3096 p M, aux_sym_5497 (aux_decl_114 K p) (aux_sym_5829 L) (aux_sym_2804 (L.aux_sym_9018 OnePoint.infty)) w := by
  refine AuxNs3321.aux_exists_lem_401 ⟨Finset.forall_mem_map.2 fun s _ =>
    Finset.forall_mem_map.2 fun t _ hst => ?_, aux_eq_lem_10927 L⟩
    (by simp only [aux_decl_114, finset_card_eq_lem_37]; exact Nat.succ_le_succ (Fact.out : p.Prime).two_le) ?_
  · simp only [aux_sym_5829, eq_of_zmod_lem_284]
    exact L.aux_lem_15396 (ne_of_apply_ne _ hst)
  · rw [card_eq_lem_4, ← aux_eq_lem_9334, (aux_iff_lem_1399 L).1 h]
    linarith

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
include hM
private theorem nnreal_exists_lem_6 (h : AuxNs6722 X P) : ∃ (d : ℝ) (φ : aux_sym_3096 p M),
    AuxNs59 (aux_decl_114 K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • aux_sym_5829 P v) (aux_sym_5829 X) d φ := by
  have e : ((p : ℝ≥0) + 1) • (2 / ((p : ℝ≥0) + 1)) • P.aux_sym_9018 OnePoint.infty =
      (2 : ℝ≥0) • P.aux_sym_9018 OnePoint.infty := by
    rw [← mul_smul, mul_div_cancel₀ _ (by positivity)]
  refine ⟨_, aux_lem_1144 (Finset.card_pos.2 ⟨_, aux_mem_lem_1669 OnePoint.infty⟩) ?_
    (Finset.forall_mem_map.2 fun s _ => ?_)
    (d := dist ((2 / ((p : ℝ≥0) + 1)) • P.aux_sym_9018 OnePoint.infty) (X.aux_sym_9018 OnePoint.infty)) ?_⟩
  · simp only [aux_sym_5829, ← eq_of_nnreal_lem_429]
    exact (aux_eq_lem_9334 _).symm.trans (h.aux_sym_4357.nnreal_eq_zero_lem_10 hM)
  · simp only [aux_sym_5829, eq_of_zmod_lem_284, ← eq_of_nnreal_lem_429]
    exact AuxNs112.dist_eq_lem_80 _ _ _ _
  · rw [← aux_eq_lem_9334, h.eq, aux_sym_10411, ← e, aux_sym_10020.dist_eq_of_nnreal_lem, card_eq_lem_4, dist_comm]
    push_cast
    ring
theorem le_of_zmod_lem_37 (h : AuxNs6722 X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -aux_sym_6129 (X.aux_sym_9018 u) (P.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t) ≤ (aux_sym_1324 P X - aux_sym_1324 X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := nnreal_exists_lem_6 hM h
  obtain ⟨w, hw⟩ := aux_exists_lem_401 h.aux_sym_4357
  have key := hφ.aux_decl_293 hw (aux_eq_lem_10927 P)
    (fun v aux_sym_6589 => by rw [aux_eq_lem_10927 X v aux_sym_6589]) (aux_eq_lem_13684 h.compat.symm)
    (by rw [card_eq_lem_4]; push_cast; field_simp)
    (by rw [div_lt_one (by positivity)]
        exact_mod_cast (Fact.out : p.Prime).two_le.trans_lt (lt_add_one p))
    (aux_mem_lem_1669 s) (aux_mem_lem_1669 t) (aux_mem_lem_1669 u) ((aux_sym_138 p).injective.ne hst)
  simp only [aux_sym_5829, eq_of_zmod_lem_284] at key
  linarith [AuxNs112.aux_eq_lem_3986 X OnePoint.infty, aux_sym_2604 (X.f 0)]
theorem le_of_zmod_nnreal_lem_41 (h : AuxNs6722 X ((p : ℝ≥0) • L)) (hc : AuxNs415 L X) {s t : OnePoint (ZMod p)}
    (hst : s ≠ t) (u) : -aux_sym_6129 (L.aux_sym_9018 u) (X.aux_sym_9018 s ⊞₂ L.aux_sym_9018 t) ≤ (aux_sym_1324 X L - aux_sym_1324 L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := nnreal_exists_lem_6 hM h
  obtain ⟨w, hw⟩ := aux_exists_lem_401 ((nnreal_iff_lem_2 hM).1 h.aux_sym_4357)
  simp only [aux_sym_5829, eq_of_nnreal_lem_429, ← mul_smul] at hφ
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have key := hφ.aux_decl_171 hw (aux_eq_lem_10927 L) (fun v aux_sym_6589 => by rw [aux_eq_lem_10927 X v aux_sym_6589]) (aux_eq_lem_13684 hc)
    (by rw [card_eq_lem_4]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
        linarith)
    (aux_mem_lem_1669 s) (aux_mem_lem_1669 t) (aux_mem_lem_1669 u) ((aux_sym_138 p).injective.ne hst)
  simp only [aux_sym_5829, eq_of_zmod_lem_284] at key
  linarith [AuxNs112.aux_eq_lem_3986 L OnePoint.infty, aux_sym_2604 (L.f 0), aux_sym_876 (X.f 0) (L.f 0)]

end aux_sym_4249.aux_sym_1256.AuxNs5992
