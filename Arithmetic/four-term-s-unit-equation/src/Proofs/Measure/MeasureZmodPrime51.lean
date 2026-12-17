module

public import Proofs.Measure.MeasureAlgHomZmod3
import Proofs.Measure.MeasurePrimeTendstoLe2
import Proofs.Measure.MeasureZmodPrimeNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5992
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X P L : AuxNs112 a}

private abbrev aux_decl_114 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] : Finset (OnePoint K) :=
  Finset.univ.map (aux_sym_138 p)
private abbrev aux_sym_5829 (X : AuxNs112 a) (v : OnePoint K) : M.F := X.aux_sym_9018 (Function.invFun (aux_sym_138 p) v)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem aux_mem_lem_1669 (s : OnePoint (ZMod p)) : aux_sym_138 p s ∈ aux_decl_114 K p := Finset.mem_map_of_mem _ (Finset.mem_univ s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem card_eq_lem_4 : ((aux_decl_114 K p).card : ℝ) = p + 1 := by rw [finset_card_eq_lem_37, Nat.cast_succ]
private theorem aux_eq_lem_9334 (X : AuxNs112 a) : X.S = aux_sym_2804 (aux_sym_48 p (aux_decl_114 K p) (aux_sym_5829 X)) := by rw [aux_eq_lem_11036, finset_eq_of_zmod_lem_10]

private theorem aux_exists_lem_401 (h : L.AuxNs5483) :
    ∃ w : aux_sym_3096 p M, aux_sym_5497 (aux_decl_114 K p) (aux_sym_5829 L) (aux_sym_2804 (L.aux_sym_9018 OnePoint.infty)) w := by
  have star : AuxNs3321 (aux_decl_114 K p) (aux_sym_5829 L) (aux_sym_2804 (L.aux_sym_9018 OnePoint.infty)) := by
    refine ⟨fun u hu v aux_sym_6589 ne => L.aux_lem_15396 ?_, fun _ _ => L.aux_eq_lem_4830 _ _⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [eq_of_zmod_lem_284, eq_of_zmod_lem_284]
    exact fun e => ne (congrArg _ e)
  refine star.aux_exists_lem_401 ?_ ?_
  · have := (Fact.out : p.Prime).two_le
    rw [finset_card_eq_lem_37]
    omega
  · rw [← aux_eq_lem_9334, (aux_iff_lem_1399 L).1 h, card_eq_lem_4]
    exact le_of_eq (by ring)

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
include hM
private theorem nnreal_exists_lem_6 (h : AuxNs6722 X P) : ∃ (d : ℝ) (φ : aux_sym_3096 p M),
    AuxNs59 (aux_decl_114 K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • aux_sym_5829 P v) (aux_sym_5829 X) d φ := by
  have aux_sym_1933 := h.aux_sym_4357.nnreal_eq_zero_lem_10 hM
  rw [aux_eq_lem_9334] at aux_sym_1933
  simp only [← eq_of_nnreal_lem_429]
  refine ⟨_, aux_lem_1144 (by simp [card_eq_lem_126]) aux_sym_1933 (fun _ _ => dist_eq_lem_80 _ _ _ OnePoint.infty) ?_⟩
  have h₂ := aux_sym_10020.dist_eq_of_nnreal_lem ((p : ℝ≥0) + 1) (X.aux_sym_9018 OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • P.aux_sym_9018 OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rw [← aux_eq_lem_9334, h.eq, aux_sym_10411, h₂, card_eq_lem_4, eq_of_nnreal_lem_429, dist_comm]

theorem le_of_zmod_lem_37 (h : AuxNs6722 X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -aux_sym_6129 (X.aux_sym_9018 u) (P.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t) ≤ (aux_sym_1324 P X - aux_sym_1324 X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := nnreal_exists_lem_6 hM h
  obtain ⟨w, hw⟩ := aux_exists_lem_401 h.aux_sym_4357
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key := hφ.aux_decl_293 hw (fun _ _ => P.aux_eq_lem_4830 _ _) (fun _ _ => X.aux_eq_lem_3986 _)
    (fun _ _ => h.compat.symm.aux_eq_lem_4255 _) (by rw [card_eq_lem_4]; push_cast; field_simp)
    ((div_lt_one (by positivity)).2 (by rw [← one_add_one_eq_two]; gcongr)) (aux_mem_lem_1669 s) (aux_mem_lem_1669 t) (aux_mem_lem_1669 u)
    ((aux_sym_138 p).injective.ne hst)
  simp only [aux_sym_5829, eq_of_zmod_lem_284] at key
  rw [aux_sym_1324, aux_sym_1324, aux_sym_2604]
  linarith

theorem le_of_zmod_nnreal_lem_41 (h : AuxNs6722 X ((p : ℝ≥0) • L)) (hc : AuxNs415 L X) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -aux_sym_6129 (L.aux_sym_9018 u) (X.aux_sym_9018 s ⊞₂ L.aux_sym_9018 t) ≤ (aux_sym_1324 X L - aux_sym_1324 L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := nnreal_exists_lem_6 hM h
  obtain ⟨w, hw⟩ := aux_exists_lem_401 ((nnreal_iff_lem_2 hM).1 h.aux_sym_4357)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [eq_of_nnreal_lem_429, ← mul_smul] at hφ
  have key := hφ.aux_decl_171 hw (fun _ _ => L.aux_eq_lem_4830 _ _) (fun _ _ => X.aux_eq_lem_3986 _)
    (fun _ _ => hc.aux_eq_lem_4255 _) (by rw [card_eq_lem_4]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; field_simp; linarith) (aux_mem_lem_1669 s) (aux_mem_lem_1669 t) (aux_mem_lem_1669 u)
    ((aux_sym_138 p).injective.ne hst)
  simp only [aux_sym_5829, eq_of_zmod_lem_284] at key
  rw [aux_eq_lem_3986] at key
  rw [aux_sym_1324, aux_sym_1324, aux_sym_2604, aux_sym_876 (X.f 0)]
  linarith

end aux_sym_4249.aux_sym_1256.AuxNs5992
