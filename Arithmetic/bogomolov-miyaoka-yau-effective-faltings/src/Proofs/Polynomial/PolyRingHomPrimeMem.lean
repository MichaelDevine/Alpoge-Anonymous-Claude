module
public import Proofs.Polynomial.PolyRingHomAlgHom10
public import Proofs.Polynomial.PolyLt

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open Polynomial AuxNs2295
open scoped Polynomial.Bivariate
namespace AuxNs6441
variable {T : Type} [CommRing T] (Φ : AuxNs6441 T)

private theorem aux_mem_lem_1764 {p : ℕ} {a : ℤ} {s t : T} (hs : s ∈ Φ.F a 0) (ht : t ∈ Φ.F a 0) :
    aux_decl_454 p s t ∈ Φ.F (p * a) 0 := by
  refine neg_mem (AddSubgroup.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ioo] at hi
  have h := Φ.mul_mem (Φ.mul_mem (Φ.aux_lem_26 hs i) (Φ.aux_lem_26 ht (p - i))) (Φ.aux_lem_297 (p.choose i / p))
  convert h using 2
  rw [Nat.cast_sub hi.2.le]; ring

def aux_decl_826 (p : ℕ) [Fact p.Prime] [CharP T p] : AuxNs6441 (AuxNs2295 p T) where
  F a _ :=
    { carrier := {u | wittRingHomCoeffDef u ∈ Φ.F a 0 ∧ coeffDef_43 u ∈ Φ.F (p * a) 1}
      add_mem' := fun {u v} hu aux_sym_6589 => by
        refine ⟨by simpa using add_mem hu.1 aux_sym_6589.1, ?_⟩
        rw [aux_eq_lem_13689]
        exact add_mem (add_mem hu.2 aux_sym_6589.2) (Φ.mono le_rfl zero_le_one (Φ.aux_mem_lem_1764 hu.1 aux_sym_6589.1))
      zero_mem' := ⟨by simp, by simp⟩
      neg_mem' := fun {u} hu => by
        refine ⟨by simpa using neg_mem hu.1, ?_⟩
        rw [aux_eq_lem_8385]
        exact sub_mem (neg_mem hu.2) (Φ.mono le_rfl zero_le_one (Φ.aux_mem_lem_1764 hu.1 (neg_mem hu.1))) }
  mono := fun {a a' b b'} ha _ u hu =>
    ⟨Φ.mono ha le_rfl hu.1, Φ.mono (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg p)) le_rfl hu.2⟩
  eq_zero_of_neg := fun {a b u} ha hu => by
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine aux_eq_lem_8416 ?_ ?_
    · simpa using Φ.eq_zero_of_neg ha hu.1
    · simpa using Φ.eq_zero_of_neg (mul_neg_of_pos_of_neg hp ha) hu.2
  one_mem := ⟨by simpa using Φ.one_mem, by simp⟩
  mul_mem := fun {a a' b b' u v} hu aux_sym_6589 => by
    refine ⟨by simpa using Φ.mul_mem hu.1 aux_sym_6589.1, ?_⟩
    rw [aux_eq_lem_9828]
    have h1 := Φ.mul_mem (Φ.aux_lem_26 hu.1 p) aux_sym_6589.2
    have h2 := Φ.mul_mem (Φ.aux_lem_26 aux_sym_6589.1 p) hu.2
    refine add_mem ?_ ?_
    · convert h1 using 2; ring
    · convert h2 using 2; ring

private theorem aux_lem_80 {w : ℕ} {a : ℤ} {b : ℕ} {f : T[X]} (hf : f ∈ (Φ.polyCoeffDef_37 w).F a b) {x : T}
    (hx : x ∈ Φ.F w 0) :
    f.eval x ∈ Φ.F a b := by
  rw [eval_eq_sum_range]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have h1 := Φ.mul_mem (hf i) (Φ.aux_lem_26 hx i)
  convert h1 using 2
  ring

def aux_sym_3472 (d : ℕ) : AuxNs6441 T[X][Y] := (Φ.polyCoeffDef_37 d).polyCoeffDef_37 (d * (d + 1))

def AuxNs2282 (d : ℕ) (Q : T[X][Y]) : Prop :=
  Q.natDegree ≤ d ∧ ∀ j, (Q.coeff j).natDegree ≤ d ∧ ∀ i, (Q.coeff j).coeff i ∈ Φ.F d 0

variable {Φ} {d : ℕ}

theorem AuxNs2282.mono {d' : ℕ} {Q : T[X][Y]} (h : Φ.AuxNs2282 d Q) (hd : d ≤ d') : Φ.AuxNs2282 d' Q :=
  ⟨h.1.trans hd, fun j => ⟨(h.2 j).1.trans hd, fun i => Φ.mono (by exact_mod_cast hd) le_rfl ((h.2 j).2 i)⟩⟩

theorem of_poly_coeff_lem_24 {q : T[X]} (hq : q.natDegree ≤ d) (h : ∀ i, q.coeff i ∈ Φ.F d 0) : Φ.AuxNs2282 d (C q) := by
  refine ⟨by simp, fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using ⟨hq, h⟩
  · simp [coeff_C, hj]

private theorem AuxNs2282.aux_lem_381 {Q : T[X][Y]} (h : Φ.AuxNs2282 d Q) (j : ℕ) :
    Q.coeff j ∈ (Φ.polyCoeffDef_37 d).F (d * (d + 1)) 0 := by
  have h1 := Φ.mem_of_poly_coeff_lem_5 d (h.2 j).1 (h.2 j).2
  convert h1 using 2
  ring

theorem AuxNs2282.mem_of_poly_lem_30 {Q : T[X][Y]} (h : Φ.AuxNs2282 d Q) : Q ∈ (Φ.aux_sym_3472 d).F (d * (d + 1) ^ 2) 0 := by
  have h1 := (Φ.polyCoeffDef_37 d).mem_of_poly_coeff_lem_5 (d * (d + 1)) h.1 h.aux_lem_381
  refine (Φ.aux_sym_3472 d).aux_mem_lem_26 h1 (le_of_eq ?_) le_rfl
  push_cast
  ring

theorem mem_of_poly_lem_3 {a : ℤ} {b : ℕ} {Q : T[X][Y]} (h : Q ∈ (Φ.aux_sym_3472 d).F a b) :
    derivative Q ∈ (Φ.aux_sym_3472 d).F a b := by
  have h1 := (Φ.polyCoeffDef_37 d).mem_of_poly_lem_13 h
  have h0 : (0 : ℤ) ≤ ((d * (d + 1) : ℕ) : ℤ) := by positivity
  exact (Φ.aux_sym_3472 d).aux_mem_lem_26 h1 (by omega) le_rfl

theorem AuxNs2282.mem_of_poly_lem {G : T[X][Y]} (hG : Φ.AuxNs2282 d G) (hm : G.Monic) {a : ℤ} {b : ℕ}
    {Q : T[X][Y]} (h : Q ∈ (Φ.aux_sym_3472 d).F a b) : Q %ₘ G ∈ (Φ.aux_sym_3472 d).F a b :=
  (Φ.polyCoeffDef_37 d).mem_of_poly_lem_11 hm
    ((Φ.polyCoeffDef_37 d).poly_mem_of_coeff_lem (d * (d + 1)) hm fun i _ => hG.aux_lem_381 i) h

variable {p : ℕ} [Fact p.Prime] [CharP T p]

theorem aux_iff_lem_1776 {a : ℤ} {b : ℕ} {u : AuxNs2295 p T} :
    u ∈ (Φ.aux_decl_826 p).F a b ↔ wittRingHomCoeffDef u ∈ Φ.F a 0 ∧ coeffDef_43 u ∈ Φ.F (p * a) 1 := Iff.rfl

theorem aux_mem_lem_1209 {a : ℤ} {b : ℕ} {c : T} (hc : c ∈ Φ.F a 0) : aux_sym_8355 c ∈ (Φ.aux_decl_826 p).F a b :=
  ⟨by simpa using hc, by simp⟩

theorem AuxNs2282.aux_decl_642 {Q : (AuxNs2295 p T)[X][Y]} (h : (Φ.aux_decl_826 p).AuxNs2282 d Q) : Φ.AuxNs2282 d (aux_decl_642 Q) := by
  refine ⟨(natDegree_map_le).trans h.1, fun j => ?_⟩
  rw [aux_sym_5167.aux_sym_3096.aux_decl_642, coeff_map, coe_mapRingHom]
  exact ⟨(natDegree_map_le).trans (h.2 j).1, fun i => by rw [coeff_map]; exact ((h.2 j).2 i).1⟩

theorem aux_mem_lem_1347 {a : ℤ} {Q : (AuxNs2295 p T)[X][Y]} (h : Q ∈ ((Φ.aux_decl_826 p).aux_sym_3472 d).F a 0) :
    polyRingHomDef_3 Q ∈ (Φ.aux_sym_3472 d).F (p * a) 1 := by
  set Ψ := (Φ.aux_sym_3472 d).aux_decl_826 p
  have aux_sym_5060 : ∀ {a' : ℤ} {u : AuxNs2295 p T}, u ∈ (Φ.aux_decl_826 p).F a' 0 →
      aux_decl_402 ((C : T[X] →+* T[X][Y]).comp C) u ∈ Ψ.F a' 0 := fun hu =>
    ⟨by rw [eq_of_ring_hom_lem_121]; exact (Φ.polyCoeffDef_37 d).aux_mem_lem_146 _ (Φ.aux_mem_lem_146 d hu.1),
      by rw [eq_of_ring_hom_lem_40]; exact (Φ.polyCoeffDef_37 d).aux_mem_lem_146 _ (Φ.aux_mem_lem_146 d hu.2)⟩
  have hQ : ringHomDef_71 ((C : T[X] →+* T[X][Y]).comp C) Q ∈ ((Ψ.polyCoeffDef_37 d).polyCoeffDef_37 (d * (d + 1))).F a 0 := by
    intro j i
    rw [ringHomDef_71, coeff_map, coe_mapRingHom, coeff_map]
    exact aux_sym_5060 (h j i)
  have hx : (aux_sym_8355 (C X) : AuxNs2295 p T[X][Y]) ∈ Ψ.F d 0 :=
    (Φ.aux_sym_3472 d).aux_mem_lem_1209 ((Φ.polyCoeffDef_37 d).aux_mem_lem_146 _ (Φ.poly_mem_lem_10 d))
  have hy : (aux_sym_8355 Y : AuxNs2295 p T[X][Y]) ∈ Ψ.F (d * (d + 1) : ℕ) 0 :=
    (Φ.aux_sym_3472 d).aux_mem_lem_1209 ((Φ.polyCoeffDef_37 d).poly_mem_lem_10 _)
  exact (Ψ.aux_lem_80 ((Ψ.polyCoeffDef_37 d).aux_lem_80 hQ (Ψ.aux_mem_lem_146 d hy)) hx).2

end AuxNs6441
end aux_sym_5167.aux_sym_3096
