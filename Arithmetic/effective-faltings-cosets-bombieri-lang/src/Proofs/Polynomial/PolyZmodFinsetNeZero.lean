module
public import Proofs.Polynomial.PolyPrimeCoprime3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

namespace AuxNs612

theorem zmod_ne_zero_of_poly_lem {f : ℤ[X]} {p : ℕ} (hlc : ((f.leadingCoeff : ℤ) : ZMod p) ≠ 0) :
    f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hlc
  have := congrArg (fun g : (ZMod p)[X] => g.coeff f.natDegree) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact this

theorem zmod_of_poly_eval_lem {f : ℤ[X]} {p : ℕ} {x : ℤ} (hx : (p : ℤ) ∣ f.eval x) :
    (f.map (Int.castRingHom (ZMod p))).IsRoot (x : ZMod p) := by
  rw [IsRoot, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hx

theorem aux_lem_26275 (p : ℕ) : Set.InjOn (fun x : ℕ => (x : ZMod p)) (Finset.range p : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  have := (ZMod.natCast_eq_natCast_iff' x y p).1 hxy
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

end AuxNs612

open AuxNs612 in
theorem aux_lem_31261 : AuxNs612 := by
  intro f p hp hlead
  have := Fact.mk hp
  classical
  have hlc : ((f.leadingCoeff : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set g := f.map (Int.castRingHom (ZMod p))
  have hg0 : g ≠ 0 := zmod_ne_zero_of_poly_lem hlc
  have aux_sym_8921 : g.natDegree = f.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hlc
  unfold aux_sym_6625
  calc _ ≤ g.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod p)) ?_ ?_
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0]
          have := zmod_of_poly_eval_lem (f := f) (p := p) hx.2
          simpa only [Int.cast_natCast] using this
        · exact (aux_lem_26275 p).mono (by intro x hx; simp only [Finset.coe_filter] at hx; simpa using hx.1)
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' _
    _ = f.natDegree := aux_sym_8921

end aux_sym_5167.AuxNs6011
