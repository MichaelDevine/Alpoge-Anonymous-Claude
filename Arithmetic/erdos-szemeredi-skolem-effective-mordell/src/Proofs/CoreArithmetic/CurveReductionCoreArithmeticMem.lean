module
public import Proofs.CoreArithmetic.CurveReductionCoeffNatDeg
public import Proofs.CoreArithmetic.CoreArithmeticNs3732DegNatDeg

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open Polynomial WittSubspaceCarryNs
open scoped Polynomial.Bivariate
namespace CoreArithmeticNs3732
variable {T : Type} [CommRing T] (Φ : CoreArithmeticNs3732 T)

private theorem core_arithmetic_mem_lem_842 {p : ℕ} {a : ℤ} {s t : T} (hs : s ∈ Φ.F a 0) (ht : t ∈ Φ.F a 0) :
    sumDef_32 p s t ∈ Φ.F (p * a) 0 := by
  refine neg_mem (AddSubgroup.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ioo] at hi
  have h := Φ.mul_mem (Φ.mul_mem (Φ.witt_subspace_mem_of_witt_lem hs i) (Φ.witt_subspace_mem_of_witt_lem ht (p - i))) (Φ.polynomial_rings_mem_of_log_lem (p.choose i / p))
  convert h using 2
  rw [Nat.cast_sub hi.2.le]; ring

def primeDef_188 (p : ℕ) [Fact p.Prime] [CharP T p] : CoreArithmeticNs3732 (WittSubspaceCarryNs p T) where
  F a _ :=
    { carrier := {u | wittSubspaceDef_76 u ∈ Φ.F a 0 ∧ coeffDef_92 u ∈ Φ.F (p * a) 1}
      add_mem' := fun {u v} hu core_arithmetic_eq_lem_15176 => by
        refine ⟨by simpa using add_mem hu.1 core_arithmetic_eq_lem_15176.1, ?_⟩
        rw [witt_subspace_eq_lem_2932]
        exact add_mem (add_mem hu.2 core_arithmetic_eq_lem_15176.2) (Φ.mono le_rfl zero_le_one (Φ.core_arithmetic_mem_lem_842 hu.1 core_arithmetic_eq_lem_15176.1))
      zero_mem' := ⟨by simp, by simp⟩
      neg_mem' := fun {u} hu => by
        refine ⟨by simpa using neg_mem hu.1, ?_⟩
        rw [witt_subspace_eq_lem_1812]
        exact sub_mem (neg_mem hu.2) (Φ.mono le_rfl zero_le_one (Φ.core_arithmetic_mem_lem_842 hu.1 (neg_mem hu.1))) }
  mono := fun {a a' b b'} ha _ u hu =>
    ⟨Φ.mono ha le_rfl hu.1, Φ.mono (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg p)) le_rfl hu.2⟩
  eq_zero_of_neg := fun {a b u} ha hu => by
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine witt_subspace_eq_zero_lem_146 ?_ ?_
    · simpa using Φ.eq_zero_of_neg ha hu.1
    · simpa using Φ.eq_zero_of_neg (mul_neg_of_pos_of_neg hp ha) hu.2
  one_mem := ⟨by simpa using Φ.one_mem, by simp⟩
  mul_mem := fun {a a' b b' u v} hu core_arithmetic_eq_lem_15176 => by
    refine ⟨by simpa using Φ.mul_mem hu.1 core_arithmetic_eq_lem_15176.1, ?_⟩
    rw [witt_subspace_eq_lem_2108]
    have h1 := Φ.mul_mem (Φ.witt_subspace_mem_of_witt_lem hu.1 p) core_arithmetic_eq_lem_15176.2
    have h2 := Φ.mul_mem (Φ.witt_subspace_mem_of_witt_lem core_arithmetic_eq_lem_15176.1 p) hu.2
    refine add_mem ?_ ?_
    · convert h1 using 2; ring
    · convert h2 using 2; ring

private theorem core_arithmetic_le_lem_10 {w : ℕ} {a : ℤ} {b : ℕ} {f : T[X]} (hf : f ∈ (Φ.coreArithmeticDef_1730 w).F a b) {x : T}
    (hx : x ∈ Φ.F w 0) :
    f.eval x ∈ Φ.F a b := by
  rw [eval_eq_sum_range]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have h1 := Φ.mul_mem (hf i) (Φ.witt_subspace_mem_of_witt_lem hx i)
  convert h1 using 2
  ring

def CombinatoricsGraphNs350 (d : ℕ) : CoreArithmeticNs3732 T[X][Y] := (Φ.coreArithmeticDef_1730 d).coreArithmeticDef_1730 (d * (d + 1))

def CoreArithmeticNs1288 (d : ℕ) (Q : T[X][Y]) : Prop :=
  Q.natDegree ≤ d ∧ ∀ j, (Q.coeff j).natDegree ≤ d ∧ ∀ i, (Q.coeff j).coeff i ∈ Φ.F d 0

variable {Φ} {d : ℕ}

theorem CoreArithmeticNs1288.mono {d' : ℕ} {Q : T[X][Y]} (h : Φ.CoreArithmeticNs1288 d Q) (hd : d ≤ d') : Φ.CoreArithmeticNs1288 d' Q :=
  ⟨h.1.trans hd, fun j => ⟨(h.2 j).1.trans hd, fun i => Φ.mono (by exact_mod_cast hd) le_rfl ((h.2 j).2 i)⟩⟩

theorem coeff_abs_mem_of_nat_deg_lem_2 {q : T[X]} (hq : q.natDegree ≤ d) (h : ∀ i, q.coeff i ∈ Φ.F d 0) : Φ.CoreArithmeticNs1288 d (C q) := by
  refine ⟨by simp, fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using ⟨hq, h⟩
  · simp [coeff_C, hj]

private theorem CoreArithmeticNs1288.witt_subspace_mem_of_submodule_lem {Q : T[X][Y]} (h : Φ.CoreArithmeticNs1288 d Q) (j : ℕ) :
    Q.coeff j ∈ (Φ.coreArithmeticDef_1730 d).F (d * (d + 1)) 0 := by
  have h1 := Φ.core_arithmetic_mem_of_coeff_nat_deg_lem_2 d (h.2 j).1 (h.2 j).2
  convert h1 using 2
  ring

theorem CoreArithmeticNs1288.core_arithmetic_mem_lem_1286 {Q : T[X][Y]} (h : Φ.CoreArithmeticNs1288 d Q) : Q ∈ (Φ.CombinatoricsGraphNs350 d).F (d * (d + 1) ^ 2) 0 := by
  have h1 := (Φ.coreArithmeticDef_1730 d).core_arithmetic_mem_of_coeff_nat_deg_lem_2 (d * (d + 1)) h.1 h.witt_subspace_mem_of_submodule_lem
  refine (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 h1 (le_of_eq ?_) le_rfl
  push_cast
  ring

theorem deriv_mem_lem_4 {a : ℤ} {b : ℕ} {Q : T[X][Y]} (h : Q ∈ (Φ.CombinatoricsGraphNs350 d).F a b) :
    derivative Q ∈ (Φ.CombinatoricsGraphNs350 d).F a b := by
  have h1 := (Φ.coreArithmeticDef_1730 d).deriv_mem_lem_32 h
  have h0 : (0 : ℤ) ≤ ((d * (d + 1) : ℕ) : ℤ) := by positivity
  exact (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 h1 (by omega) le_rfl

theorem CoreArithmeticNs1288.core_arithmetic_mem_lem_80 {G : T[X][Y]} (hG : Φ.CoreArithmeticNs1288 d G) (hm : G.Monic) {a : ℤ} {b : ℕ}
    {Q : T[X][Y]} (h : Q ∈ (Φ.CombinatoricsGraphNs350 d).F a b) : Q %ₘ G ∈ (Φ.CombinatoricsGraphNs350 d).F a b :=
  (Φ.coreArithmeticDef_1730 d).core_arithmetic_mem_of_nat_deg_lem_2 hm
    ((Φ.coreArithmeticDef_1730 d).nat_deg_mem_of_coeff_lem (d * (d + 1)) hm fun i _ => hG.witt_subspace_mem_of_submodule_lem i) h

variable {p : ℕ} [Fact p.Prime] [CharP T p]

theorem core_arithmetic_iff_lem_900 {a : ℤ} {b : ℕ} {u : WittSubspaceCarryNs p T} :
    u ∈ (Φ.primeDef_188 p).F a b ↔ wittSubspaceDef_76 u ∈ Φ.F a 0 ∧ coeffDef_92 u ∈ Φ.F (p * a) 1 := Iff.rfl

theorem core_arithmetic_mem_lem_584 {a : ℤ} {b : ℕ} {c : T} (hc : c ∈ Φ.F a 0) : witt_teichmuller_prop_lem_4 c ∈ (Φ.primeDef_188 p).F a b :=
  ⟨by simpa using hc, by simp⟩

theorem CoreArithmeticNs1288.coeff_nat_deg_mem_lem {Q : (WittSubspaceCarryNs p T)[X][Y]} (h : (Φ.primeDef_188 p).CoreArithmeticNs1288 d Q) : Φ.CoreArithmeticNs1288 d (coeff_nat_deg_mem_lem Q) := by
  refine ⟨(natDegree_map_le).trans h.1, fun j => ?_⟩
  rw [Arithmetic2.CurveReduction.coeff_nat_deg_mem_lem, coeff_map, coe_mapRingHom]
  exact ⟨(natDegree_map_le).trans (h.2 j).1, fun i => by rw [coeff_map]; exact ((h.2 j).2 i).1⟩

theorem core_arithmetic_mem_lem_650 {a : ℤ} {Q : (WittSubspaceCarryNs p T)[X][Y]} (h : Q ∈ ((Φ.primeDef_188 p).CombinatoricsGraphNs350 d).F a 0) :
    derivDef_44 Q ∈ (Φ.CombinatoricsGraphNs350 d).F (p * a) 1 := by
  set Ψ := (Φ.CombinatoricsGraphNs350 d).primeDef_188 p
  have mvpoly_poly_coeff_eq_lem_106 : ∀ {a' : ℤ} {u : WittSubspaceCarryNs p T}, u ∈ (Φ.primeDef_188 p).F a' 0 →
      IsTensorLiouvilleEqPred8 ((C : T[X] →+* T[X][Y]).comp C) u ∈ Ψ.F a' 0 := fun hu =>
    ⟨by rw [witt_subspace_eq_lem_846]; exact (Φ.coreArithmeticDef_1730 d).coeff_mem_lem_8 _ (Φ.coeff_mem_lem_8 d hu.1),
      by rw [witt_subspace_eq_lem_280]; exact (Φ.coreArithmeticDef_1730 d).coeff_mem_lem_8 _ (Φ.coeff_mem_lem_8 d hu.2)⟩
  have hQ : coreArithmeticDef_1288 ((C : T[X] →+* T[X][Y]).comp C) Q ∈ ((Ψ.coreArithmeticDef_1730 d).coreArithmeticDef_1730 (d * (d + 1))).F a 0 := by
    intro j i
    rw [coreArithmeticDef_1288, coeff_map, coe_mapRingHom, coeff_map]
    exact mvpoly_poly_coeff_eq_lem_106 (h j i)
  have hx : (witt_teichmuller_prop_lem_4 (C X) : WittSubspaceCarryNs p T[X][Y]) ∈ Ψ.F d 0 :=
    (Φ.CombinatoricsGraphNs350 d).core_arithmetic_mem_lem_584 ((Φ.coreArithmeticDef_1730 d).coeff_mem_lem_8 _ (Φ.coeff_mem_lem_94 d))
  have hy : (witt_teichmuller_prop_lem_4 Y : WittSubspaceCarryNs p T[X][Y]) ∈ Ψ.F (d * (d + 1) : ℕ) 0 :=
    (Φ.CombinatoricsGraphNs350 d).core_arithmetic_mem_lem_584 ((Φ.coreArithmeticDef_1730 d).coeff_mem_lem_94 _)
  exact (Ψ.core_arithmetic_le_lem_10 ((Ψ.coreArithmeticDef_1730 d).core_arithmetic_le_lem_10 hQ (Ψ.coeff_mem_lem_8 d hy)) hx).2

end CoreArithmeticNs3732
end Arithmetic2.CurveReduction
