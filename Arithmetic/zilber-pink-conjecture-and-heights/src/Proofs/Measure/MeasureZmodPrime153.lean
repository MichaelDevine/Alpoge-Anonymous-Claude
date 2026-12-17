module

public import Proofs.Measure.MeasureZmodPrime164
import Proofs.Measure.MeasurePolyPrimeLt

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2909 (aux_lem_17258)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_16461 sum_le_lem_265)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020

section aux_sym_7303
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def aux_decl_114 (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def aux_sym_4169 (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem aux_eq_lem_12423 (z : Fin k → M.F) (s : ℤ) :
    aux_sym_5944 p c z s = aux_sym_10283 p (aux_decl_114 K c) (aux_sym_4169 c z) ((s : K) : OnePoint K) := rfl

omit [Infinite K] in
private theorem aux_iff_lem_1779 {v : OnePoint K} :
    v ∈ aux_decl_114 K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [aux_decl_114]
variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem aux_eq_lem_15638 (z : Fin k → M.F) (i : Fin k) :
    aux_sym_4169 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [aux_sym_4169, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg z (hc (OnePoint.coe_injective h.choose_spec))
omit [Infinite K] in
open Classical in
private theorem sum_eq_lem_539 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ aux_decl_114 K c, f v = ∑ i, f ((c i : K) : OnePoint K) :=
  Finset.sum_image fun _ _ _ _ h => hc (OnePoint.coe_injective h)
private theorem aux_eq_lem_13476 {z : Fin k → M.F} {w : OnePoint K → M.F}
    (h : ∀ i, w ((c i : K) : OnePoint K) = z i) (s : ℤ) :
    aux_sym_5944 p c z s = aux_sym_10283 p (aux_decl_114 K c) w ((s : K) : OnePoint K) :=
  (aux_eq_lem_12423 p z s).trans <| aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => by
    obtain ⟨i, rfl⟩ := aux_iff_lem_1779.1 aux_sym_6589
    rw [aux_eq_lem_15638 hc, h]

theorem dist_sum_le_lem_22 (z z' : Fin k → M.F) (s : ℤ) :
    dist (aux_sym_5944 p c z s) (aux_sym_5944 p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  rw [aux_eq_lem_12423 p z s, aux_eq_lem_12423 p z' s]
  exact (dist_sum_le_lem_6 p _ _ _ _).trans_eq (by simp only [sum_eq_lem_539 hc, aux_eq_lem_15638 hc])

theorem sum_le_lem_52 (z : Fin k → M.F) (s : ℤ) : aux_sym_2804 (aux_sym_5944 p c z s) ≤ ∑ v, aux_sym_2804 (z v) := by
  rw [aux_eq_lem_12423 p z s]
  exact (sum_le_lem_265 p _ _ _).trans_eq (by simp only [sum_eq_lem_539 hc, aux_eq_lem_15638 hc])

theorem aux_eq_lem_5917 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ S : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S) (z : Fin k → M.F)
    (s : ℤ) : aux_sym_5944 p c (fun v => aux_sym_3844.aux_decl_926 φ hφ (z v)) s = aux_sym_3844.aux_decl_926 φ hφ (aux_sym_5944 p c z s) := by
  rw [aux_eq_lem_12423 p z s, ← aux_eq_lem_12801]
  exact aux_eq_lem_13476 p hc (fun i => congrArg (aux_sym_3844.aux_decl_926 φ hφ) (aux_eq_lem_15638 hc z i)) s

theorem aux_eq_lem_16577 (hM : M.aux_sym_127 = 1) (D : aux_sym_10033.AuxStruct29 M k)
    (hg : ∀ v, D.g v = aux_sym_10033.aux_sym_439 ((c v : K) : OnePoint K)) (s : ℤ) :
    aux_sym_5944 p c D.z s = (D.h hM).aux_sym_347 ((s : K), 1) :=
  aux_eq_lem_16461 p _ _ _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => aux_iff_lem_1779)
    (fun v => by simp [aux_sym_10033.AuxStruct29.aux_sym_378, hg v, aux_sym_10033.aux_sym_439, aux_sym_10033.aux_sym_283]) fun v => (aux_eq_lem_15638 hc _ v).symm

theorem nnreal_eq_lem_75 {a a' : M.F} (h : aux_sym_6440.aux_sym_9799 a a') {y : Fin k → M.F} (hy : ∀ v, aux_sym_6440.AuxNs5301 a a' (y v))
    (α : ℝ≥0) (s : ℤ) :
    aux_sym_5944 p c (fun v => y v ⊞₂ α • a) s = aux_sym_5944 p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  have hk : ∀ v ∈ aux_decl_114 K c, aux_sym_6440.AuxNs5301 a a' (aux_sym_4169 c y v) := fun v aux_sym_6589 => by
    obtain ⟨i, rfl⟩ := aux_iff_lem_1779.1 aux_sym_6589
    rw [aux_eq_lem_15638 hc]; exact hy i
  refine (aux_eq_lem_13476 p hc (w := fun v => aux_sym_4169 c y v ⊞₂ α • a) (fun i => by rw [aux_eq_lem_15638 hc])
    s).trans ((sum_eq_of_nnreal_lem_13 p _ _ _ h hk fun _ => α).trans ?_)
  rw [sum_eq_lem_539 hc, ← aux_eq_lem_12423]; simp

end aux_sym_7303

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ Δ : Type}
theorem eq_of_zmod_lem_316 {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) (g : auxDef_4947)
    (z : Fin k → W.M.F) (s : ℤ) : g • aux_sym_5944 p c z s = aux_sym_5944 p c (fun v => g • z v) s :=
  (aux_eq_lem_5917 p hc (W.act.hom g) (W.fld_1840 g Unit) z s).symm

theorem of_zmod_lem_33 {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {Z : aux_sym_1797 → Γ}
    {z : Fin k → W.M.F} (hz : ∀ v, aux_sym_34 Z (z v)) (s : ℤ) : aux_sym_34 Z (aux_sym_5944 p c z s) :=
  fun g hg => (eq_of_zmod_lem_316 hc g z s).trans (congrArg (aux_sym_5944 p c · s) (funext fun v => hz v g hg))

theorem zmod_injective_lem (hp : 7 ≤ p) :
    Function.Injective fun i => ((aux_sym_1186 i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i j h
  have hd := Int.natAbs_dvd_natAbs.2 ((CharP.intCast_eq_intCast _ p).1 h).dvd
  fin_cases i <;> fin_cases j <;> simp [aux_sym_1186] at hd ⊢ <;>
    (try have := Nat.le_of_dvd (by omega) hd) <;> omega

variable [W.IsDense]
theorem nnreal_eq_of_zmod_lem_4 [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    (hE : AuxNs2909 E) (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v)) (α : ℝ≥0) (s : ℤ) :
    aux_sym_5944 p c (fun v => α • aux_sym_9505 W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • aux_sym_9505 W E ⊞₂ aux_sym_5944 p c y s := by
  obtain ⟨B, hB, h_step_10233⟩ := AuxNs2909.aux_lem_17258 hE hi
  have hk : ∀ v, aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) (y v) := fun v => aux_sym_788.aux_lem_1993 ((hy v).aux_sym_90 h_step_10233)
  have hswap : (fun v => α • aux_sym_9505 W E ⊞₂ y v) = fun v => y v ⊞₂ α • B.top W :=
    funext fun v => by rw [hB.top, aux_sym_7494]
  rw [hswap, aux_sym_7494 _ (aux_sym_5944 p c y s), ← hB.top]; exact nnreal_eq_lem_75 p hc B.aux_sym_2786 hk α s

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
