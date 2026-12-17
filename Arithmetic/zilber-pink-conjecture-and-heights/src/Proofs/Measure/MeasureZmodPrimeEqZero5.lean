module
public import Proofs.Measure.MeasurableMeasureLinIndep2
public import Proofs.Measure.MeasureIntegrableIntegralEq79
public import Proofs.Topology.ZmodPrimeFilter22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4040
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_4249.aux_sym_1256.AuxNs5099

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

theorem aux_eq_zero_lem_1225 {n n' z : M.F} (h : aux_sym_10020.aux_sym_5591 n n' z) (h₁ : 0 ≤ aux_sym_6129 z n) (h₂ : 0 ≤ aux_sym_6129 z n') :
    aux_sym_6129 z n = 0 := by
  unfold aux_sym_10020.aux_sym_5591 at h; linarith

theorem aux_lem_29598 {n n' x y : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hx : aux_sym_10020.aux_sym_5591 n n' x) (hy : aux_sym_10020.aux_sym_5591 n n' y) :
    aux_sym_10020.aux_sym_5591 n n' (x ⊞₂ y) := by
  unfold aux_sym_10020.aux_sym_5591 at *
  have h0 : n ⊞₂ n' = 0 := hn
  have h1 := aux_lem_27896 (x ⊞₂ y) n n'
  rw [h0, aux_eq_zero_lem_235] at h1
  have h2 := aux_lem_27896 n x y
  have h3 := aux_lem_27896 n' x y
  rw [aux_sym_876 n x, aux_sym_876 n y, aux_sym_876 n (x ⊞₂ y)] at h2
  rw [aux_sym_876 n' x, aux_sym_876 n' y, aux_sym_876 n' (x ⊞₂ y)] at h3
  linarith

theorem aux_lem_26832 {n n' x : M.F} (hx : aux_sym_10020.aux_sym_5591 n n' x) (a : ℝ≥0) : aux_sym_10020.aux_sym_5591 n n' (a • x) := by
  unfold aux_sym_10020.aux_sym_5591 at *
  rw [aux_sym_1725, aux_sym_1725, ← mul_add, hx, mul_zero]


section AuxNs1909
variable (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) {y : M.F}
include hγ

theorem aux_lem_345 (s : OnePoint (ZMod p)) : ∃ t : OnePoint (ZMod p), t ≠ s := by
  by_cases hs : s = OnePoint.infty
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, Ne.symm hs⟩

theorem of_zmod_lem_86 {s t : OnePoint (ZMod p)} (h : t ≠ s) : aux_sym_6440.aux_sym_9799 (aux_sym_378 B γ s) (hyp B γ t) :=
  B.aux_sym_2786 hγ (of_zmod_lem_49 t) (aux_ne_zero_lem_268 h)

theorem AuxNs11.aux_lem_8692 (hy : AuxNs11 B γ y) (s : OnePoint (ZMod p)) : aux_sym_6129 y (aux_sym_378 B γ s) = 0 ∧ aux_sym_6129 y (hyp B γ s) = 0 := by
  obtain ⟨t, ht⟩ := aux_lem_345 hγ s
  have h1 := AuxNs11.aux_lem_6949 hγ hy ht
  have h2 := AuxNs11.aux_lem_6949 hγ hy (Ne.symm ht)
  exact ⟨aux_eq_zero_lem_1225 h1 (hy s).1 (hy t).2,
    by have := aux_eq_zero_lem_1225 h2 (hy t).1 (hy s).2; unfold aux_sym_10020.aux_sym_5591 at h2; linarith⟩

theorem AuxNs11.aux_lem_18995 (hy : AuxNs11 B γ y) : aux_sym_6129 y (V B γ) = 0 ∧ aux_sym_6129 y (V' B γ) = 0 := by
  have aux_sym_8036 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  obtain ⟨hV, hV'⟩ := aux_eq_lem_14929 B hγ aux_sym_8036
  have h1 := aux_lem_27896 y (aux_sym_378 B γ ((0 : ZMod p) : OnePoint (ZMod p))) (aux_sym_378 B γ OnePoint.infty)
  have h2 := aux_lem_27896 y (hyp B γ ((0 : ZMod p) : OnePoint (ZMod p))) (hyp B γ OnePoint.infty)
  rw [← hV] at h1; rw [← hV'] at h2
  have hp := AuxNs11.aux_lem_25996 hγ hy
  unfold aux_sym_10020.aux_sym_5591 at hp
  have a0 := hy ((0 : ZMod p) : OnePoint (ZMod p)); have a1 := hy OnePoint.infty
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]

variable {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F} (hz : ∀ v ∈ N, AuxNs11 B γ (z v))
include hz

theorem eq_zero_of_zmod_lem_23 (s u : OnePoint (ZMod p)) : aux_sym_6129 (aux_sym_312 p N z s) (aux_sym_378 B γ u) = 0 ∧ aux_sym_6129 (aux_sym_312 p N z s) (hyp B γ u) = 0 ∧
    aux_sym_6129 (aux_sym_312 p N z s) (V B γ) = 0 ∧ aux_sym_6129 (aux_sym_312 p N z s) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := aux_lem_345 hγ u
  have hlh : aux_sym_378 B γ u ⊞₂ hyp B γ t = 0 := of_zmod_lem_86 B hγ ht
  have h_step_26881 : aux_sym_378 B γ t ⊞₂ hyp B γ u = 0 := of_zmod_lem_86 B hγ (Ne.symm ht)
  have h_step_29830 : V B γ ⊞₂ V' B γ = 0 := aux_lem_27520 B hγ
  refine ⟨AuxNs1557.eq_zero_of_zmod_finset_lem_3 hlh (fun v aux_sym_6589 => ⟨(AuxNs11.aux_lem_8692 B hγ (hz v aux_sym_6589) u).1, (AuxNs11.aux_lem_8692 B hγ (hz v aux_sym_6589) t).2⟩) s,
    AuxNs1557.eq_zero_of_zmod_finset_lem_3 ((aux_sym_7494 _ _).trans h_step_26881) (fun v aux_sym_6589 => ⟨(AuxNs11.aux_lem_8692 B hγ (hz v aux_sym_6589) u).2,
      (AuxNs11.aux_lem_8692 B hγ (hz v aux_sym_6589) t).1⟩) s,
    AuxNs1557.eq_zero_of_zmod_finset_lem_3 h_step_29830 (fun v aux_sym_6589 => AuxNs11.aux_lem_18995 B hγ (hz v aux_sym_6589)) s,
    AuxNs1557.eq_zero_of_zmod_finset_lem_3 ((aux_sym_7494 _ _).trans h_step_29830) (fun v aux_sym_6589 => (AuxNs11.aux_lem_18995 B hγ (hz v aux_sym_6589)).symm) s⟩

end AuxNs1909


theorem sum_eq_of_zmod_nnreal_lem_2 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hk : ∀ v ∈ N, aux_sym_10020.aux_sym_5591 n n' (z v)) (c : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    aux_sym_312 p N (fun v => z v ⊞₂ c v • n) s = aux_sym_312 p N z s ⊞₂ (∑ v ∈ N, c v) • n := by
  unfold aux_sym_312
  have h := AuxNs4096.AuxNs396.eq_of_nnreal_lem_266 (p := p) (N := N.map (aux_sym_138 p)) (z := fun u => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) u)) hn
    (by intro u hu; obtain ⟨v, aux_sym_6589, rfl⟩ := Finset.mem_map.1 hu; simpa using hk v aux_sym_6589)
    (fun u => c (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) u)) (aux_sym_138 p s)
  rw [h, Finset.sum_map]
  simp

section AuxNs4689
variable (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
include hγ

theorem aux_eq_zero_lem_183 {z : M.F} {u t : OnePoint (ZMod p)} (ht : t ≠ u) (hl : aux_sym_6129 z (aux_sym_378 B γ u) = 0)
    (hh : aux_sym_6129 z (hyp B γ u) = 0) (hl' : aux_sym_6129 z (aux_sym_378 B γ t) = 0) (hh' : aux_sym_6129 z (hyp B γ t) = 0) : aux_sym_6129 z (aux_sym_9018 B γ u) = 0 := by
  have e1 : 0 ≤ aux_sym_6129 z (aux_sym_9018 B γ u) := by
    unfold aux_sym_9018; rw [eq_of_nnreal_lem_359]
    have := aux_lem_27896 z (aux_sym_378 B γ u) (hyp B γ u); exact mul_nonneg (by positivity) (by linarith)
  have e2 : 0 ≤ aux_sym_6129 z (aux_sym_9018 B γ t) := by
    unfold aux_sym_9018; rw [eq_of_nnreal_lem_359]
    have := aux_lem_27896 z (aux_sym_378 B γ t) (hyp B γ t); exact mul_nonneg (by positivity) (by linarith)
  have h0 : aux_sym_9018 B γ u ⊞₂ aux_sym_9018 B γ t = 0 := aux_lem_10419 B hγ (Ne.symm ht)
  have aux_sym_7858 := aux_lem_27896 z (aux_sym_9018 B γ u) (aux_sym_9018 B γ t)
  rw [h0, aux_eq_zero_lem_235] at aux_sym_7858
  linarith

theorem aux_eq_zero_lem_525 (u : OnePoint (ZMod p)) : aux_sym_6129 (aux_sym_9018 B γ u) (V B γ) = 0 ∧ aux_sym_6129 (aux_sym_9018 B γ u) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := aux_lem_345 hγ u
  obtain ⟨hV, hV'⟩ := aux_eq_lem_14929 B hγ (Ne.symm ht)
  have aux_sym_5649 := (aux_lem_25996 B hγ hγ u).1
  unfold aux_sym_10020.aux_sym_5591 at aux_sym_5649
  have h_step_16471 := integral_eq_lem_20 B hγ hγ u u
  have h_step_11258 := integral_eq_lem_23 B hγ hγ t u
  have h_step_44782 := integral_eq_lem_23 B hγ hγ u u
  have h_step_35788 := integral_eq_lem_23 B hγ hγ u t
  have h_step_21538 := integral_eq_lem_10 B hγ hγ u u
  have h_step_12866 := integral_eq_lem_10 B hγ hγ u t
  have h_step_28839 := integral_eq_lem_20 B hγ hγ u t
  simp only [if_true, ↓reduceIte, if_neg ht, if_neg (Ne.symm ht)] at h_step_16471 h_step_11258 h_step_44782 h_step_35788 h_step_21538 h_step_12866 h_step_28839
  have a1 : 0 ≤ aux_sym_6129 (aux_sym_9018 B γ u) (V B γ) := by
    rw [aux_sym_876]; unfold aux_sym_9018; rw [eq_of_nnreal_lem_359]
    have aux_sym_8407 := aux_lem_27896 (V B γ) (aux_sym_378 B γ u) (hyp B γ u)
    have aux_sym_6691 := aux_lem_27896 (hyp B γ u) (aux_sym_378 B γ u) (aux_sym_378 B γ t)
    rw [← hV] at aux_sym_6691
    have aux_sym_5404 := aux_lem_27896 (aux_sym_378 B γ u) (aux_sym_378 B γ u) (aux_sym_378 B γ t)
    rw [← hV] at aux_sym_5404
    rw [aux_sym_876 (V B γ) (aux_sym_378 B γ u), aux_sym_876 (V B γ) (hyp B γ u)] at aux_sym_8407
    rw [aux_sym_876 (hyp B γ u) (aux_sym_378 B γ u), aux_sym_876 (hyp B γ u) (aux_sym_378 B γ t)] at aux_sym_6691
    have : 0 ≤ aux_sym_6129 (V B γ) (aux_sym_378 B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  have a2 : 0 ≤ aux_sym_6129 (aux_sym_9018 B γ u) (V' B γ) := by
    rw [aux_sym_876]; unfold aux_sym_9018; rw [eq_of_nnreal_lem_359]
    have aux_sym_8407 := aux_lem_27896 (V' B γ) (aux_sym_378 B γ u) (hyp B γ u)
    have aux_sym_6691 := aux_lem_27896 (aux_sym_378 B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at aux_sym_6691
    have aux_sym_5404 := aux_lem_27896 (hyp B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at aux_sym_5404
    rw [aux_sym_876 (V' B γ) (aux_sym_378 B γ u), aux_sym_876 (V' B γ) (hyp B γ u)] at aux_sym_8407
    have : 0 ≤ aux_sym_6129 (V' B γ) (aux_sym_378 B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  constructor <;> linarith

end AuxNs4689

end aux_sym_9833.Cone.AuxNs4040
