module
public import Proofs.Metric.DistLogNnreal11
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Measure.MeasureIntegrableIntegralLe53
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasureFilterDistLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

section Arith
variable {A : aux_sym_279} (d : AuxNs273 A)

theorem aux_eq_lem_11219 (ν : aux_sym_279.AuxNs3 A) (y : A.M.F) : d.aux_sym_7532 ν y = d.D y - aux_sym_2836 ν y := rfl

theorem aux_eq_lem_2794 (y : A.M.F) : d.D y.aux_sym_2728 = d.D y := by
  have h := d.aux_sym_2338 1 (-y.aux_sym_181) y
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [aux_sym_6440.aux_sym_2728]
  exact h

theorem aux_eq_lem_15737 (ν : aux_sym_279.AuxNs3 A) (y : A.M.F) : aux_sym_2836 ν y.aux_sym_2728 = aux_sym_2836 ν y := by
  unfold aux_sym_2836
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := (A.pl ℓ).aux_sym_1544 1 (-y.aux_sym_181) y (ν.n ℓ)
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [aux_sym_6440.aux_sym_2728, h]

theorem aux_eq_lem_16173 (ν : aux_sym_279.AuxNs3 A) (y : A.M.F) : d.aux_sym_7532 ν y.aux_sym_2728 = d.aux_sym_7532 ν y := by
  rw [aux_eq_lem_11219, aux_eq_lem_11219, aux_eq_lem_2794, aux_eq_lem_15737]

theorem aux_le_lem_9430 (ν : aux_sym_279.AuxNs3 A) : 0 ≤ distSumDef ν :=
  Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) dist_nonneg

theorem dist_le_lem_314 (ν : aux_sym_279.AuxNs3 A) (y y' : A.M.F) :
    |aux_sym_2836 ν y - aux_sym_2836 ν y'| ≤ dist y y' * distSumDef ν := by
  unfold aux_sym_2836 distSumDef
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  have aux_sym_5417 : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have key := ((A.pl ℓ).dist_nnreal_eq_zero_lem y y').2.2.2.2 (ν.n ℓ) AuxNs423.o (ν.aux_sym_10069 ℓ) (A.pl ℓ).aux_eq_zero_lem_1065
  simp only [(A.pl ℓ).aux_eq_zero_lem_492, sub_zero] at key
  have hc : dist y.aux_sym_2728 y'.aux_sym_2728 ≤ dist y y' := aux_sym_6440.dist_le_lem_184 (aux_eq_lem_4943 A) y y'
  calc |Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) - Real.log ℓ * (A.pl ℓ).b y' (ν.n ℓ)|
      = Real.log ℓ * |(A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b y' (ν.n ℓ)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg aux_sym_5417]
    _ ≤ Real.log ℓ * (dist y y' * dist (ν.n ℓ) AuxNs423.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) aux_sym_5417
    _ = dist y y' * (Real.log ℓ * dist (ν.n ℓ) AuxNs423.o) := by ring

theorem dist_eq_lem_156 (y : A.M.F) : dist y.aux_sym_2728 y = |y.aux_sym_181| := by
  rw [dist_comm]
  exact AuxNs1028.AuxNs2793.dist_eq_lem_154 (aux_eq_lem_4943 A) y

theorem aux_eq_zero_lem_1700 (y : A.M.F) : y.aux_sym_2728.aux_sym_181 = 0 := aux_sym_6440.aux_eq_zero_lem_991 (aux_eq_lem_4943 A) y

theorem of_finset_lem_230 {σ : Type} (s : Finset σ) (p : σ → A.M.F) : (aux_sym_4518 s p).aux_sym_181 = ∑ i ∈ s, (p i).aux_sym_181 := by
  have key : ∀ l : List A.M.F, (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = (l.map aux_sym_6440.aux_sym_181).sum := by
    intro l
    induction l with
    | nil => simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_sym_6440.aux_eq_lem_2289, ih]
  unfold aux_sym_4518
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem aux_sym_4556 (ℓ : Nat.Primes) (n : A.X ℓ) : (A.pl ℓ).b 0 n = 0 := by
  have h := (A.pl ℓ).aux_sym_1544 0 0 (0 : A.M.F) n
  rw [aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_6440.aux_eq_lem_6083, NNReal.coe_zero, zero_mul] at h
  exact h

theorem aux_eq_zero_lem_1596 (ν : aux_sym_279.AuxNs3 A) : d.aux_sym_7532 ν 0 = 0 := by
  rw [aux_eq_lem_11219, d.aux_lem_13119]
  simp [aux_sym_2836, aux_sym_4556]

end Arith

theorem AuxNs3783.mono' {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {δ R R' : ℝ} (h : AuxNs3783 y δ R) (hR : R ≤ R') :
    AuxNs3783 y δ R' := by
  have h' : aux_sym_740 y R' := aux_sym_740.mono ⟨h.2.1, h.2.2⟩ hR
  exact ⟨h.1, h'.1, h'.2⟩

variable (w : AuxNs1686)

theorem dist_le_lem_91 {x : w.A.M.F} {R B e δ : ℝ} (hx : w.aux_sym_49 x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.A.M.F, w.A.AuxNs1526 q ∧ AuxNs3783 q δ (R + 2) ∧ w.d.D q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.aux_sym_181| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, h_step_47938⟩ := hy.aux_decl_82 w.aux_sym_8186 hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], h_step_47938⟩

theorem log_list_le_lem {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.A.M.F, l.length ≤ N → (∀ q ∈ l, w.A.AuxNs1526 q ∧ AuxNs3783 q δ (R + 2)) →
      w.A.AuxNs1526 (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → AuxNs3783 (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : aux_sym_279.AuxNs3 w.A, w.d.aux_sym_7532 ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.d.aux_sym_7532 ν)).sum + l.length * (2000 * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨aux_sym_279.AuxNs1526.aux_sym_256, fun h => absurd rfl h, fun ν => ?_⟩
    simp [aux_eq_zero_lem_1596]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have aux_sym_6639 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · subst hnil
      refine ⟨by simpa using hx.1, fun _ => by simpa using hx.2, fun ν => ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, aux_sym_4274, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons, List.length_nil]
      push_cast
      linarith
    · have hm := hl.2.1 hnil
      have h_step_48586 : (l.length : ℝ) * (R + 2) ≤ S := by
        rw [hS]
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith
      refine ⟨hx.1.box hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := AuxNs3783.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.d.log_le_lem_594 ν w.aux_sym_8186.box hδ (by linarith) hx.1 hl.1 (AuxNs3783.mono' hx.2 aux_sym_6639) (AuxNs3783.mono' hm h_step_48586)
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end aux_sym_9833
