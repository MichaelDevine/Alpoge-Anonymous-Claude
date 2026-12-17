module

public import Proofs.Finset.FinsetMod15
public import Proofs.Topology.PrimeFilterExpLe4
import Proofs.Measure.MeasureIntegrableIntegralLe40
import Proofs.Finset.ExpLogFinset11

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs4959
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  {I : Finset auxDef_9505} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem aux_eq_lem_10506 (s : aux_sym_10109 auxDef_9505 ρ κ) (j : ℕ) : aux_sym_2735 s I E j = fun v a => finsetDef_121 s I E j v a.1 := by
  funext v a
  rcases v with (_ | _) | _ <;> rcases a with ⟨_ | _, _⟩ <;> rfl

theorem aux_ne_zero_lem_342 [Nonempty ρ] {s : aux_sym_10109 auxDef_9505 ρ κ} {Q : aux_sym_1917 auxDef_9505 → Prop} (hs : s.AuxNs91 Q) {j : ℕ}
    (hj : #I ≤ j) :
    aux_sym_2084 s I E j ≠ 0 := by
  intro h0
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := aux_sym_8238.aux_nonempty_lem hj
  have := congrFun h0 (aux_sym_3773 s I E j r i ω)
  rw [aux_eq_lem_7946, hi r] at this
  simp at this

theorem aux_lem_6884 (s : aux_sym_10109 auxDef_9505 ρ κ) (j : ℕ) : Integral (aux_sym_2084 s I E j) :=
  aux_lem_27102

theorem sum_eq_lem_726 {s : aux_sym_10109 auxDef_9505 ρ κ} {j n : ℕ} {τ} (h : aux_sym_1848 s I E j n τ ≠ 0) :
    ∑ i, auxDef_4518 τ i = n ∧ ∑ r, auxDef_1875 τ r = n := by
  obtain ⟨r, i, -, ho⟩ := aux_exists_lem_334 h
  exact ⟨by rw [← ho.aux_sym_139, sum_eq_lem_363], by rw [← ho.row, sum_eq_lem_363]⟩

private def aux_sym_1745 (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem le_of_finset_lem_143 (E : Finset ℝ) : 0 ≤ aux_sym_1745 E :=
  sum_nonneg fun e _ => abs_nonneg e

private theorem aux_le_lem_4703 {e : ℝ} (he : e ∈ E) : e ≤ aux_sym_1745 E :=
  (le_abs_self e).trans (single_le_sum (f := fun e => |e|) (fun e _ => abs_nonneg e) he)

theorem aux_le_lem_1295 (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.aux_sym_9435 (finsetDef_206 E j L) ∧ Flat.aux_sym_9435 (finsetDef_206 E j L) ≤ L + K * aux_sym_197 j := by
  refine ⟨Real.pi * aux_sym_1745 E, fun j L hL => ?_⟩
  have hw : 0 ≤ aux_sym_197 j := Real.sqrt_nonneg _
  have hδ := mul_nonneg (le_of_finset_lem_143 E) hw
  have h_step_50906 : dist (0 : AuxNs119) !₂[0, L] = L := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq hL]
  have hp := dist_eq_lem_102 (0 : AuxNs119) !₂[0, L]
  rw [aux_eq_lem_11216, h_step_50906] at hp
  rw [aux_eq_lem_11216]
  refine ⟨h_step_50906.symm.le.trans (dist_le_lem_373 (Set.finite_range _).isBounded ⟨.inl false, rfl⟩
    ⟨.inl true, rfl⟩), ?_⟩
  have := le_of_dist_lem_14 (K := Set.range (finsetDef_206 E j L))
    (Set.finite_range ![0, !₂[0, L]]).isBounded hδ ?_
  · linarith
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨_, ⟨0, rfl⟩, by simpa [finsetDef_206] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [finsetDef_206] using hδ⟩
  · refine ⟨_, ⟨0, rfl⟩, ?_⟩
    simpa [finsetDef_206, EuclideanSpace.norm_eq, Fin.sum_univ_two, 
      Real.sqrt_sq (mul_nonneg (hE e e.2).le hw)] using
      mul_le_mul_of_nonneg_right (aux_le_lem_4703 e.2) hw

section aux_sym_5639
variable {s : aux_sym_10109 auxDef_9505 ρ κ} {j n : ℕ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

private theorem aux_lem_4117 (hs : s.AuxNs91 (aux_sym_141 I E)) (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    AuxNs3525 (aux_sym_1848 s I E j n τ) (fun e : E => e * aux_sym_197 j) (aux_sym_1745 E * aux_sym_197 j)
      (subgroupDef_16 (aux_sym_1848 s I E j n τ)) (auxDef_11432 _) := by
  obtain ⟨-, i, -, -⟩ := aux_exists_lem_334 h
  exact aux_lem_17154 (fun c => (hs.1 c).2.1.mono) (le_of_finset_lem_143 E)
    (fun e he => ⟨((hs.1 (i ⟨0, hn⟩)).2.2.1 e he).le, aux_le_lem_4703 he⟩) h

private theorem log_card_le_lem_101 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl false) ≤
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) := by
  linarith [log_card_le_lem_104 hn h, aux_le_lem_2073 h]

private def logFinsetCardDef_7 (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset auxDef_9505) (E : Finset ℝ) : ℝ :=
  aux_sym_1745 E ^ 2 * (2 * (Real.log (Fintype.card (aux_decl_75 I)) + Real.log (Fintype.card ρ) +
    Real.log (Fintype.card κ)))

private theorem aux_le_lem_7075 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) (b : Bool) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl b) * (aux_sym_1745 E * aux_sym_197 j) ^ 2 ≤ logFinsetCardDef_7 ρ κ I E * n := by
  have h1 := Real.log_natCast_nonneg (Fintype.card ρ)
  have h2 := Real.log_natCast_nonneg (Fintype.card κ)
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have hL : logDef_80 (aux_sym_1848 s I E j n τ) (.inl b) ≤
      n * (aux_sym_2064 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    cases b
    · linarith [log_card_le_lem_104 hn h, mul_nonneg hn' h1]
    · linarith [log_card_le_lem_126 hn h, mul_nonneg hn' h2]
  have hc : 0 ≤ (n : ℝ) * aux_sym_1745 E ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (log_card_le_of_finset_lem_14 I j) hc
  have h4 := mul_le_mul_of_nonneg_left (aux_le_lem_5365 j) (mul_nonneg hc (add_nonneg h1 h2))
  have h5 := mul_le_mul_of_nonneg_right hL (sq_nonneg (aux_sym_1745 E * aux_sym_197 j))
  unfold logFinsetCardDef_7
  linarith

private theorem log_card_le_lem_71 (hs : s.AuxNs91 (aux_sym_141 I E)) (hn : 0 < n)
    (h : aux_sym_1848 s I E j n τ ≠ 0) :
    integralISupDef (aux_sym_1848 s I E j n τ) (fun e : E => e * aux_sym_197 j) ≤
      ∑ c, auxDef_4518 τ c * integralFinsetDef_2 (s.x c) I j + aux_sym_1745 E * Real.log (Fintype.card κ) * n :=
  log_card_le_lem_3 (fun c => (hs.1 c).2.1) (le_of_finset_lem_143 E) (fun _ he => aux_le_lem_4703 he) hn h

private theorem log_card_ne_zero_lem_3 (hs : s.AuxNs91 (aux_sym_141 I E)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → aux_sym_1848 s I E j n τ ≠ 0 →
    n * L * (aux_sym_2064 I j + Real.log (Fintype.card ρ)) + ∑ i, auxDef_4518 τ i * integralFinsetDef_2 (s.x i) I j - D ≤ f →
    AuxNs5263 (aux_sym_1848 s I E j n τ) (finsetDef_206 E j L) (f - 1)
      (logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) - K * (D + n) / L) := by
  have hc := Real.log_natCast_nonneg (Fintype.card κ)
  have hM := le_of_finset_lem_143 E
  have hQ : 0 ≤ logFinsetCardDef_7 ρ κ I E := by unfold logFinsetCardDef_7; positivity
  have h_step_22929 := mul_nonneg hM hc
  refine ⟨4 * (1 + aux_sym_1745 E * Real.log (Fintype.card κ) + Real.log (Fintype.card κ) +
    logFinsetCardDef_7 ρ κ I E), by linarith, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h_step_7003 := (aux_lem_4117 hs hn h).aux_sym_8070 (D := D + aux_sym_1745 E * Real.log (Fintype.card κ) * n + 1)
    (δ := n * Real.log (Fintype.card κ)) (Q := logFinsetCardDef_7 ρ κ I E * n) hL
    (by nlinarith [mul_nonneg h_step_22929 (Nat.cast_nonneg (α := ℝ) n)]) (by positivity) (log_card_le_lem_101 hn h)
    (aux_le_lem_7075 hn h)
  rw [← eq_of_finset_lem_378 E j L] at h_step_7003
  have h2 := mul_le_mul_of_nonneg_left (log_card_le_lem_126 hn h) (by linarith : (0 : ℝ) ≤ L)
  have h3 := log_card_le_lem_71 hs hn h
  intro G hG A _ _ _ k
  refine le_trans ?_ (h_step_7003 G (by linarith) A k)
  gcongr _ + (_ - ?_ / _) * _
  all_goals nlinarith [aux_sym_7701 k, mul_nonneg h_step_22929 hD, mul_nonneg hc hD, mul_nonneg hQ hD]

end aux_sym_5639

theorem sum_ne_zero_lem_5 {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) :
    ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → aux_sym_1848 s I E j n τ ≠ 0 →
    G.val (aux_sym_2072 (aux_sym_1848 s I E j n τ) (finsetDef_206 E j L)) ≤
      n * L * (aux_sym_2064 I j + ∑ r, Real.negMulLog (auxDef_1875 τ r / n)) +
        ∑ i, auxDef_4518 τ i * integralFinsetDef_2 (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + aux_sym_1745 E * Real.log (Fintype.card κ) +
    logFinsetCardDef_7 ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  have h1 := (aux_lem_4117 hs hn h).aux_le_lem_7014 G hL
  rw [← eq_of_finset_lem_378 E j L] at h1
  have h2 := mul_le_mul_of_nonneg_left (sum_le_lem_63 hn h) (by linarith : (0 : ℝ) ≤ L)
  linarith [log_card_le_lem_101 hn h, log_card_le_lem_71 hs hn h, aux_le_lem_7075 hn h false]

open Classical in
private theorem log_sum_le_of_prime_lem_12 (C : MinimalFlatLiouvilleBundle) {E : Type} [Fintype E] [DecidableEq E]
    {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    {y : Bool ⊕ E → AuxNs119} {j h : ℝ} (hj : 0 ≤ j) (hy : 0 < Flat.aux_sym_9435 y)
    (h_step_7003 : AuxNs5263 T y (C.F.val (aux_sym_2072 T y) - 1) (logDef_80 T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (aux_sym_2072 T y) - auxDef_11726 C.F.toAuxStruct18 ℓ (Flat.aux_sym_9435 y) T y) ≤ h + j :=
  log_sum_le_of_prime_lem_5 C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    (fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩) one_pos hj le_rfl hy h_step_7003
    (fun a => hh a _ fun _ hx => (mem_filter.1 hx).2) S hS

theorem prime_log_ne_zero_lem (C : MinimalFlatLiouvilleBundle) {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → aux_sym_1848 s I E j n τ ≠ 0 →
      n * L * (aux_sym_2064 I j + Real.log (Fintype.card ρ)) + ∑ i, auxDef_4518 τ i * integralFinsetDef_2 (s.x i) I j - D ≤
        C.F.val (aux_sym_2072 (aux_sym_1848 s I E j n τ) (finsetDef_206 E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = auxDef_1875 τ r) ∧
        (∀ i, ∑ r, π r i = auxDef_4518 τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (aux_sym_2072 (aux_sym_1848 s I E j n τ) (finsetDef_206 E j L)) -
          auxDef_11726 C.F.toAuxStruct18 ℓ (Flat.aux_sym_9435 (finsetDef_206 E j L)) (aux_sym_1848 s I E j n τ) (finsetDef_206 E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (auxDef_1875 τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK0, hK⟩ := log_card_ne_zero_lem_3 hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r₀, i₀, ho, hb⟩ := exp_log_le_lem_50 hn h
  have aux_sym_10077 (r : ρ) : ∑ i, aux_sym_9001 r₀ i₀ r i = auxDef_1875 τ r :=
    (sum_eq_lem_28 r₀ i₀ r).trans (congrFun ho.row r)
  refine ⟨aux_sym_9001 r₀ i₀, fun r i aux_sym_6589 => aux_iff_lem_435.2 fun k hk hik => ho.ne k (hk ▸ hik ▸ aux_sym_6589),
    aux_sym_10077, fun i => (sum_eq_lem_30 r₀ i₀ i).trans (congrFun ho.aux_sym_139 i), fun S hS => ?_⟩
  obtain ⟨_, hV⟩ := aux_le_lem_1295 fun e he => (hs.1 (i₀ ⟨0, hn⟩)).2.2.1 e he
  have h_step_14704 : (0 : ℝ) < L := by linarith
  have h_step_30864 := add_nonneg hD n.cast_nonneg
  have h1 := log_sum_le_of_prime_lem_12 C aux_lem_31506 h (div_nonneg (mul_nonneg hK0 h_step_30864) h_step_14704.le)
    (by linarith [(hV j L h_step_14704.le).1]) (hK j n L D _ τ hL hn hD h hf) hb S hS
  simp only [logSumDef_17, auxDef_2940, aux_sym_10077] at h1
  simp only [add_mul, add_div]
  linarith [mul_nonneg hK0 (Real.log_nonneg (by simp : (1 : ℝ) ≤ n + 1)),
    div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ρ * Fintype.card κ) h_step_30864) h_step_14704.le]

end aux_sym_4249.AuxNs65
