module

public import Proofs.Finset.FinsetMod15
public import Proofs.Topology.PrimeFilterExpLe
import Proofs.Measure.MeasureIntegrableIntegralLe7
import Proofs.Finset.ExpLogFinset4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs4959
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset auxDef_9505} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem aux_eq_lem_10506 (s : aux_sym_10109 auxDef_9505 ρ κ) (j : ℕ) : aux_sym_2735 s I E j = fun v a => finsetDef_121 s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl

theorem aux_ne_zero_lem_342 [Nonempty ρ] {s : aux_sym_10109 auxDef_9505 ρ κ} {Q : aux_sym_1917 auxDef_9505 → Prop} (hs : s.AuxNs91 Q) {j : ℕ} (hj : #I ≤ j) :
    aux_sym_2084 s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := aux_sym_8238.aux_nonempty_lem hj
  refine Function.ne_iff.2 ⟨aux_sym_3773 s I E j r i ω, ?_⟩
  simp [aux_eq_lem_7946, hi]

theorem aux_lem_6884 (s : aux_sym_10109 auxDef_9505 ρ κ) (j : ℕ) : Integral (aux_sym_2084 s I E j) := aux_lem_27102

theorem sum_eq_lem_726 {s : aux_sym_10109 auxDef_9505 ρ κ} {j n : ℕ} {τ} (h : aux_sym_1848 s I E j n τ ≠ 0) :
    ∑ i, auxDef_4518 τ i = n ∧ ∑ r, auxDef_1875 τ r = n := by
  obtain ⟨r, i, -, ho⟩ := aux_exists_lem_334 h
  exact ⟨ho.aux_sym_139 ▸ sum_eq_lem_363 i, ho.row ▸ sum_eq_lem_363 r⟩

private def aux_sym_1745 (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem le_of_finset_lem_143 (E : Finset ℝ) : 0 ≤ aux_sym_1745 E := sum_nonneg fun _ _ => abs_nonneg _

private theorem aux_le_lem_4703 {e : ℝ} (he : e ∈ E) : e ≤ aux_sym_1745 E :=
  (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)

theorem aux_le_lem_1295 (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.aux_sym_9435 (finsetDef_206 E j L) ∧ Flat.aux_sym_9435 (finsetDef_206 E j L) ≤ L + K * aux_sym_197 j := by
  refine ⟨Real.pi * aux_sym_1745 E, fun j L hL => ?_⟩
  have hd : dist (0 : AuxNs119) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (finsetDef_206 E j L)).isBounded
  have hδ : 0 ≤ aux_sym_1745 E * aux_sym_197 j := mul_nonneg (le_of_finset_lem_143 E) (aux_sym_6118 j).le
  rw [aux_eq_lem_11216]
  refine ⟨hd.ge.trans (dist_le_lem_373 hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := le_of_dist_lem_14 (K := Set.range (finsetDef_206 E j L)) (Set.finite_range ![(0 : AuxNs119), !₂[0, L]]).isBounded hδ ?_
  · rwa [← aux_eq_lem_11216 ![(0 : AuxNs119), !₂[0, L]], dist_eq_lem_102, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [finsetDef_206] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [finsetDef_206] using hδ⟩
  · have he : 0 ≤ e * aux_sym_197 j := mul_nonneg (hE e e.2).le (aux_sym_6118 j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (aux_le_lem_4703 e.2) (aux_sym_6118 j).le)⟩
    simp [finsetDef_206, EuclideanSpace.norm_eq, Real.sqrt_sq he]

section aux_sym_5639
variable {s : aux_sym_10109 auxDef_9505 ρ κ} {j n : ℕ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

private theorem aux_lem_4117 (hs : s.AuxNs91 (aux_sym_141 I E)) (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    AuxNs3525 (aux_sym_1848 s I E j n τ) (fun e : E => e * aux_sym_197 j) (aux_sym_1745 E * aux_sym_197 j)
      (subgroupDef_16 (aux_sym_1848 s I E j n τ)) (auxDef_11432 _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := aux_nonempty_lem_77 hn h
  exact aux_lem_17154 (fun c => (hs.1 c).2.1.mono) (le_of_finset_lem_143 E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, aux_le_lem_4703 he⟩) h

private theorem log_card_le_lem_101 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) : logDef_80 (aux_sym_1848 s I E j n τ) (.inl false) ≤
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) :=
  (log_card_le_lem_104 hn h).trans (add_le_add_left (aux_le_lem_2073 h) _)

private def logFinsetCardDef_7 (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset auxDef_9505) (E : Finset ℝ) : ℝ :=
  aux_sym_1745 E ^ 2 * (2 * (Real.log (Fintype.card (aux_decl_75 I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)))

private theorem aux_le_lem_8207 : 0 ≤ logFinsetCardDef_7 ρ κ I E := by
  unfold logFinsetCardDef_7
  positivity

private theorem aux_le_lem_7075 (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) (b : Bool) :
    logDef_80 (aux_sym_1848 s I E j n τ) (.inl b) * (aux_sym_1745 E * aux_sym_197 j) ^ 2 ≤ logFinsetCardDef_7 ρ κ I E * n := by
  have hρ : 0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1 : logDef_80 (aux_sym_1848 s I E j n τ) (.inl b) ≤
      n * (aux_sym_2064 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [log_card_le_lem_104 hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [log_card_le_lem_126 hn h, mul_nonneg n.cast_nonneg hκ]
  have h2 : (aux_sym_2064 I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) * aux_sym_197 j ^ 2 ≤
      2 * (Real.log (Fintype.card (aux_decl_75 I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)) := by
    linarith [log_card_le_of_finset_lem_14 I j, mul_le_mul_of_nonneg_left (aux_le_lem_5365 j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (aux_sym_1745 E)))
  rw [logFinsetCardDef_7]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (aux_sym_1745 E * aux_sym_197 j))]

private theorem log_card_le_lem_71 (hs : s.AuxNs91 (aux_sym_141 I E)) (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    integralISupDef (aux_sym_1848 s I E j n τ) (fun e : E => e * aux_sym_197 j) ≤
      ∑ c, auxDef_4518 τ c * integralFinsetDef_2 (s.x c) I j + aux_sym_1745 E * Real.log (Fintype.card κ) * n :=
  log_card_le_lem_3 (fun c => (hs.1 c).2.1) (le_of_finset_lem_143 E) (fun _ => aux_le_lem_4703) hn h

private theorem log_card_ne_zero_lem_3 (hs : s.AuxNs91 (aux_sym_141 I E)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → aux_sym_1848 s I E j n τ ≠ 0 →
    n * L * (aux_sym_2064 I j + Real.log (Fintype.card ρ)) + ∑ i, auxDef_4518 τ i * integralFinsetDef_2 (s.x i) I j - D ≤ f →
    AuxNs5263 (aux_sym_1848 s I E j n τ) (finsetDef_206 E j L) (f - 1)
      (logDef_80 (aux_sym_1848 s I E j n τ) (.inl true) - K * (D + n) / L) := by
  set c := Real.log (Fintype.card κ)
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have h_step_22929 : 0 ≤ aux_sym_1745 E * c := mul_nonneg (le_of_finset_lem_143 E) hc
  have hq := aux_le_lem_8207 (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4 * (1 + (aux_sym_1745 E * c + c + logFinsetCardDef_7 ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h_step_7003 := (aux_lem_4117 hs hn h).aux_sym_8070 (D := D + aux_sym_1745 E * c * n + 1) hL (by positivity) (by positivity)
    (log_card_le_lem_101 hn h) (aux_le_lem_7075 hn h)
  rw [← eq_of_finset_lem_378] at h_step_7003
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (log_card_le_lem_126 hn h) (by linarith : 0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (aux_sym_7701 k)) _)
    (h_step_7003 G (by linarith [log_card_le_lem_71 hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg h_step_22929 hc) hq)]

end aux_sym_5639

theorem sum_ne_zero_lem_5 {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) : ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → aux_sym_1848 s I E j n τ ≠ 0 →
    G.val (aux_sym_2072 (aux_sym_1848 s I E j n τ) (finsetDef_206 E j L)) ≤
      n * L * (aux_sym_2064 I j + ∑ r, Real.negMulLog (auxDef_1875 τ r / n)) +
        ∑ i, auxDef_4518 τ i * integralFinsetDef_2 (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + aux_sym_1745 E * Real.log (Fintype.card κ) + logFinsetCardDef_7 ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [eq_of_finset_lem_378]
  linarith [(aux_lem_4117 hs hn h).aux_le_lem_7014 G hL, log_card_le_lem_101 hn h, log_card_le_lem_71 hs hn h,
    aux_le_lem_7075 hn h false, mul_le_mul_of_nonneg_left (sum_le_lem_63 hn h) (zero_le_one.trans hL)]

open Classical in
private theorem log_sum_le_of_prime_lem_12 (C : MinimalFlatLiouvilleBundle) {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) {y : Bool ⊕ E → AuxNs119} {j h : ℝ}
    (hj : 0 ≤ j) (hy : 0 < Flat.aux_sym_9435 y) (h_step_7003 : AuxNs5263 T y (C.F.val (aux_sym_2072 T y) - 1) (logDef_80 T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (aux_sym_2072 T y) - auxDef_11726 C.F.toAuxStruct18 ℓ (Flat.aux_sym_9435 y) T y) ≤ h + j :=
  log_sum_le_of_prime_lem_5 C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy h_step_7003 (fun a => hh a _ (by simp)) S hS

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
  obtain ⟨K, hK, h_step_7003⟩ := log_card_ne_zero_lem_3 hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, aux_sym_10077⟩ := exp_log_le_lem_50 hn h
  have hν (a : ρ) : ∑ c, aux_sym_9001 r i a c = auxDef_1875 τ a := (sum_eq_lem_28 r i a).trans (congrFun ho.row a)
  refine ⟨aux_sym_9001 r i, fun a c h0 => aux_iff_lem_435.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (sum_eq_lem_30 r i c).trans (congrFun ho.aux_sym_139 c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := aux_nonempty_lem_77 hn h
  obtain ⟨_, hV⟩ := aux_le_lem_1295 (hs.1 c).2.2.1
  have h_step_14704 : 0 < L := by linarith
  have hA := log_sum_le_of_prime_lem_12 C aux_lem_31506 h (by positivity) (h_step_14704.trans_le (hV j L h_step_14704.le).1)
    (h_step_7003 j n L D _ τ hL hn hD h hf) aux_sym_10077 S hS
  have aux_sym_5417 : 0 ≤ K * Real.log (n + 1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have h_step_12352 : 0 ≤ (Fintype.card ρ * Fintype.card κ : ℝ) * (D + n) / L := by positivity
  simp only [logSumDef_17, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith

end aux_sym_4249.AuxNs65
