module

public import Proofs.Matrix.MatrixTendstoEventually2
import Proofs.Matrix.MatrixPrimeTendstoLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs4245
variable {F : Flat} {I : Finset auxDef_9505} {E : Finset ℝ}

private theorem AuxNs6462.aux_lem_21516 (Φ : AuxNs6462 F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) : ∃ sh w, MatrixSumStruct2 s.v sh w ∧ sumDef_25 Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : Φ.q (s.aux_sym_2890 β) = 0 :=
      tendsto_nhds_unique (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_20595 hs β)) (by simp only [aux_eq_zero_lem_762, tendsto_const_nhds])
    have hs0 : Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h : ∀ᶠ p in auxDef_5681, ∃ x : ℕ × (finsetDef_450 E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      AuxNs103 (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ AuxNs2069 s.v x.2.1 x.2.2 := by
    filter_upwards [filter_le_lem_4 (eventually_le_lem_6 (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := aux_lem_25391 (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := aux_exists_lem_52 ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, h_step_45126, -⟩ := sum_lem_126 F hs Φ.Φ Φ.le Φ.q (fun β => Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_20595 hs β)) hx
  exact ⟨_, w, hw, h_step_45126⟩

private theorem aux_lem_26103 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : aux_sym_1917 auxDef_9505 → Prop}
    {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.AuxNs91 Q) (hs' : s'.AuxNs91 Q) : (s.aux_sym_39 s').AuxNs91 Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩

private theorem card_sum_eq_lem_27 {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} {sh w} (h : MatrixSumStruct2 (s.aux_sym_39 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r : ρ') (i : κ) : w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r : ρ) (i : κ') : w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r : ρ) : ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]

private theorem AuxNs6462.card_le_lem_46 (Φ : AuxNs6462 F I E) {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (c : ℝ)
    (hs : s.AuxNs91 (aux_sym_141 I E)) (hs' : s'.AuxNs91 (aux_sym_141 I E)) :
    Φ.q (s.aux_sym_39 s') + Fintype.card ρ * c ≤ Φ.q ((s.aux_sym_2890 fun i => s.β i + c).aux_sym_39 s') := by
  obtain ⟨sh, w, hw, h_step_45126⟩ := Φ.aux_lem_21516 (aux_lem_26103 hs hs')
  refine le_of_eq_of_le ?_ (h_step_45126 (Sum.elim (fun i => s.β i + c) s'.β))
  simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, ← sum_mul, card_sum_eq_lem_27 hw]

theorem AuxNs6462.aux_lem_5193 (Φ : AuxNs6462 F I E) : cardDef_49 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.card_le_lem_46 c hs hs')
  have h := Φ.card_le_lem_46 (-c) (aux_lem_20595 hs fun i => s.β i + c) hs'
  have e : ((s.aux_sym_2890 fun i => s.β i + c).aux_sym_2890 fun i => (s.aux_sym_2890 fun i => s.β i + c).β i + -c) = s := by
    simp [aux_sym_10109.aux_sym_2890]
  rw [e] at h
  linarith

theorem AuxNs6462.aux_sym_2672 (Φ : AuxNs6462 F I E) (Z : AuxNs3874 F) : auxDef_982 I E Φ.q (integralCardDef Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.tendsto_nhds_of_finset_lem_2 hs) ((Z.link s I E hs).mono_left filter_le_lem_4) ?_
  filter_upwards [filter_le_lem_4 (eventually_le_lem_6 (I := I))] with p hp
  exact aux_le_lem_8282 hs hp.2 _ (Φ.le p)

variable (C : MinimalFlatLiouvilleBundle) {ℓ : ℕ} (hℓ : ℓ.Prime)

def finsetDef_230 (E : Finset ℝ) (p : ℕ × ℕ) : AuxNs2581 (finsetDef_450 E) :=
  if h : 0 < Flat.aux_sym_9435 (finsetDef_206 E p.2 p.1) then C.auxDef_11981 hℓ _ h else auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1)

theorem aux_eq_lem_8607 (p : ℕ × ℕ) : (finsetDef_230 C hℓ E p).G = Flat.aux_sym_9435 (finsetDef_206 E p.2 p.1) := by
  unfold finsetDef_230; split_ifs
  · rfl
  · exact C.F.aux_eq_lem_6618 _

theorem eq_of_finset_lem_274 (p : ℕ × ℕ) (S : Finset (finsetDef_450 E)) :
    (finsetDef_230 C hℓ E p).g S = C.F.g fun v : S => finsetDef_206 E p.2 p.1 v := by
  unfold finsetDef_230; split_ifs <;> rfl

theorem aux_le_lem_1244 (p : ℕ × ℕ) {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (hT : Integral T)
    (h0 : T ≠ 0) : (finsetDef_230 C hℓ E p).val T ≤ C.F.val (aux_sym_2072 T (finsetDef_206 E p.2 p.1)) := by
  unfold finsetDef_230; split_ifs with h
  · exact aux_le_lem_8632 hℓ (C.F.aux_eq_lem_6618 _).le h (aux_sym_939 C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem aux_lt_lem_157 (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) : 0 < Flat.aux_sym_9435 (finsetDef_206 E j L) := by
  have h1 : F.g ![(0 : AuxNs119), !₂[0, L]] ≤ F.g (finsetDef_206 E j L) := F.aux_lem_22657 <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2 : 0 < dist (0 : AuxNs119) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.aux_sym_8423 _ _ ▸ h2).trans_le (h1.trans_eq (F.aux_eq_lem_6618 _))

private theorem aux_lem_33370 (p : ℕ × ℕ) (hp : 0 < p.1) {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) : (finsetDef_230 C hℓ E p).val T =
      auxDef_11726 C.F.toAuxStruct18 ℓ (Flat.aux_sym_9435 (finsetDef_206 E p.2 p.1)) T (finsetDef_206 E p.2 p.1) := by
  rw [finsetDef_230, dite_eq_left (aux_lt_lem_157 C.F p.2 (Nat.cast_pos.2 hp))]
  rfl

theorem aux_eq_lem_10208 (p : ℕ × ℕ) (hp : 0 < p.1) {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (finsetDef_230 C hℓ E p).val ((ℓ : ℚ) • T) = (finsetDef_230 C hℓ E p).val T - 1 := by
  have h := aux_lt_lem_157 (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [aux_lem_33370 C hℓ p hp, aux_lem_33370 C hℓ p hp]
  exact aux_eq_lem_6289 hℓ (C.F.aux_eq_lem_6618 _).le h (aux_sym_939 C hℓ _ le_rfl h) h0

private theorem eventually_log_le_of_prime_lem (Z : AuxNs3874 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (ψ : ℕ → ℕ × ℕ → AuxNs2581 (finsetDef_450 E)) (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = finsetDef_230 C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in aux_sym_7389, ∃ x : ℕ × (finsetDef_450 E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (AuxNs103 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧ AuxNs2069 s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (logFinsetCardDef_15 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1)) s I p.2 p.1 -
          logFinsetCardDef_15 (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (matrixLogSumDef s.v (aux_sym_2922 x.2.2 x.1) - sumDef_23 (aux_sym_2922 x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := prime_log_le_lem_9 C hs (1 - integralCardDef Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [eventually_le_lem_6 (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ aux_sym_8976
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, aux_lem_33370 C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]

theorem eventually_le_lem_61 (Z : AuxNs3874 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ)
    (hs : s.AuxNs91 (aux_sym_141 I E)) : ∃ K : ℝ, ∀ᶠ p in aux_sym_7389, |logFinsetCardDef_15 (finsetDef_230 C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [aux_eq_zero_lem_762]⟩
  obtain ⟨K, hK⟩ := eventually_log_le_of_prime_lem C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => finsetDef_230 C hℓ E)
    fun aux_sym_3989 h => by obtain rfl := mem_singleton.1 h; rfl
  have aux_sym_5417 : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B : ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i : ℝ)|) + 1) + |K|
  refine ⟨|integralCardDef Z.F s| + 1 + |B / Real.log ℓ|, ?_⟩
  filter_upwards [hK, eventually_le_lem_6 (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL, hj⟩ aux_sym_8976 aux_sym_10764
  have h1 := aux_le_lem_8282 (ψ := auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1)) hs hj p.1 (aux_le_lem_1244 C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.aux_lem_30149 ht.pos ht.ne).aux_le_lem_10198 (Nat.cast_nonneg (Fintype.card ρ))
  have h3 : K / p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' aux_sym_5417).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B / Real.log ℓ), abs_nonneg (B / Real.log ℓ), le_abs_self (integralCardDef Z.F s),
      neg_abs_le (integralCardDef Z.F s)]

def finsetDef_350 (Z : AuxNs3874 C.F) (I : Finset auxDef_9505) (E : Finset ℝ) : AuxNs6462 C.F I E where
  Φ := finsetDef_230 C hℓ E
  aux_sym_6103 p _ := aux_eq_lem_8607 C hℓ p
  aux_sym_3134 := eq_of_finset_lem_274 C hℓ
  le := aux_le_lem_1244 C hℓ
  bdd := eventually_le_lem_61 C hℓ Z

open Classical in
def primeFinsetDef_3 (Z : AuxNs3874 C.F) (I : Finset auxDef_9505) (E : Finset ℝ) (ℓ : ℕ) : auxDef_6965 auxDef_9505 :=
  if h : ℓ.Prime then (finsetDef_350 C h Z I E).q else fun _ => 0

theorem aux_eq_lem_10191 (Z : AuxNs3874 C.F) : @primeFinsetDef_3 C Z I E ℓ = @AuxNs6462.q _ _ _ (finsetDef_350 C hℓ Z I E) := by
  funext ρ κ s
  simp only [primeFinsetDef_3, hℓ, dite_true]

theorem of_prime_finset_lem (Z : AuxNs3874 C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    logFinsetSumDef_16 I E (integralCardDef Z.F) P (primeFinsetDef_3 C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ : ℕ → ℕ × ℕ → AuxNs2581 (finsetDef_450 E) := fun ℓ p =>
    if h : ℓ.Prime then finsetDef_230 C h E p else auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1)
  have hψ (ℓ : ℕ) (h : ℓ ∈ P) : ψ ℓ = finsetDef_230 C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have aux_sym_5952 (β : κ → ℝ) := (Z.link _ I E (aux_lem_20595 hs β)).mono_left filter_le_lem_4
  have hlim : Tendsto (fun p : ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (logFinsetCardDef_15 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1)) s I p.2 p.1 - logFinsetCardDef_15 (ψ ℓ p) s I p.2 p.1)) auxDef_5681
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ * (integralCardDef Z.F s - primeFinsetDef_3 C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((aux_sym_5952 s.β).sub ?_).const_mul _
    rw [hψ ℓ h, aux_eq_lem_10191 C (hP ℓ h)]
    exact (finsetDef_350 C (hP ℓ h) Z I E).tendsto_nhds_of_finset_lem_2 hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : integralCardDef Z.F (s.aux_sym_2890 β) = 0 :=
      tendsto_nhds_unique (aux_sym_5952 β) (by simp only [aux_eq_zero_lem_762, tendsto_const_nhds])
    have hs0 : integralCardDef Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [aux_eq_zero_lem_762])]
    simpa [matrixLogSumDef] using hε.le
  obtain ⟨K, hK⟩ := eventually_log_le_of_prime_lem C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono filter_le_lem_4).choice
  obtain ⟨w, hw, h_step_45126, h_step_7159⟩ := sum_lem_126 C.F hs (fun p => auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (integralCardDef Z.F) aux_sym_5952 (hx.mono fun _ h => h.1)
  refine ⟨_, w, h_step_45126, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (h_step_7159.add (tendsto_nhds_lem_129 K)) (hx.mono fun _ h => h.2)
  linarith

end aux_sym_4249.AuxNs65
