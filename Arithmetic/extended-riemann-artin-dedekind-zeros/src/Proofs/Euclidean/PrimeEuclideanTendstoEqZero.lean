module

public import Proofs.Matrix.MatrixTendstoEventually11
import Proofs.Matrix.MatrixPrimeTendstoLe2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs4245
variable {F : Flat} {I : Finset auxDef_9505} {E : Finset ℝ}

private theorem eq_zero_of_tendsto_nhds_lem {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {l : Filter (ℕ × ℕ)}
    [l.NeBot] {φ : ℕ × ℕ → AuxNs2581 (finsetDef_450 E)} {s : aux_sym_10109 auxDef_9505 ρ κ} {a : ℝ}
    (h : Tendsto (fun p => logFinsetCardDef_15 (φ p) s I p.2 p.1) l (𝓝 a)) : a = 0 :=
  tendsto_nhds_unique h (by simp only [aux_eq_zero_lem_762]; exact tendsto_const_nhds)

private theorem aux_lem_9397 {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {s : aux_sym_10109 auxDef_9505 ρ κ}
    {J : auxDef_6965 auxDef_9505} (aux_sym_5952 : ∀ β, J (s.aux_sym_2890 β) = J s) : MatrixSumStruct2 s.v 0 0 ∧ sumDef_25 J s 0 :=
  ⟨⟨fun _ _ => le_rfl, fun _ _ _ => rfl, isEmptyElim, fun _ => by simp⟩, fun β => by simp [aux_sym_5952]⟩

private theorem AuxNs6462.aux_lem_21516 (Φ : AuxNs6462 F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) :
    ∃ sh w, MatrixSumStruct2 s.v sh w ∧ sumDef_25 Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, 0, aux_lem_9397 fun β =>
      (eq_zero_of_tendsto_nhds_lem (Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_20595 hs β))).trans (eq_zero_of_tendsto_nhds_lem (Φ.tendsto_nhds_of_finset_lem_2 hs)).symm⟩
  have h : ∀ᶠ p in aux_sym_7389, ∃ x : ℕ × _ × _,
      AuxNs103 (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ AuxNs2069 s.v x.2.1 x.2.2 :=
    (eventually_le_lem_6 (I := I)).mono fun p hp => by
      obtain ⟨n, τ, h1, -⟩ := aux_lem_25391 (Φ.Φ p) hs hp.2 (L := p.1) (by linarith [hp.1]) 0
      obtain ⟨π, h2⟩ := aux_exists_lem_52 h1.ne
      exact ⟨(n, τ, π), h1, h2⟩
  obtain ⟨f, hf⟩ := h.choice
  obtain ⟨w, hw, h_step_45126, -⟩ := sum_lem_126 (π := fun p => (f p).2.2) F hs Φ.Φ
    Φ.le Φ.q (fun β => Φ.tendsto_nhds_of_finset_lem_2 (aux_lem_20595 hs β))
    (hf.filter_mono filter_le_lem_4)
  exact ⟨_, w, hw, h_step_45126⟩

private theorem aux_lem_26103 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ']
    {Q : aux_sym_1917 auxDef_9505 → Prop} {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.AuxNs91 Q)
    (hs' : s'.AuxNs91 Q) : (s.aux_sym_39 s').AuxNs91 Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hs.1 _, hs'.1 _]
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := hs.2 j
      exact ⟨.inl i, fun j' => by cases j' <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 j
      exact ⟨.inr i, fun j' => by cases j' <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩

private theorem card_sum_eq_lem_27 {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'} {sh w} (h : MatrixSumStruct2 (s.aux_sym_39 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ (by simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55])
  have h2 : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ (by simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55])
  simp_rw [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  have h3 := fun j => h.row (.inl j)
  simp only [Fintype.sum_sum_type, h2, sum_const_zero, add_zero] at h3
  simp [h3]

private theorem AuxNs6462.card_le_lem_46 (Φ : AuxNs6462 F I E) {ρ κ ρ' κ' : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : aux_sym_10109 auxDef_9505 ρ κ}
    {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (c : ℝ) (hs : s.AuxNs91 (aux_sym_141 I E)) (hs' : s'.AuxNs91 (aux_sym_141 I E)) :
    Φ.q (s.aux_sym_39 s') + Fintype.card ρ * c ≤ Φ.q ((s.aux_sym_2890 fun i => s.β i + c).aux_sym_39 s') := by
  obtain ⟨sh, w, hw, h_step_45126⟩ := Φ.aux_lem_21516 (aux_lem_26103 hs hs')
  have h : ∑ i, sh i * (Sum.elim (fun i => s.β i + c) s'.β i - (s.aux_sym_39 s').β i) =
      Fintype.card ρ * c := by
    rw [Fintype.sum_sum_type, ← card_sum_eq_lem_27 hw, sum_mul]
    simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55]
  rw [← h]
  exact h_step_45126 _

theorem AuxNs6462.aux_lem_5193 (Φ : AuxNs6462 F I E) : cardDef_49 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ ⟨v, x, β⟩ s' c hs hs'
  have h := Φ.card_le_lem_46 (s := ⟨v, x, fun i => β i + c⟩) (-c) hs hs'
  have := Φ.card_le_lem_46 c hs hs'
  simp only [aux_sym_10109.aux_sym_2890, add_neg_cancel_right] at h this ⊢
  linarith

theorem AuxNs6462.aux_sym_2672 (Φ : AuxNs6462 F I E) (Z : AuxNs3874 F) : auxDef_982 I E Φ.q (integralCardDef Z.F) := by
  intro ρ κ _ _ _ s hs
  exact le_of_tendsto_of_tendsto (Φ.tendsto_nhds_of_finset_lem_2 hs) ((Z.link s I E hs).mono_left filter_le_lem_4)
    (((eventually_le_lem_6 (I := I)).filter_mono filter_le_lem_4).mono fun p hp =>
      aux_le_lem_8282 hs hp.2 _ (Φ.le p))

variable (C : MinimalFlatLiouvilleBundle) {ℓ : ℕ} (hℓ : ℓ.Prime)

def finsetDef_230 (E : Finset ℝ) (p : ℕ × ℕ) : AuxNs2581 (finsetDef_450 E) :=
  if h : 0 < Flat.aux_sym_9435 (finsetDef_206 E p.2 p.1) then C.auxDef_11981 hℓ _ h
  else auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1)

theorem aux_eq_lem_8607 (p : ℕ × ℕ) : (finsetDef_230 C hℓ E p).G = Flat.aux_sym_9435 (finsetDef_206 E p.2 p.1) := by
  unfold finsetDef_230
  split_ifs
  · rfl
  · exact C.F.aux_eq_lem_6618 _

theorem eq_of_finset_lem_274 (p : ℕ × ℕ) (S : Finset (finsetDef_450 E)) :
    (finsetDef_230 C hℓ E p).g S = C.F.g fun v : S => finsetDef_206 E p.2 p.1 v := by
  unfold finsetDef_230
  split_ifs <;> rfl

theorem aux_le_lem_1244 (p : ℕ × ℕ) {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (hT : Integral T) (h0 : T ≠ 0) :
    (finsetDef_230 C hℓ E p).val T ≤ C.F.val (aux_sym_2072 T (finsetDef_206 E p.2 p.1)) := by
  unfold finsetDef_230
  split_ifs with h
  · exact aux_le_lem_8632 hℓ (C.F.aux_eq_lem_6618 _).le h (aux_sym_939 C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem aux_lt_lem_157 (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) :
    0 < Flat.aux_sym_9435 (finsetDef_206 E j L) := by
  rw [← F.aux_eq_lem_6618]
  refine lt_of_lt_of_le ?_
    (F.aux_lem_22657 (y := ![0, !₂[0, L]]) ?_)
  · change 0 < F.toAuxStruct18.d _ _
    rw [F.aux_sym_8423]
    simp [finsetDef_206, EuclideanSpace.dist_eq, abs_of_pos hL, hL]
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, by simp [finsetDef_206]⟩, ⟨.inl true, by simp [finsetDef_206]⟩]

theorem aux_eq_lem_10208 (p : ℕ × ℕ) (hp : 0 < p.1) {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (finsetDef_230 C hℓ E p).val ((ℓ : ℚ) • T) = (finsetDef_230 C hℓ E p).val T - 1 := by
  have h := aux_lt_lem_157 (E := E) C.F p.2 (Nat.cast_pos.2 hp)
  rw [finsetDef_230, dif_pos h]
  exact aux_eq_lem_6289 hℓ (C.F.aux_eq_lem_6618 _).le h (aux_sym_939 C hℓ _ le_rfl h) h0

private theorem eventually_log_le_of_prime_lem (Z : AuxNs3874 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [Nonempty ρ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) {P : Finset ℕ}
    (hP : ∀ ℓ ∈ P, ℓ.Prime) (ψ : ℕ → ℕ × ℕ → AuxNs2581 (finsetDef_450 E))
    (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = finsetDef_230 C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in aux_sym_7389, ∃ x : ℕ × _ × _,
      (AuxNs103 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧
        AuxNs2069 s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (logFinsetCardDef_15 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1)) s I p.2 p.1 -
          logFinsetCardDef_15 (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (matrixLogSumDef s.v (aux_sym_2922 x.2.2 x.1) - sumDef_23 (aux_sym_2922 x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := prime_log_le_lem_9 C hs (1 - integralCardDef Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [eventually_le_lem_6 (I := I),
    (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))] with p hp hlt
  obtain ⟨n, τ, π, h1, h2, h3⟩ := hK p.2 p.1 hp.2 hp.1 ((neg_sub _ _).le.trans hlt.le)
  refine ⟨(n, τ, π), ⟨h1, h2⟩, h3 P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  show (ψ ℓ p).val T = _
  rw [hψ ℓ hℓ, finsetDef_230, dif_pos (aux_lt_lem_157 C.F _ (L := p.1) (by linarith [hp.1]))]
  rfl

theorem eventually_le_lem_61 (Z : AuxNs3874 C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : aux_sym_10109 auxDef_9505 ρ κ) (hs : s.AuxNs91 (aux_sym_141 I E)) :
    ∃ K : ℝ, ∀ᶠ p in aux_sym_7389, |logFinsetCardDef_15 (finsetDef_230 C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, Eventually.of_forall fun p => by simp [aux_eq_zero_lem_762]⟩
  obtain ⟨K, hK⟩ := eventually_log_le_of_prime_lem C Z hs (P := {ℓ}) (fun _ h => mem_singleton.1 h ▸ hℓ)
    (fun _ => finsetDef_230 C hℓ E) fun _ h => by obtain rfl := mem_singleton.1 h; rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ π (a : ℝ), AuxNs1735 s.v π →
      Real.log ℓ * a ≤ Fintype.card ρ * (matrixLogSumDef s.v π - sumDef_23 π) + 1 → a ≤ M :=
    ⟨_, fun π a hπ h => (le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))).2
      (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hπ.aux_le_lem_10198 (Nat.cast_nonneg _)) 1))⟩
  refine ⟨|integralCardDef Z.F s| + 1 + |M|, ?_⟩
  filter_upwards [hK, eventually_le_lem_6 (I := I),
    (Tendsto.div_atTop (a := K) tendsto_const_nhds tendsto_filter_lem_12).eventually (gt_mem_nhds one_pos),
    (Z.link s I E hs).eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))]
    with p ⟨x, ⟨h1, h2⟩, h3⟩ hp hK1 ⟨hd, hu⟩
  simp only [sum_singleton] at h3
  have h4 := hM _ _ (h2.aux_lem_30149 h1.pos h1.ne) (h3.trans (by linarith))
  have := aux_le_lem_8282 (φ := finsetDef_230 C hℓ E p) (ψ := auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1))
    hs hp.2 p.1 (aux_le_lem_1244 C hℓ p)
  exact abs_le.2 ⟨by linarith [le_abs_self M, neg_abs_le (integralCardDef Z.F s)],
    by linarith [le_abs_self (integralCardDef Z.F s), abs_nonneg M]⟩

def finsetDef_350 (Z : AuxNs3874 C.F) (I : Finset auxDef_9505) (E : Finset ℝ) : AuxNs6462 C.F I E where
  Φ := finsetDef_230 C hℓ E
  aux_sym_6103 p _ := aux_eq_lem_8607 C hℓ p
  aux_sym_3134 := eq_of_finset_lem_274 C hℓ
  le := aux_le_lem_1244 C hℓ
  bdd := eventually_le_lem_61 C hℓ Z

open Classical in
def primeFinsetDef_3 (Z : AuxNs3874 C.F) (I : Finset auxDef_9505) (E : Finset ℝ) (ℓ : ℕ) : auxDef_6965 auxDef_9505 :=
  if h : ℓ.Prime then (finsetDef_350 C h Z I E).q else fun _ => 0

theorem aux_eq_lem_10191 (Z : AuxNs3874 C.F) :
    @primeFinsetDef_3 C Z I E ℓ = @AuxNs6462.q _ _ _ (finsetDef_350 C hℓ Z I E) := by
  delta primeFinsetDef_3
  simp [hℓ]

theorem of_prime_finset_lem (Z : AuxNs3874 C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    logFinsetSumDef_16 I E (integralCardDef Z.F) P (primeFinsetDef_3 C Z I E) := by
  intro ρ κ _ _ _ s hs ε hε
  beta_reduce
  let ψ := fun ℓ => if h : Nat.Prime ℓ then finsetDef_230 C h E else finsetDef_230 C Nat.prime_two E
  have hq : ∀ ℓ ∈ P, Tendsto (fun p => logFinsetCardDef_15 (ψ ℓ p) s I p.2 p.1) auxDef_5681
      (𝓝 (primeFinsetDef_3 C Z I E ℓ s)) := fun ℓ h => by
    rw [aux_eq_lem_10191 C (hP ℓ h)]
    simpa [ψ, dif_pos (hP ℓ h), finsetDef_350] using (finsetDef_350 C (hP ℓ h) Z I E).tendsto_nhds_of_finset_lem_2 hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 := eq_zero_of_tendsto_nhds_lem (Z.link s I E hs)
    obtain ⟨h1, h2⟩ := aux_lem_9397 (s := s) (J := integralCardDef Z.F) fun β =>
      (eq_zero_of_tendsto_nhds_lem (Z.link _ I E (aux_lem_20595 hs β))).trans h0.symm
    refine ⟨0, 0, h2, h1, ?_⟩
    refine (sum_eq_zero fun ℓ h => ?_).trans_le (by simp [matrixLogSumDef, hε.le])
    simp [eq_zero_of_tendsto_nhds_lem (hq ℓ h), h0]
  obtain ⟨K, hK⟩ := eventually_log_le_of_prime_lem C Z hs hP ψ fun ℓ h => dif_pos (hP ℓ h)
  obtain ⟨f, hf⟩ := hK.choice
  obtain ⟨w, hw, h_step_45126, hc⟩ := sum_lem_126 (π := fun p => (f p).2.2) C.F hs
    (fun p => auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E p.2 p.1)) (fun _ _ _ _ _ _ => le_rfl) (integralCardDef Z.F)
    (fun β => (Z.link _ I E (aux_lem_20595 hs β)).mono_left filter_le_lem_4)
    ((hf.filter_mono filter_le_lem_4).mono fun _ h => h.1)
  refine ⟨_, w, h_step_45126, hw, ?_⟩
  have := le_of_tendsto_of_tendsto (tendsto_finsetSum P fun ℓ h =>
    (((Z.link s I E hs).mono_left filter_le_lem_4).sub (hq ℓ h)).const_mul (Real.log ℓ))
    (hc.add (tendsto_nhds_lem_129 K)) ((hf.filter_mono filter_le_lem_4).mono fun _ h => h.2)
  linarith

end aux_sym_4249.AuxNs65
