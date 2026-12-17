module

public import Proofs.Topology.TendstoFilterLogLe
public import Proofs.Euclidean.EuclideanFilterDist
import Proofs.CoprimeModularApproximation
import Proofs.Topology.FilterExpLogLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def AuxStruct18.AuxNs3145 {P : Type} (F : AuxStruct18 P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * aux_sym_9569 l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (aux_sym_2072 D y) ≤ s * l

private theorem aux_eq_lem_2735 (Q : Type) [DecidableEq Q] (l : ℕ) : aux_sym_9569 l (aux_sym_4875 Q) = aux_sym_4875 (Fin l → Q) := by
  funext z
  simp only [aux_sym_9569, aux_sym_4875, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff]
  exact if_congr forall_comm rfl rfl

private theorem log_card_le_lem_23 (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.IsMonotoneForDyadicRestriction → ∀ s : ℝ,
      F.aux_sym_7087 (aux_sym_4875 Q) euclideanDef_3 (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq₀⟩ := log_card_le_lem_30 K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s ⟨D, Z, h1, h2, h3⟩ => ?_⟩
  obtain ⟨G, hG, aux_sym_3024⟩ := F.eq_of_dist_lem_4 (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num) fun p q => by
    rw [dist_add_left, dist_smul₀]
    norm_num
  have hpos : (fun p : AuxNs119 => !₂[0, -3] + (8 : ℝ) • p) ∘ euclideanDef_4 = euclideanDef_3 := funext fun l => by
    ext i
    by_cases hi : i = l.1 <;> cases hl : l.2 <;> simp [euclideanDef_4, euclideanDef_3, hi, hl]
  have aux_sym_1515 := hG (aux_sym_2072 D euclideanDef_4)
  rw [AuxStruct18.aux_eq_lem_12958, hpos] at aux_sym_1515
  have := hq₀ Q hQ G (aux_sym_3024 _ hF) D Z (fun z => by simpa only [one_div_mul_eq_div] using h1 z) h2
  linarith

private theorem exp_of_log_card_lem_2 (F : Flat) (pos : Λ → AuxNs119) (e : aux_sym_7379 → Λ) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b) {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (aux_sym_5952 : (J : ℝ) ≤ Real.exp (η * l))
    (h : AuxNs1756 (1 / 2) acc J (aux_sym_9569 l (push e (aux_sym_4875 Q))) (aux_sym_9569 l (aux_sym_6806 x b)))
    (ha : ∀ θ, F.aux_sym_7087 (aux_sym_9569 l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.aux_sym_7087 (aux_sym_4875 (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (aux_sym_2072 b pos) + F.g pos * η) * l) := by
  have hcard := AuxNs167.exp_card_le_of_log_lem_2 hX hY l
  have aux_sym_5417 : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | h_step_35628
    · simpa using mul_nonneg hη l.cast_nonneg
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 h_step_35628)).2 aux_sym_5952
  have h_step_47766 : ∀ a : ℝ, J * (Fintype.card (∀ v, Fin l → X v × Y v) * (Real.exp (a * l) * Real.exp B ^ l)) ≤
      Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by gcongr
      _ = _ := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
  have h1 := AuxStruct18.aux_sym_7087.log_card_lem_10 h fun θ => (ha θ).aux_lem_6657 hb hb'
  have h2 := h1.aux_sym_60 (S := push e (aux_sym_4875 (Fin l → Q))) (fun _ w i aux_sym_9018 => w aux_sym_9018 i) fun z => by
    rw [← aux_eq_lem_2735]
    rfl
  refine (h2.aux_lem_13453 e fun _ _ => Classical.arbitrary Q).mono ?_ (h_step_47766 H) ?_
  · simpa only [sub_eq_add_neg] using add_le_add_right (h_step_47766 (-c)) acc
  · linarith [mul_le_mul_of_nonneg_left aux_sym_5417 (F.aux_sym_342 pos)]

theorem Flat.subst (F : Flat) (hF : F.IsMonotoneForDyadicRestriction) (pos : Λ → AuxNs119) (e : aux_sym_7379 → Λ) (he : ∀ l, pos (e l) = euclideanDef_3 l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : AuxNs3436 AuxNs5159.aux_decl_103 (push e (aux_sym_4875 Q)) (aux_sym_6806 x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.AuxNs3145 x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (aux_sym_2072 b pos) := by
  have h_step_21208 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log 2 ≤ Real.log (Fintype.card Q) := Real.log_le_log two_pos h_step_21208
  have hg := F.aux_sym_342 pos
  have key : ∀ η, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * Real.log (Fintype.card Q)) ≤ s + F.val (aux_sym_2072 b pos) + F.g pos * η := fun η hη aux_sym_600 => by
    obtain ⟨q₀, hq₀⟩ := log_card_le_lem_23 (|η + 3 * B + H| / Real.log 2) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, aux_sym_7560, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop q₀).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, aux_sym_5952, hrel⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have h_step_24669 : (2 : ℝ) ≤ l := by exact_mod_cast aux_sym_7560
    have hcard : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (Real.log (Fintype.card Q) * l) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      simp
    have h_step_42453 := exp_of_log_card_lem_2 F pos e hb hX hY hb' hη.le aux_sym_5952 hrel hl
    rw [show pos ∘ e = euclideanDef_3 from funext he] at h_step_42453
    have h_step_7688 := hq₀ (Fin l → Q) ?_ F hF _ (h_step_42453.mono ?_ ?_ le_rfl)
    · rw [hcard, Real.log_exp] at h_step_7688
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < l)
      linarith
    · rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    ·
      have h_step_6520 : ∀ a : ℝ, a ≤ η - 7 * B → Real.exp (a * l) ≤ 1 / (Fintype.card (Fin l → Q) : ℝ) ^ 6 / 2 := by
        intro a ha
        rw [hcard, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_log two_pos, ← Real.exp_sub,
          Real.exp_le_exp]
        push_cast
        have h1 : (a + 6 * Real.log (Fintype.card Q)) * l ≤ -(Real.log 2 / 2) * l := by gcongr; linarith
        nlinarith
      linarith [h_step_6520 (-(7 * B + 1)) (by linarith), h_step_6520 (η + 3 * B - c) (by linarith)]
    · rw [hcard, ← Real.exp_mul, Real.exp_le_exp, mul_right_comm]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ h_step_11388, mul_comm]
      gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < 8 * Real.log (Fintype.card Q) + F.g pos := by linarith
  have h1 := key (min (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos))) (by positivity) (min_le_left ..)
  have h2 := (le_div_iff₀ hA).1 (min_le_right (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos)))
  linarith

private theorem eventually_le_lem_46 (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.HasFrequentModularPowerApproximants.of_prime_finset_lem_5 {F : Flat} {x : AuxNs835 AuxNs119} {S : Finset ℕ} {s H c : ℝ}
    (h : F.HasFrequentModularPowerApproximants x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    F.AuxNs3145 x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (Frequently.and_eventually h ((eventually_le_lem_46 (Real.log #S) hε).and
    (eventually_le_lem_46 (F.g x.y * Real.log #S) hε))).mono ?_
  rintro m ⟨⟨b, w, hw, aux_sym_8200⟩, hS1, hS2⟩ θ
  have hs0 : 0 ≤ max s 0 * m := mul_nonneg (le_max_right ..) m.cast_nonneg
  have key := AuxStruct18.aux_sym_7087.of_pairwise_coprime_congruences (F := F.toAuxStruct18) (y := x.y) (δ := Real.exp (-c * m)) S (q := fun p => p ^ b p)
    (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' aux_sym_8036 => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') aux_sym_8036) (hx.aux_sym_9569 m)
    (fun p hp z => by simpa only [Nat.cast_pow] using (hw p hp).2.2.1 z) (fun p hp => (hw p hp).2.1) hs0
    (fun p hp => ?_) (fun z => ?_) θ
  · refine key.mono le_rfl ?_ (by linarith)
    rw [add_mul, Real.exp_add, mul_comm]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hS1)
  · by_cases h0 : w p = 0
    · rwa [h0, F.zero]
    · exact ((hw p hp).2.2.2 h0).trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.cast_nonneg)
  · rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    simpa only [Nat.cast_pow] using aux_sym_8200 z

theorem AuxStruct18.AuxNs3145.aux_decl_105 {P : Type} {F : AuxStruct18 P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c : ℝ}
    (h : F.AuxNs3145 x y s H c) (A : ∀ v, Finset (X v)) :
    F.AuxNs3145 (fun z : ∀ v, A v => x fun v => z v) y s H c :=
  Frequently.mono h fun _ hl θ => AuxStruct18.aux_sym_7087.aux_sym_60 (hl θ) (fun _ w i => w i) fun _ => rfl

theorem AuxStruct18.AuxNs3145.move {P : Type} {F : AuxStruct18 P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c N r : ℝ}
    (h : F.AuxNs3145 x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.AuxNs3145 x y' (s + r * N) H c :=
  Frequently.mono h fun l hl θ =>
    (AuxStruct18.aux_sym_7087.move (hl θ) (AuxNs167.log_card_le_lem_81 hN l) y' hr hy).mono le_rfl le_rfl (le_of_eq (by ring))

theorem AuxStruct18.AuxNs3145.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : AuxStruct18 P} {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.AuxNs3145 x (y ∘ f) s H c) :
    F.AuxNs3145 (aux_sym_4249.push f x) y s H c :=
  Frequently.mono h fun _ hl θ => AuxStruct18.aux_sym_7087.aux_sym_724 f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem AuxStruct18.AuxNs3145.aux_sym_9569 {P : Type} {F : AuxStruct18 P} {x : (∀ v, X v) → ℚ} (hx : Integral x) {y : Λ → P} {s H c : ℝ}
    (h : F.AuxNs3145 x y s H c) {ϱ : ℕ} (h_step_2350 : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.AuxNs3145 (aux_sym_4249.aux_sym_9569 ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, hA, hxA⟩ := AuxNs167.exp_le_lem_7 x
  set K := ϱ * (|s| + |H| + |c| + A + F.val (aux_sym_2072 x y)) with hK
  obtain ⟨L₀, h_step_39855⟩ := eventually_atTop.1 (eventually_le_lem_46 K hε)
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨m, hm, h_step_42453⟩ := frequently_atTop.1 h (max L L₀ * ϱ)
  obtain ⟨l, r, hr, h_step_37784⟩ : ∃ l r, r ≤ ϱ ∧ m + r = l * ϱ :=
    ⟨m / ϱ + 1, ϱ - m % ϱ, Nat.sub_le .., by
      have := Nat.mod_lt m h_step_2350
      have := Nat.div_add_mod' m ϱ
      rw [add_mul]
      omega⟩
  have hl : max L L₀ ≤ l := Nat.le_of_mul_le_mul_right (hm.trans (Nat.le.intro h_step_37784)) h_step_2350
  have h_step_2991 := h_step_39855 l (le_of_max_le_right hl)
  have hm' : (m : ℝ) = l * ϱ - r := eq_sub_of_add_eq (by exact_mod_cast h_step_37784)
  have hF := F.aux_sym_189 (aux_sym_2072 x y)
  have h_step_51941 : r * (|s| + |H| + |c| + A + F.val (aux_sym_2072 x y)) ≤ K := by
    rw [hK]
    gcongr
  have h_step_17782 : ∀ a : ℝ, a ≤ |s| + |H| + |c| + A + F.val (aux_sym_2072 x y) → r * a ≤ ε * l := fun a ha =>
    (mul_le_mul_of_nonneg_left ha r.cast_nonneg).trans (h_step_51941.trans h_step_2991)
  have hs := abs_nonneg s
  have hH := abs_nonneg H
  have hc := abs_nonneg c
  refine ⟨l, le_of_max_le_left hl, fun θ => (AuxStruct18.aux_sym_7087.aux_sym_287 (h_step_42453 θ) hx hxA h_step_37784).mono ?_ ?_ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [h_step_17782 (c + A) (by linarith [le_abs_self c])]
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [h_step_17782 (-H + A) (by linarith [neg_le_abs H])]
  · rw [hm']
    linarith [h_step_17782 (-s + F.val (aux_sym_2072 x y)) (by linarith [neg_le_abs s])]

end aux_sym_4249
