module

public import Proofs.Euclidean.EuclideanFilterDistLe2
public import Proofs.Topology.FilterExpLog12

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → AuxNs119} {e : aux_sym_7379 → Λ}

open Classical in
noncomputable def finsetDef_94 (e : aux_sym_7379 → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ auxDef_13736 e z.1 z.2}

theorem aux_iff_lem_708 {p q : Λ} : (p, q) ∈ finsetDef_94 e ↔ p ≠ q ∧ auxDef_13736 e p q := by
  simp [finsetDef_94]

theorem aux_nonempty_lem_30 (he : ∀ l, pos (e l) = euclideanDef_3 l) : (finsetDef_94 e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), aux_iff_lem_708.2 ⟨fun h => ?_, aux_lem_2040 he true true⟩⟩
  have := aux_injective_lem_252 ((he (0, true)).symm.trans ((congrArg pos h).trans (he (1, true))))
  simp at this

theorem of_dist_log_lem (he : ∀ l, pos (e l) = euclideanDef_3 l) (Q : Type) [Fintype Q] [DecidableEq
    Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p)
        → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p,
        Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (aux_sym_3318 : ∀ f : AuxStruct18 Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ finsetDef_94 e, f.d z.1 z.2 ≤ s * dist (pos z.1)
        (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (aux_sym_2072 (ℓ i) id) + ρ i * s ≤ f.val (aux_sym_2072 b id))
    (h : ∀ f : AuxStruct18 Λ, f.IsMonotoneForDyadicRestriction → (∀ p q, auxDef_13736 e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (aux_sym_2072 (ℓ i) id) + ρ i ≤ f.val (aux_sym_2072 b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (aux_sym_2072 x id) +
          f.val (aux_sym_2072 b id)) :
    AuxNs3436 AuxNs5159.aux_decl_103 (push e (aux_sym_4875 Q)) (aux_sym_6806 x b) := by
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  refine AuxNs3436.aux_lem_24432 (hx.1.aux_sym_6806 hb.1) (aux_ne_zero_lem_132 hx.2 hb.2) fun f hf => ?_
  rw [f.push', Function.id_comp, f.mul x b id hx.2 hb.2]
  refine (log_card_le_lem_46 f e Q).trans ?_
  obtain ⟨s, hs, hd, aux_sym_6589⟩ := aux_sym_3318 f
  have hd' : ∀ p q, auxDef_13736 e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    rcases eq_or_ne p q with rfl | aux_sym_8036
    · simp [f.aux_sym_5506]
    · exact hd (p, q) (aux_iff_lem_708.2 ⟨aux_sym_8036, hpq⟩)
  have hL : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rcases hs.eq_or_lt with rfl | hs0
  · nlinarith [sum_le_of_dist_lem_4 he f le_rfl hd', f.aux_sym_189 (aux_sym_2072 x id), f.aux_sym_189 (aux_sym_2072 b id)]
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs
  have key := h _ (hf.aux_sym_226 _ hsi)
    (fun p q hpq => by rw [AuxStruct18.aux_eq_lem_10586, inv_mul_le_iff₀ hs0]; exact hd' p q hpq)
    fun i hi => by
      simp only [AuxStruct18.aux_eq_lem_1466]
      linarith [mul_le_mul_of_nonneg_left (aux_sym_6589 i hi) hsi, mul_inv_cancel_right₀ hs0.ne' (ρ i)]
  simp only [AuxStruct18.aux_eq_lem_10586, AuxStruct18.aux_eq_lem_1466, ← mul_sum] at key
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 hs0)
  linarith

end

theorem log_le_lem_647 {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 :=
    by
  have h1 : 1 < Real.exp y := by simpa using Real.exp_lt_exp.2 hy
  have hc := Nat.le_ceil (Real.exp y)
  have hc' : (⌈Real.exp y⌉₊ : ℝ) < Real.exp y + 1 := Nat.ceil_lt_add_one (Real.exp_pos y).le
  have hw : 0 < (⌈Real.exp y⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp y⌉₊, ?_, (Real.le_log_iff_exp_le hw).2 hc, ?_⟩
  · have : (1 : ℝ) < ⌈Real.exp y⌉₊ := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  · rw [Real.log_le_iff_le_exp hw, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]

theorem aux_lem_8918 {ι : Type} [Fintype ι] (l : ι → AuxNs835 AuxNs119) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 <
    κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).sumLogIndexCard) ≤ δ := by
  have hn : ∀ i, 0 ≤ (l i).sumLogIndexCard := fun i => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hS : 0 < 4 * (∑ i, (l i).sumLogIndexCard + 1) := by linarith [sum_nonneg fun i (_ : i ∈ univ) => hn i]
  obtain ⟨m, hm0, hm1, aux_sym_3668⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ κ / 4 ∧ m * (4 * (∑ i, (l i).sumLogIndexCard + 1)) ≤ δ :=
    ⟨_, by positivity, min_le_left _ _, (le_div_iff₀ hS).1 (min_le_right _ _)⟩
  refine ⟨m, hm0, by linarith, fun i => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) (mem_univ i)) hm0.le]

theorem dist_norm_ne_zero_lem (F : Flat) (hF : F.IsMonotoneForDyadicRestriction) (hF' : F.AuxNs5223) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (l : ι → AuxNs835 AuxNs119) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l
        i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → AuxNs119) (e : aux_sym_7379 → Λ) (π : AuxNs119 → Λ) (ϱ :
        ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanDef_3 l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : AuxNs835 AuxNs119) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.sumLogIndexCard ≤ N
          →
        (∀ G : Flat, G.IsMonotoneForDyadicRestriction → G.AuxNs5223 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          AuxNs3436 AuxNs5159.aux_decl_103 (push e (aux_sym_4875 (Fin w))) (aux_sym_6806 (aux_sym_9569 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (aux_sym_2072 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', h_step_38004, h_step_44076⟩ := aux_lem_8918 l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := dist_norm_le_lem_4 F l hl hκ' h_step_44076
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := dist_norm_le_lem hκ'
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  obtain ⟨ℓ, h_step_27430, h_step_6812, h_step_7147⟩ : ∃ ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ, (∀ i, Integral (ℓ i)) ∧
      (∀ i, (l i).T ≠ 0 → ℓ i ≠ 0) ∧
      ∀ (G : AuxStruct18 Λ) i, G.val (aux_sym_2072 (ℓ i) id) = G.val (aux_sym_2072 (l i).T (π ∘ (l i).y)) := by
    choose q hq h_step_38262 using fun i => aux_lem_3193 (l i).T
    have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne'
    refine ⟨fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T), fun i => (h_step_38262 i).push _,
      fun i hi => aux_ne_zero_lem_129 (smul_ne_zero (hq' i) hi) _, fun G i => ?_⟩
    rw [G.push', Function.id_comp, G.smul (hq' i)]
  have h_step_4535 : ∀ i, (F.aux_sym_254 pos).val (aux_sym_2072 (ℓ i) id) = F.val (aux_sym_2072 (l i).T (pos ∘ π ∘ (l i).y)) :=
    fun i => h_step_7147 _ i
  obtain ⟨c, hc, h_step_51586⟩ := exp_log_ne_zero_lem_10 (F.aux_sym_254 pos)
    (aux_nonempty_lem_30 he) (len := fun z => dist (pos z.1) (pos z.2))
    (fun z hz => dist_pos.2 (hpos.ne (aux_iff_lem_708.1 hz).1))
    (fun z _ => by rw [AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423])
    h_step_27430 (h_step_6812 i₀ h₀)
  obtain ⟨ϱ, h_step_2350⟩ := exists_nat_gt (2 * c / κ)
  have h_step_41078 : (0 : ℝ) < ϱ := (div_nonneg (by linarith) hκ.le).trans_lt h_step_2350
  have h_step_40181 : 2 * c < ϱ * κ := (div_lt_iff₀ hκ).1 h_step_2350
  obtain ⟨M, h_step_35481⟩ := Finite.exists_le fun i => F.val (aux_sym_2072 (l i).T (pos ∘ π ∘ (l i).y))
  have aux_sym_7333 : 0 ≤ M := (F.aux_sym_189 _).trans (h_step_35481 i₀)
  set α : ℝ := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have h_step_42406 : 0 ≤ (ϱ : ℝ) / γ := by positivity
  have aux_sym_9449 : 0 < t := by rw [ht]; linarith [mul_nonneg hα0 aux_sym_7333]
  have h_step_55273 : 0 ≤ c * (32 * (t + 1) + α + 1) := mul_nonneg hc (by linarith)
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ,
    ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1), he,
    fun p hp => (hπ p hp).1.trans (by linarith), by exact_mod_cast h_step_41078, by linarith, ?_⟩
  intro x N v hxI hx0 hxy hN h_step_14239 aux_sym_6589
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_54789 : v ≤ N := (aux_sym_6589 F hF hF' fun i => by linarith).trans <| by
    simpa using F.aux_le_lem_2997 (x.aux_lem_3916.mono h_step_14239) 0 zero_le_one fun u => by
      rw [F.aux_sym_8423, dist_zero_left]; exact hxy u
  obtain ⟨w, aux_sym_5848, hwl, hwu⟩ := log_le_lem_647 (mul_pos aux_sym_9449 (by linarith : 0 < N))
  have h_step_10498 : t * N = ϱ * N / γ + ϱ * N + α * M * N := by rw [ht]; ring
  have h_step_49650 : (ϱ : ℝ) * N ≤ γ * Real.log w := by
    have h1 : (ϱ : ℝ) * N / γ ≤ Real.log w := by
      linarith [mul_nonneg (mul_nonneg hα0 aux_sym_7333) aux_sym_6804, mul_nonneg h_step_41078.le aux_sym_6804]
    linarith [(div_le_iff₀ hγ).1 h1]
  set u := max 0 (v - 2 * κ' * N) with hu
  have hu1 : v - 2 * κ' * N ≤ u := hu ▸ le_max_right _ _
  have h_step_38379 : (ϱ : ℝ) * u ≤ ϱ * N :=
    mul_le_mul_of_nonneg_left (hu ▸ max_le aux_sym_6804 (by linarith [mul_nonneg hκ'.le aux_sym_6804])) h_step_41078.le
  obtain ⟨a, aux_sym_4153, aux_sym_2090⟩ : ∃ a : ℕ, 4 * ϱ * N ≤ a * δ ∧ (a : ℝ) ≤ α * N := by
    refine ⟨⌈4 * ϱ * N / δ⌉₊, (div_le_iff₀ hδ).1 (Nat.le_ceil _), ?_⟩
    have : α * N = 4 * ϱ * N / δ + N := by rw [hα]; ring
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * ϱ * N / δ)]
  set Γ := 32 * Real.log w - ϱ * u with hΓ
  obtain ⟨Y, _, b, h_step_32617, aux_sym_989, h_step_5450, hbz, hbF, hbs⟩ := h_step_51586 a Γ fun i => by
    rw [h_step_4535]
    linarith [mul_le_mul aux_sym_2090 (h_step_35481 i) (F.aux_sym_189 _) (mul_nonneg hα0 aux_sym_6804),
      div_nonneg (mul_nonneg h_step_41078.le aux_sym_6804) hγ.le,
      mul_nonneg (mul_nonneg hα0 aux_sym_7333) aux_sym_6804, mul_nonneg h_step_41078.le aux_sym_6804]
  have hB : c * (Γ + a + 1) ≤ (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have := mul_le_mul_of_nonneg_left (show Γ + a + 1 ≤ (32 * (t + 1) + α + 1) * N by
      linarith [mul_nonneg h_step_41078.le (hu ▸ le_max_left _ _ : (0 : ℝ) ≤ u)]) hc
    linarith [mul_nonneg (add_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) aux_sym_9449.le) aux_sym_6804]
  haveI : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
  refine ⟨w, Y, inferInstance, b, aux_sym_5848, h_step_32617, of_dist_log_lem he (Fin w)
    ⟨(hxI.push _).aux_sym_9569 _, aux_sym_9249 (aux_ne_zero_lem_129 hx0 _) _⟩ ⟨h_step_32617, aux_sym_989⟩ ℓ a
    _ hbs fun f hf hd h_step_15795 => ?_, h_step_5450.trans hB, fun z => (hbz z).trans (Real.exp_le_exp.2 hB),
    by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) aux_sym_6804,
      mul_nonneg h_step_55273 aux_sym_6804], ?_⟩
  · rw [Fintype.card_fin, f.pow, f.push', Function.id_comp]
    have hax := sum_le_of_dist_lem_4 he f zero_le_one (by simpa using hd)
    have hb := h_step_15795 i₀ (h_step_6812 i₀ h₀)
    rw [h_step_4535, F.aux_sym_10984 _ _ fun u v => by rw [Subsingleton.elim u v]] at hb
    have hx := mul_nonneg h_step_41078.le (f.aux_sym_189 (aux_sym_2072 x.T (π ∘ x.y)))
    have h_step_19912 : Γ ≤ f.val (aux_sym_2072 b id) := by
      linarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (f.aux_sym_189 (aux_sym_2072 (ℓ i₀) id))]
    rcases hcases Λ pos e π he hπ x N v hxy h_step_14239 aux_sym_6589 f hf hd with h1 | ⟨i, hi⟩ | h3
    · linarith [mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg w)]
    · have hTi : (l i).T ≠ 0 := fun h => by rw [h, f.zero, F.zero] at hi; linarith
      have hi' := h_step_15795 i (h_step_6812 i hTi)
      rw [h_step_7147, h_step_4535] at hi'
      linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
    · linarith [mul_le_mul_of_nonneg_left (hu ▸ max_le (f.aux_sym_189 _) h3 : u ≤ _) h_step_41078.le,
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
  · rw [AuxStruct18.aux_eq_lem_12958, Function.comp_id] at hbF
    linarith [mul_le_mul_of_nonneg_left hu1 h_step_41078.le, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : κ' ≤ κ / 4) h_step_41078.le) aux_sym_6804,
      le_mul_of_one_le_right (mul_nonneg h_step_41078.le hκ.le) hN]

end Liouville

end aux_sym_4249
