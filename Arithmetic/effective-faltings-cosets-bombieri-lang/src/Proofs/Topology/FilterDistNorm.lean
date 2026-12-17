module

public import Proofs.Euclidean.EuclideanFilterDistLe
public import Proofs.Topology.FilterExpLog3

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → AuxNs119} {e : aux_sym_7379 → Λ}

open Classical in
noncomputable def finsetDef_94 (e : aux_sym_7379 → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ auxDef_13736 e z.1 z.2}

theorem aux_iff_lem_708 {p q : Λ} : (p, q) ∈ finsetDef_94 e ↔ p ≠ q ∧ auxDef_13736 e p q := by simp [finsetDef_94]

theorem aux_nonempty_lem_30 (he : ∀ l, pos (e l) = euclideanDef_3 l) : (finsetDef_94 e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), aux_iff_lem_708.2 ⟨fun h => ?_, aux_lem_2040 he _ _⟩⟩
  simpa using aux_injective_lem_252 ((he _).symm.trans ((congrArg pos h).trans (he _)))

theorem of_dist_log_lem (he : ∀ l, pos (e l) = euclideanDef_3 l) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p) → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (aux_sym_3318 : ∀ f : AuxStruct18 Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ finsetDef_94 e, f.d z.1 z.2 ≤ s * dist (pos z.1) (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (aux_sym_2072 (ℓ i) id) + ρ i * s ≤ f.val (aux_sym_2072 b id))
    (h : ∀ f : AuxStruct18 Λ, f.IsMonotoneForDyadicRestriction → (∀ p q, auxDef_13736 e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (aux_sym_2072 (ℓ i) id) + ρ i ≤ f.val (aux_sym_2072 b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (aux_sym_2072 x id) + f.val (aux_sym_2072 b id)) :
    AuxNs3436 AuxNs5159.aux_decl_103 (push e (aux_sym_4875 Q)) (aux_sym_6806 x b) := by
  have : Nonempty Λ := ⟨e (0, true)⟩
  refine AuxNs3436.aux_lem_24432 (hx.1.aux_sym_6806 hb.1) (aux_ne_zero_lem_132 hx.2 hb.2) fun f hf => ?_
  rw [f.push', f.mul _ _ _ hx.2 hb.2]
  refine (log_card_le_lem_46 f e Q).trans ?_
  obtain ⟨s, hs, hd, aux_sym_1515⟩ := aux_sym_3318 f
  have hd' : ∀ p q, auxDef_13736 e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    by_cases hp : p = q
    · rw [hp, f.aux_sym_5506, dist_self, mul_zero]
    · exact hd (p, q) (aux_iff_lem_708.2 ⟨hp, hpq⟩)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := mul_le_mul_of_nonneg_right (sum_le_of_dist_lem_4 he f le_rfl hd') (Real.log_natCast_nonneg (Fintype.card Q))
    linarith [f.aux_sym_189 (aux_sym_2072 x id), f.aux_sym_189 (aux_sym_2072 b id)]
  have h1 := h (f.aux_sym_226 s⁻¹ (inv_nonneg.2 hs.le)) (AuxStruct18.AuxNs462.aux_sym_226 hf _ _)
    (fun p q hpq => by rw [AuxStruct18.aux_eq_lem_10586, inv_mul_le_iff₀ hs]; exact hd' p q hpq) fun i hi => by
      rw [AuxStruct18.aux_eq_lem_1466, AuxStruct18.aux_eq_lem_1466, le_inv_mul_iff₀ hs]
      refine le_trans (le_of_eq ?_) (aux_sym_1515 i hi)
      field_simp
  simp only [AuxStruct18.aux_eq_lem_1466, AuxStruct18.aux_eq_lem_10586, ← mul_sum, ← mul_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hs)

end

theorem log_le_lem_647 {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 := by
  have h1 := Real.one_lt_exp_iff.2 hy
  have h2 := Nat.le_ceil (Real.exp y)
  refine ⟨⌈Real.exp y⌉₊, Nat.one_lt_cast.1 (h1.trans_le h2), (Real.le_log_iff_exp_le (by linarith)).2 h2,
    (Real.log_le_iff_le_exp (by linarith)).2 ((Nat.ceil_lt_add_one (by linarith)).le.trans ?_)⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1]

theorem aux_lem_8918 {ι : Type} [Fintype ι] (l : ι → AuxNs835 AuxNs119) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).sumLogIndexCard) ≤ δ := by
  have h0 : ∀ i, 0 ≤ (l i).sumLogIndexCard := fun i => (l i).aux_lem_3916.aux_sym_189
  have hS : 0 ≤ ∑ i, (l i).sumLogIndexCard := sum_nonneg fun i _ => h0 i
  refine ⟨min (κ / 4) (δ / (4 * (∑ i, (l i).sumLogIndexCard + 1))), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), fun i => ?_⟩
  have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (κ / 4) (δ / (4 * (∑ i, (l i).sumLogIndexCard + 1))))
  have h2 : 0 ≤ min (κ / 4) (δ / (4 * (∑ i, (l i).sumLogIndexCard + 1))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => h0 i) (mem_univ i)) h2
  linarith

theorem dist_norm_ne_zero_lem (F : Flat) (hF : F.IsMonotoneForDyadicRestriction) (hF' : F.AuxNs5223) {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : ι → AuxNs835 AuxNs119) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → AuxNs119) (e : aux_sym_7379 → Λ) (π : AuxNs119 → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanDef_3 l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : AuxNs835 AuxNs119) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.sumLogIndexCard ≤ N →
        (∀ G : Flat, G.IsMonotoneForDyadicRestriction → G.AuxNs5223 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          AuxNs3436 AuxNs5159.aux_decl_103 (push e (aux_sym_4875 (Fin w))) (aux_sym_6806 (aux_sym_9569 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (aux_sym_2072 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', h_step_38004, h_step_44076⟩ := aux_lem_8918 l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := dist_norm_le_lem_4 F l hl hκ' h_step_44076
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := dist_norm_le_lem hκ'
  have : Nonempty Λ := ⟨e (0, true)⟩
  choose q hq hint using fun i => aux_lem_3193 (l i).T
  have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hq i).ne'
  set ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ := fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T)
  have hℓ : ∀ (f : AuxStruct18 Λ) i, f.val (aux_sym_2072 (ℓ i) id) = f.val (aux_sym_2072 (l i).T (π ∘ (l i).y)) := fun f i =>
    (f.push' _ _ _).trans (f.smul (hq' i) _ _)
  have h_step_41150 : ℓ i₀ ≠ 0 := aux_ne_zero_lem_129 (smul_ne_zero (hq' i₀) h₀) _
  have h_step_6743 : ∀ f : AuxStruct18 Λ, f.val (aux_sym_2072 (ℓ i₀) id) = 0 := fun f =>
    (hℓ f i₀).trans (f.aux_sym_10984 _ _ fun u v => by rw [Subsingleton.elim u v])
  obtain ⟨c, hc, h_step_51586⟩ := exp_log_ne_zero_lem_10 (A := fun i _ => ∀ v, (l i).X v) (E := finsetDef_94 e)
    (len := fun z => dist (pos z.1) (pos z.2)) (ℓ := ℓ) (F.aux_sym_254 pos) (aux_nonempty_lem_30 he)
    (fun z hz => dist_pos.2 (hpos.ne (aux_iff_lem_708.1 hz).1)) (fun z _ => by rw [AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423])
    (fun i => (hint i).push _) h_step_41150
  obtain ⟨ϱ, h_step_2350⟩ := exists_nat_gt (2 * c / κ)
  have h_step_41078 : (0 : ℝ) < ϱ := lt_of_le_of_lt (by positivity) h_step_2350
  rw [div_lt_iff₀ hκ] at h_step_2350
  set M := ∑ i, (F.aux_sym_254 pos).val (aux_sym_2072 (ℓ i) id)
  have hM : ∀ i, (F.aux_sym_254 pos).val (aux_sym_2072 (ℓ i) id) ≤ M := fun i =>
    single_le_sum (f := fun i => (F.aux_sym_254 pos).val (aux_sym_2072 (ℓ i) id)) (fun i _ => AuxStruct18.aux_sym_189 _ _) (mem_univ i)
  have aux_sym_7333 : 0 ≤ M := (AuxStruct18.aux_sym_189 _ _).trans (hM i₀)
  set α := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 < α := by positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have aux_sym_9449 : 0 < t := by positivity
  have hB₁ : (0 : ℝ) ≤ ϱ * Fintype.card Λ := by positivity
  have hB₂ : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1),
    he, fun p hp => (hπ p hp).1.trans (by linarith), Nat.cast_pos.1 h_step_41078, by linarith,
    fun x N v hx hx0 hy hN h_step_14239 aux_sym_6589 => ?_⟩
  have aux_sym_6804 : 0 < N := by linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ := log_le_lem_647 (mul_pos aux_sym_9449 aux_sym_6804)
  have h_step_12062 : 0 ≤ 2 * κ' * N := by positivity
  have h_step_54789 : v ≤ N := by
    have := F.aux_le_lem_2997 (x.aux_lem_3916.mono h_step_14239) 0 zero_le_one fun u => by simpa [F.aux_sym_8423] using hy u
    linarith [aux_sym_6589 F hF hF' fun i => by linarith]
  obtain ⟨u, hu0, huv, h_step_28530, hu⟩ : ∃ u, 0 ≤ u ∧ v - 2 * κ' * N ≤ u ∧ u ≤ N ∧
      ∀ r, 0 ≤ r → v - 2 * κ' * N ≤ r → u ≤ r :=
    ⟨max 0 (v - 2 * κ' * N), le_max_left .., le_max_right .., max_le aux_sym_6804.le (by linarith), fun _ => max_le⟩
  have h_step_38379 : ϱ * u ≤ ϱ * N := by gcongr
  have h_step_28392 : 0 ≤ ϱ * u := by positivity
  set a := ⌈4 * ϱ / δ * N⌉₊
  have ha₁ : ϱ * N ≤ a * (δ / 4) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * ϱ / δ * N)) (by positivity : 0 ≤ δ / 4)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have ha₂ : a ≤ α * N := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [hα]; linarith)
  have h_step_49650 : ϱ * N ≤ γ * Real.log w := by
    have h1 : ϱ / γ * N ≤ t * N := by gcongr; rw [ht]; linarith [mul_nonneg hα0.le aux_sym_7333]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hw₁) hγ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at h2
  have hΓ : ∀ i, a * (F.aux_sym_254 pos).val (aux_sym_2072 (ℓ i) id) ≤ 32 * Real.log w - ϱ * u := fun i => by
    have h1 := mul_le_mul ha₂ (hM i) (AuxStruct18.aux_sym_189 _ _) (by positivity)
    have h2 : 0 ≤ ϱ / γ * N := by positivity
    have h3 := Real.log_natCast_nonneg w
    rw [ht] at hw₁
    linarith
  obtain ⟨Y, _, b, hb, aux_sym_989, hY, hbz, h_step_9688, aux_sym_3318⟩ := h_step_51586 a _ hΓ
  have hsize : c * (32 * Real.log w - ϱ * u + a + 1) ≤
      (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have h1 : c * (32 * Real.log w - ϱ * u + a + 1) ≤ c * ((32 * (t + 1) + α + 1) * N) := by
      gcongr
      linarith
    have h2 : 0 ≤ (ϱ * Fintype.card Λ + (t + 1)) * N := by positivity
    linarith
  refine ⟨w, Y, inferInstance, b, hw, hb, ?_, hY.trans hsize, fun z => (hbz z).trans (Real.exp_le_exp.2 hsize),
    ?_, ?_⟩
  · have : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
    refine of_dist_log_lem he _ ⟨(hx.push _).aux_sym_9569 _, aux_sym_9249 (aux_ne_zero_lem_129 hx0 _) _⟩ ⟨hb, aux_sym_989⟩ ℓ a _ aux_sym_3318
      fun f hf hd hfb => ?_
    have hx' : 0 ≤ f.val (aux_sym_2072 x.T (π ∘ x.y)) := f.aux_sym_189 _
    have h_step_45177 : 0 ≤ ϱ * f.val (aux_sym_2072 x.T (π ∘ x.y)) := by positivity
    have aux_sym_5417 := Real.log_natCast_nonneg w
    have h_step_6485 := mul_le_mul_of_nonneg_right (sum_le_of_dist_lem_4 (s := 1) he f zero_le_one (by simpa using hd)) aux_sym_5417
    have hgauge := hfb i₀ h_step_41150
    rw [h_step_6743, h_step_6743] at hgauge
    rw [f.pow, f.push', Fintype.card_fin, Function.id_comp]
    rcases hcases Λ pos e π he hπ x N v hy h_step_14239 aux_sym_6589 f hf hd with h | ⟨i, h⟩ | h
    ·
      linarith [mul_le_mul_of_nonneg_right h aux_sym_5417]
    ·
      have h' : (F.aux_sym_254 pos).val (aux_sym_2072 (ℓ i) id) + δ / 4 ≤ f.val (aux_sym_2072 (ℓ i) id) := by rwa [hℓ, hℓ]
      have hi : ℓ i ≠ 0 := fun h0 => by
        rw [h0, f.zero, AuxStruct18.zero] at h'
        linarith
      linarith [hfb i hi, mul_le_mul_of_nonneg_left h' a.cast_nonneg]
    ·
      linarith [mul_le_mul_of_nonneg_left (hu _ hx' h) h_step_41078.le]
  · have : 0 ≤ (ϱ * Fintype.card Λ + c * (32 * (t + 1) + α + 1)) * N := by positivity
    linarith
  · have h1 : ϱ * κ ≤ ϱ * κ * N := le_mul_of_one_le_right (by positivity) hN
    have h2 := mul_le_mul_of_nonneg_left huv h_step_41078.le
    have h3 := mul_le_mul_of_nonneg_left h_step_38004 (by positivity : 0 ≤ ϱ * N)
    have h4 : F.val (aux_sym_2072 b pos) ≤ 32 * Real.log w - ϱ * u + c := h_step_9688
    linarith

end Liouville

end aux_sym_4249
