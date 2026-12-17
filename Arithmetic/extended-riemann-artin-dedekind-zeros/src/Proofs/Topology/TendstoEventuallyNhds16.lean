module

public import Proofs.Matrix.MatrixTendstoEventuallyInjective2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4474
open AuxNs1256
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset auxDef_9505} {E : Finset ℝ}

theorem aux_lem_26103 [DecidableEq ρ] [DecidableEq ρ'] {Q : aux_sym_1917 auxDef_9505 → Prop} {s : aux_sym_10109 auxDef_9505 ρ κ}
    {s' : aux_sym_10109 auxDef_9505 ρ' κ'} (hs : s.AuxNs91 Q) (hs' : s'.AuxNs91 Q) : (s.aux_sym_39 s').AuxNs91 Q := by
  refine ⟨Sum.rec hs.1 hs'.1, ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩

theorem aux_lt_lem_681 [DecidableEq ρ] [Nonempty ρ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) :
    ∀ e ∈ E, 0 < e :=
  (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1

theorem tendsto_nhds_lem_289 : Tendsto (fun p : ℕ × ℕ => aux_sym_197 p.2) aux_sym_7389 (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  simpa [aux_sym_197, Function.comp_def] using
    h.sqrt.comp (tendsto_atTop.2 fun j => (eventually_le_lem_15 j).mono fun p hp => hp.2)

theorem tendsto_filter_lem_12 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) aux_sym_7389 atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.2 fun b =>
    eventually_curry_iff.2 <|
      (eventually_ge_atTop b).mono fun _ h => Eventually.of_forall fun _ => h

theorem le_of_tendsto_eventually_lem_10 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f auxDef_5681 (𝓝 a))
    (hg : Tendsto g auxDef_5681 (𝓝 b)) (K K' : ℝ)
    (h : ∀ᶠ p in aux_sym_7389, f p ≤ g p + K * aux_sym_197 p.2 + K' / p.1) : a ≤ b := by
  have hle : (auxDef_5681 : Filter (ℕ × ℕ)) ≤ aux_sym_7389 := Ultrafilter.of_le aux_sym_7389
  have h1 := (hg.add ((tendsto_nhds_lem_289.const_mul K).mono_left hle)).add
    ((tendsto_const_nhds (x := K')).div_atTop tendsto_filter_lem_12 |>.mono_left hle)
  simp only [mul_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (hle h)

theorem eq_of_tendsto_eventually_lem_3 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f auxDef_5681 (𝓝 a))
    (hg : Tendsto g auxDef_5681 (𝓝 b)) (h : ∀ᶠ p in aux_sym_7389, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (Ultrafilter.of_le aux_sym_7389 h)

variable (Φ : AuxNs6462 F I E)

theorem aux_eq_lem_13317 {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (finsetDef_450 E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.aux_sym_3134, Flat.aux_eq_lem_6618, Φ.aux_sym_6103 p hp, aux_eq_lem_11216, aux_eq_lem_11216]
  congr 1
  ext
  simp

theorem aux_le_lem_9700 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * aux_sym_197 p.2 := by
  obtain ⟨K, hK⟩ := aux_le_lem_1295 hE
  exact ⟨K, fun p hp => by rw [Φ.aux_sym_6103 p hp]; exact hK p.2 p.1 (Nat.cast_nonneg _)⟩

theorem aux_le_lem_2589 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (aux_sym_363 E) ≤ K * aux_sym_197 p.2 := by
  obtain ⟨n, e, he⟩ := aux_lem_16527 hE
  refine ⟨e (Fin.last n), fun p => ?_⟩
  have : Nonempty (aux_sym_363 E) := ⟨⟨_, aux_mem_lem_1098⟩⟩
  rw [Φ.aux_sym_3134, Flat.aux_eq_lem_6618]
  exact aux_le_lem_626 hE p.2 (he.aux_sym_189 _) he.aux_le_lem_3

private theorem exp_log_le_lem_115 {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤
      Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have h_step_41509 : 0 < G := hL.trans_le hG
  have aux_sym_989 : 0 < b := one_pos.trans_le hb
  set x := t / b / G with hx
  have h1 : |x| ≤ 1 := by
    rw [hx, abs_div, abs_div, abs_of_pos aux_sym_989, abs_of_pos h_step_41509, div_div, div_le_one (by positivity)]
    nlinarith
  have aux_sym_5417 : Real.exp (L * Real.log b / G) ≤ b := by
    rw [← Real.exp_log aux_sym_989, Real.exp_le_exp, Real.exp_log aux_sym_989, div_le_iff₀ h_step_41509]
    nlinarith [Real.log_nonneg hb]
  have hx2 : b * x ^ 2 ≤ K ^ 2 / (G * L) := by
    rw [hx, div_div, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2)
      (mul_le_mul_of_nonneg_left (hG.trans (le_mul_of_one_le_left h_step_41509.le hb)) (mul_pos aux_sym_989 h_step_41509).le)
      (by positivity) (sq_nonneg K)]
  rw [show (t / b + L * (Real.log b + c)) / G = L * c / G + (L * Real.log b / G + x) by
    rw [hx]; ring, Real.exp_add, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc _ ≤ b * (1 + x + x ^ 2) := mul_le_mul aux_sym_5417
        (by linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2])
        (Real.exp_pos _).le aux_sym_989.le
    _ = b + t / G + b * x ^ 2 := by rw [hx]; field_simp
    _ ≤ _ := by linarith

theorem log_le_of_exp_lem_24 {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (ht : |t| ≤ K) (ht' : |t'| ≤ K)
    (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have h_step_41509 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  set y := a / G - L * c / G - Real.log (b + b') with hy
  have h3 : Real.exp (a / G) = Real.exp (L * c / G) * ((b + b') * Real.exp y) := by
    rw [hy, Real.exp_sub, Real.exp_sub, Real.exp_log hB]
    field_simp
  have h5 : (b + b') * (y + 1) ≤ (b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (L * c / G))
    calc _ ≤ Real.exp (a / G) := h3 ▸ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hB.le) (Real.exp_pos _).le
      _ ≤ _ := h.trans (add_le_add (exp_log_le_lem_115 hL hG hK hb ht) (exp_log_le_lem_115 hL hG hK hb' ht'))
      _ = _ := by ring
  have aux_sym_10106 := mul_nonneg h_step_41509.le (sub_nonneg.2 h5)
  have h7 : G * ((b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) - (b + b') * (y + 1)) =
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L -
        (b + b') * (a - L * (Real.log (b + b') + c)) := by
    rw [hy]; field_simp; ring
  linarith

end aux_sym_4249.AuxNs65.AuxNs4474
