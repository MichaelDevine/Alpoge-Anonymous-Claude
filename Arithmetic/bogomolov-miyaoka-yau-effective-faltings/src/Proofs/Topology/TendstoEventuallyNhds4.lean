module

public import Proofs.Matrix.MatrixTendstoEventuallyInjective

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4474
open AuxNs1256
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset auxDef_9505} {E : Finset ℝ}

theorem aux_lem_26103 [DecidableEq ρ] [DecidableEq ρ'] {Q : aux_sym_1917 auxDef_9505 → Prop} {s : aux_sym_10109 auxDef_9505 ρ κ} {s' : aux_sym_10109 auxDef_9505 ρ' κ'}
    (hs : s.AuxNs91 Q) (hs' : s'.AuxNs91 Q) : (s.aux_sym_39 s').AuxNs91 Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩

theorem aux_lt_lem_681 [DecidableEq ρ] [Nonempty ρ] {s : aux_sym_10109 auxDef_9505 ρ κ} (hs : s.AuxNs91 (aux_sym_141 I E)) : ∀ e ∈ E, 0 < e :=
  let ⟨i, _⟩ := hs.2 (Classical.arbitrary ρ)
  (hs.1 i).2.2.1

theorem tendsto_nhds_lem_289 : Tendsto (fun p : ℕ × ℕ => aux_sym_197 p.2) aux_sym_7389 (𝓝 0) := by
  have h1 : Tendsto aux_sym_197 atTop (𝓝 0) := Real.sqrt_zero ▸
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).sqrt
  exact h1.comp (tendsto_atTop.2 fun j => (eventually_le_lem_15 j).mono fun _ h => h.2)

theorem tendsto_filter_lem_12 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) aux_sym_7389 atTop :=
  tendsto_atTop.2 fun a => eventually_curry_iff.2
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop a).mono fun _ h => .of_forall fun _ => h)

theorem le_of_tendsto_eventually_lem_10 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f auxDef_5681 (𝓝 a)) (hg : Tendsto g auxDef_5681 (𝓝 b))
    (K K' : ℝ) (h : ∀ᶠ p in aux_sym_7389, f p ≤ g p + K * aux_sym_197 p.2 + K' / p.1) : a ≤ b := by
  have hU : (auxDef_5681 : Filter (ℕ × ℕ)) ≤ aux_sym_7389 := Ultrafilter.of_le _
  have h1 := (hg.add ((tendsto_nhds_lem_289.mono_left hU).const_mul K)).add
    ((tendsto_const_nhds (x := K')).div_atTop (tendsto_filter_lem_12.mono_left hU))
  rw [mul_zero, add_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (h.filter_mono hU)

theorem eq_of_tendsto_eventually_lem_3 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f auxDef_5681 (𝓝 a)) (hg : Tendsto g auxDef_5681 (𝓝 b))
    (h : ∀ᶠ p in aux_sym_7389, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (h.filter_mono (Ultrafilter.of_le _))

variable (Φ : AuxNs6462 F I E)

theorem aux_eq_lem_13317 {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (finsetDef_450 E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.aux_sym_3134, Φ.aux_sym_6103 p hp, F.aux_eq_lem_6618, aux_eq_lem_11216, aux_eq_lem_11216]
  congr 1
  exact Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩

theorem aux_le_lem_9700 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * aux_sym_197 p.2 :=
  (aux_le_lem_1295 hE).imp fun _ h p hp => Φ.aux_sym_6103 p hp ▸ h p.2 p.1 p.1.cast_nonneg

theorem aux_le_lem_2589 (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (aux_sym_363 E) ≤ K * aux_sym_197 p.2 := by
  obtain ⟨n, e, he⟩ := aux_lem_16527 hE
  have : Nonempty (aux_sym_363 E) := ⟨⟨_, aux_mem_lem_1098⟩⟩
  exact ⟨e (Fin.last n), fun p =>
    ((Φ.aux_sym_3134 p _).trans (F.aux_eq_lem_6618 _)).trans_le (aux_le_lem_626 hE p.2 (he.aux_sym_189 _) he.aux_le_lem_3)⟩

private theorem exp_log_le_lem_115 {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤ Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have h_step_41509 : 0 < G := hL.trans_le hG
  have aux_sym_989 : 0 < b := one_pos.trans_le hb
  have hx : |t / b / G| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos aux_sym_989, abs_of_pos h_step_41509, div_le_one h_step_41509]
    exact (div_le_self (abs_nonneg t) hb).trans (ht.trans (hK.trans hG))
  have h1 : Real.exp (L * Real.log b / G) ≤ b := by
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log aux_sym_989)
    rw [div_le_iff₀' h_step_41509]
    exact mul_le_mul_of_nonneg_right hG (Real.log_nonneg hb)
  have h2 : b * (t / b / G) ^ 2 ≤ K ^ 2 / (G * L) := by
    have aux_sym_4050 : t ^ 2 ≤ K ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc b * (t / b / G) ^ 2 = t ^ 2 / (G * (b * G)) := by field_simp
      _ ≤ K ^ 2 / (G * L) := by
        gcongr
        exact hG.trans (le_mul_of_one_le_left h_step_41509.le hb)
  have h3 : b * Real.exp (t / b / G) ≤ b + t / G + K ^ 2 / (G * L) := by
    have h4 := mul_le_mul_of_nonneg_left (le_of_abs_le (Real.abs_exp_sub_one_sub_id_le hx)) aux_sym_989.le
    have h5 : b * (t / b / G) = t / G := by field_simp
    linarith
  calc Real.exp ((t / b + L * (Real.log b + c)) / G)
      = Real.exp (L * c / G) * (Real.exp (L * Real.log b / G) * Real.exp (t / b / G)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3) (Real.exp_pos _).le

theorem log_le_of_exp_lem_24 {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (ht : |t| ≤ K) (ht' : |t'| ≤ K) (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have h_step_41509 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  have h1 := h.trans (add_le_add (exp_log_le_lem_115 hL hG hK hb ht) (exp_log_le_lem_115 hL hG hK hb' ht'))
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / G - L * c / G - Real.log (b + b'))) hB.le
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hB, mul_div_cancel₀ _ hB.ne'] at h2
  rw [← mul_add, ← div_le_iff₀' (Real.exp_pos _)] at h1
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) h_step_41509.le
  have e1 : G * ((b + b') * (a / G - L * c / G - Real.log (b + b') + 1)) =
      (b + b') * (a - L * c - G * Real.log (b + b') + G) := by field_simp
  have e2 : G * (b + t / G + K ^ 2 / (G * L) + (b' + t' / G + K ^ 2 / (G * L))) =
      (b + b') * G + t + t' + 2 * K ^ 2 / L := by field_simp; ring
  linarith

end aux_sym_4249.AuxNs65.AuxNs4474
