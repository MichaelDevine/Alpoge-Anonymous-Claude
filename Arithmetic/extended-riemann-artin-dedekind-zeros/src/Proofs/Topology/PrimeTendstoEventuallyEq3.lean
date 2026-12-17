module
public import Proofs.Prime.PrimeNnrealFinsetEq3
public import Proofs.Measure.MeasureIntegrableIntegralLe42
public import Proofs.Measure.MeasurableMeasureIntegrableLe64

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_10033 aux_sym_3844 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem dist_eq_lem_144 (x : M.F) : dist (x.aux_sym_366 1) x = √M.aux_sym_127 := by
  have h := dist_lem (x.aux_sym_366 1) x
  rw [← aux_sym_2604, ← aux_sym_2604, aux_sym_6440.aux_eq_lem_2540, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_2540,
      aux_sym_6440.aux_eq_lem_11344] at h
  rw [← Real.sqrt_sq dist_nonneg, h, aux_sym_3844.aux_sym_10508]
  congr 1
  ring

theorem eventually_filter_le_lem_66 (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (aux_decl_664 R z) z ≤ √M.aux_sym_127 + 1 := by
  filter_upwards [(aux_sym_6440.tendsto_nhds_lem_263 z).eventually (gt_mem_nhds one_pos)] with R hR
  have h₁ : dist (aux_decl_664 R z) (z.aux_decl_133 R) ≤ √M.aux_sym_127 := by
    rw [aux_decl_664, dist_comm]
    exact (aux_sym_6440.dist_le_lem_299 one_pos (z.aux_decl_133 R)).trans_eq (one_mul _)
  linarith [dist_triangle (aux_decl_664 R z) (z.aux_decl_133 R) z, dist_comm z (z.aux_decl_133 R)]

theorem le_of_dist_lem_11 {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (aux_sym_2804 x ^ 2 - aux_sym_2804 y ^ 2) / 2 ≤ 4 * c * (aux_sym_2804 z + 2 * c) := by
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h0 : ∀ w : M.F, 0 ≤ aux_sym_2804 w := fun w => dist_nonneg
  have hx' : aux_sym_2804 x ≤ aux_sym_2804 z + c := by unfold aux_sym_2804; linarith [dist_triangle x z 0]
  have hy' : aux_sym_2804 z - 3 * c ≤ aux_sym_2804 y := by unfold aux_sym_2804; linarith [dist_triangle z y 0, dist_comm y z]
  have hsq := pow_le_pow_left₀ (h0 x) hx' 2
  rcases le_or_gt (aux_sym_2804 z) (3 * c) with h | h
  · nlinarith [h0 z, sq_nonneg (aux_sym_2804 y), mul_nonneg (h0 z) (sub_nonneg.2 h)]
  · nlinarith [h0 z, pow_le_pow_left₀ (by linarith) hy' 2]

namespace AuxNs2746
variable (S : AuxNs2746 M)

theorem aux_le_lem_1778 {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    aux_sym_6360 (S.G.aux_decl_218 H ⊓ S.aux_sym_9554 θ H) ≤ aux_sym_6360 (S.L₀.step (H * S.h)) - aux_sym_6360 (S.L₀.step (H * S.h + θ)) := by
  rw [S.ge, aux_sym_9554]
  have hBA : S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) := S.L₀.anti (by linarith)
  have h0 : S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ)) ⊓ S.L₀.step (H * S.h + θ) = ⊥ :=
    eq_bot_iff.2
        ((inf_le_inf_right _ inf_le_right).trans
        (by rw [inf_comm]; exact (S.compl _).inf_eq_bot.le))
  have hm := aux_eq_lem_14465 (S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ))) (S.L₀.step (H * S.h + θ))
  rw [h0, aux_eq_zero_lem_1398] at hm
  linarith [aux_sym_4351.monotone (sup_le inf_le_left hBA : _ ⊓ S.L'.step (-(H * S.h + θ)) ⊔ _ ≤ _)]

theorem eventually_nhds_le_lem (hh : 0 < S.h) (ha : ∀ a, S.L₀.aux_decl_3 {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → aux_sym_6360 (aux_sym_9380 S.G (S.aux_sym_9554 θ) N) ≤ ε := by
  have h_step_11661 : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨n, hn₀, hn'⟩ := (((aux_sym_6440.tendsto_nhds_lem_78 S.L₀).eventually (gt_mem_nhds h_step_11661)).and
    ((aux_sym_6440.tendsto_nhds_lem_78 S.L').eventually (gt_mem_nhds h_step_11661))).exists
  obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) / S.h)
  have h_step_45501 : (n : ℝ) ≤ N * S.h := by rwa [div_le_iff₀ hh] at hN
  refine ⟨N, ?_⟩
  let f : ℝ → ℝ := fun θ =>
    ∑ i ∈ Finset.Ico (-(N : ℤ)) N, (aux_sym_6360 (S.L₀.step (i * S.h)) - aux_sym_6360 (S.L₀.step (i * S.h + θ)))
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have : Tendsto f (𝓝 0) (𝓝 (∑ i ∈ Finset.Ico (-(N : ℤ)) N,
        (aux_sym_6360 (S.L₀.step (i * S.h)) - aux_sym_6360 (S.L₀.step (i * S.h + 0))))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub ?_
      have hθ : Tendsto (fun θ : ℝ => (i : ℝ) * S.h + θ) (𝓝 0) (𝓝 ((i : ℝ) * S.h)) := by
        simpa using (continuous_id.const_add ((i : ℝ) * S.h)).tendsto (0 : ℝ)
      rw [add_zero]
      exact (aux_sym_6440.continuous_lem_199 S.L₀ (ha (i * S.h))).tendsto.comp hθ
    simpa using this
  filter_upwards [hf.eventually (gt_mem_nhds h_step_11661)] with θ hθ hθ₀
  have hsum : ∑ i ∈ Finset.Ico (-(N : ℤ)) N, aux_sym_6360 (S.G.aux_decl_218 i ⊓ S.aux_sym_9554 θ i) ≤ f θ :=
    Finset.sum_le_sum fun i _ => S.aux_le_lem_1778 hθ₀ i
  have h₁ : aux_sym_6360 (S.G.aux_decl_218 N) ≤ aux_sym_6360 (S.L₀.step n) := by
    rw [S.ge]; exact aux_sym_4351.monotone (S.L₀.anti (by push_cast; linarith))
  have h₂ : aux_sym_6360 (S.G.aux_sym_117 (-N)) ≤ aux_sym_6360 (S.L'.step n) := by
    rw [S.lt]; exact aux_sym_4351.monotone (S.L'.anti (by push_cast; linarith))
  change aux_sym_6360 (S.L₀.step n) < ε / 3 at hn₀
  change aux_sym_6360 (S.L'.step n) < ε / 3 at hn'
  linarith [finset_sum_le_lem_111 S.G (aux_sym_9554 := S.aux_sym_9554 θ) (T := N)]

variable [Infinite K]

def AuxNs177 (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : aux_sym_6093 M, dist (T.aux_decl_135.aux_sym_228.aux_sym_347 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem eventually_filter_ne_zero_lem_5 (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.AuxNs177 v Λ → ∀ᶠ R in atTop,
    (aux_sym_2804 (S.aux_sym_5829 hΛ R).x₁ ^ 2 - aux_sym_2804 ((S.aux_sym_5829 hΛ R).aux_decl_135.aux_sym_228.aux_sym_347 v) ^ 2) / 2 ≤ E * Λ := by
  have hm : 0 ≤ √M.aux_sym_127 := Real.sqrt_nonneg _
  refine ⟨4 * (2 * √M.aux_sym_127 + 1) * (aux_sym_2804 S.L₁ + 2 * (2 * √M.aux_sym_127 + 1)), fun Λ hΛ h_step_23900 hfix => ?_⟩
  filter_upwards [eventually_filter_le_lem_66 (Λ • S.L₀), eventually_filter_le_lem_66 (Λ • S.L₁),
    eventually_filter_le_lem_66 ((Λ • S.L').aux_sym_366 1)] with R h₀ h₁ h'
  have hf := hfix (S.aux_sym_5829 hΛ R)
  have e₀ : (S.aux_sym_5829 hΛ R).x₀ = aux_decl_664 R (Λ • S.L₀) := rfl
  have e₁ : (S.aux_sym_5829 hΛ R).x₁ = aux_decl_664 R (Λ • S.L₁) := rfl
  have e' : (S.aux_sym_5829 hΛ R).x' = aux_decl_664 R ((Λ • S.L').aux_sym_366 1) := rfl
  rw [e₀, e₁, e'] at hf
  have ht := dist_triangle (aux_decl_664 R ((Λ • S.L').aux_sym_366 1)) ((Λ • S.L').aux_sym_366 1) (Λ • S.L')
  have ha := dist_eq_lem_144 (Λ • S.L')
  have hx : dist (S.aux_sym_5829 hΛ R).x₁ (Λ • S.L₁) ≤ 2 * √M.aux_sym_127 + 1 := by rw [e₁]; linarith
  have hy : dist ((S.aux_sym_5829 hΛ R).aux_decl_135.aux_sym_228.aux_sym_347 v) (Λ • S.L₁) ≤ 3 * (2 * √M.aux_sym_127 + 1) := by linarith
  have h_step_46660 : (1 : ℝ) ≤ Λ := by exact_mod_cast h_step_23900
  refine (le_of_dist_lem_11 hx hy).trans ?_
  rw [aux_eq_lem_14871]
  nlinarith
      [mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg (2 * √M.aux_sym_127 + 1))) (sub_nonneg.2 h_step_46660),
    (dist_nonneg : 0 ≤ aux_sym_2804 S.L₁)]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem le_of_nnreal_lem_147 {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (aux_sym_6589 : v ≠ 0) (hfix : ∀ e, S.AuxNs177 v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    AuxStruct315.rel ((S.L₁.step β).linearMapDef_4 (S.G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ aux_sym_6360 (aux_sym_9380 S.G (S.aux_sym_9554 (1 / p ^ (j + a))) N) := by
  have hp : p.Prime := Fact.out
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨E, hE⟩ := S.eventually_filter_ne_zero_lem_5 v
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, n < p ^ J := ⟨n, Nat.lt_pow_self hp.one_lt⟩
  have key : ∀ m : ℕ, AuxStruct315.rel ((S.L₁.step β).linearMapDef_4 (S.G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) : M.Sub
      Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤
        aux_sym_6360 (aux_sym_9380 S.G (S.aux_sym_9554 (1 / p ^ (j + a))) N) + max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by
    intro m
    have hΛ : (p : ℝ≥0) ^ (j + a + m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hE _ hΛ (one_le_pow₀
        (by exact_mod_cast hp.one_lt.le)) (hfix _))
    set k := R₀ + N.natAbs + (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^
        (a + m) * n
      with hk
    have h_step_53081 : k ≤ p ^ (a + m) * (p ^ J * k) :=
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos)).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
    have hQ : ((p ^ (a + m) : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * S.h := by
      rw [hh]
      push_cast
      field_simp
      ring
    have hW : ((p ^ m : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * (1 / p ^ (j + a)) := by
      push_cast
      field_simp
      ring
    have hN : ((p ^ (a + m) : ℕ) : ℤ) * N ≤ ((p ^ (a + m) * (p ^ J * k) : ℕ) : ℤ) := by
      have : N.natAbs ≤ p ^ J * k :=
        (by omega : N.natAbs ≤ k).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
      rw [Nat.cast_mul (p ^ (a + m))]
      exact mul_le_mul_of_nonneg_left (Int.le_natAbs.trans (by exact_mod_cast this)) (by positivity)
    have hβ : (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^ (a + m) * n ≤
        p ^ (a + m) * (p ^ J * k) := by omega
    have hrel := S.aux_sym_7796 p hΛ hQ hW (pow_pos hp.pos m) (Nat.pow_le_pow_right hp.pos
        (by omega)) aux_sym_5952 rfl hN
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast hβ) aux_sym_6589
    have aux_sym_9403 := hR₀ (p ^ (a + m) * (p ^ J * k)) (by omega)
    have h₂ : E * (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) / ((p ^ m : ℕ) : ℝ) ^ 2 ≤
        max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m :=
      calc _ = E * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by push_cast; field_simp; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    linarith [div_le_div_of_nonneg_right aux_sym_9403 (by positivity : (0 : ℝ) ≤ ((p ^ m : ℕ) : ℝ) ^ 2)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max E 0 * (p : ℝ) ^ (j + a) / ε)
  have aux_sym_6094 : (m : ℝ) < (p : ℝ) ^ m := by exact_mod_cast Nat.lt_pow_self hp.one_lt
  have hle : max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m ≤ ε := by
    rw [div_le_iff₀ (pow_pos hp₀ m)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith [mul_lt_mul_of_pos_left aux_sym_6094 hε]
  linarith [key m]

theorem aux_sym_2126 {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.aux_decl_3 {a} = 0) {v : K × K} (aux_sym_6589 : v ≠ 0)
    (hfix : ∀ e, S.AuxNs177 v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).linearMapDef_4 (S.G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : p.Prime := Fact.out
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h_step_40773 : ∀ a : ℕ, 0 < 1 / (p : ℝ) ^ (j + a) := fun a => one_div_pos.2
      (pow_pos (by linarith) _)
  have hh₀ : 0 < S.h := by simpa [hh] using h_step_40773 0
  have hθ : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hp₁).comp (tendsto_atTop_mono (Nat.le_add_left · j) tendsto_id))
  refine AuxStruct315.aux_le_lem_4638 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.eventually_nhds_le_lem hh₀ ha (half_pos hε)
  have hleft : Tendsto (fun a : ℕ => β - n * S.h - 1 / (p : ℝ) ^ (j + a)) atTop
      (𝓝[<] (β - n * S.h)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := β - n * S.h)).sub hθ,
      Eventually.of_forall fun a => by simpa using h_step_40773 a⟩
  have aux_sym_1515 := (aux_sym_6440.tendsto_nhds_lem_297 S.L₁ _).comp hleft
  obtain ⟨a, ha₁, ha₂⟩ := ((hθ.eventually hN).and
    (aux_sym_1515.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))).exists
  have h_step_33355 : aux_sym_6360 (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) < aux_sym_6360 (S.L₁.step (β - n * S.h)) + ε /
      2 := ha₂
  have aux_sym_1561 : S.L₁.step (β - n * S.h) ≤ S.L₁.step (β - n * S.h - 1 / p ^ (j + a)) :=
    S.L₁.anti (by linarith [h_step_40773 a])
  have aux_sym_5024 : AuxStruct315.rel (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h)) =
      aux_sym_6360 (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) - aux_sym_6360 (S.L₁.step (β - n * S.h)) := by
    rw [AuxStruct315.aux_eq_lem_12754, sup_eq_left.2 aux_sym_1561]
    rfl
  have h_step_35581 := AuxStruct315.aux_le_lem_7259 (((S.L₁.step β).linearMapDef_4 (S.G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) : M.Sub
      Unit))
    (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h))
  linarith [S.le_of_nnreal_lem_147 p hh aux_sym_6589 hfix n a β N, ha₁ (h_step_40773 a).le]

end AuxNs2746
end aux_sym_4249.aux_sym_1256.AuxNs1007
