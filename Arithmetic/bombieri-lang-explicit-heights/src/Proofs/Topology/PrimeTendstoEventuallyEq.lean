module

public import Proofs.Prime.PrimeNnrealFinsetEq
public import Proofs.Measure.MeasureIntegrableIntegralLe8
public import Proofs.Measure.MeasurableMeasureIntegrableLe13

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
open aux_sym_10033 aux_sym_3844 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem dist_eq_lem_144 (x : M.F) : dist (x.aux_sym_366 1) x = √M.aux_sym_127 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_lem, ← aux_sym_2604, ← aux_sym_2604, aux_sym_6440.aux_eq_lem_2540, aux_sym_6440.aux_eq_lem_12527,
    aux_sym_6440.aux_eq_lem_2540, aux_sym_6440.aux_eq_lem_11344]
  congr 1
  rw [show aux_sym_4249.aux_sym_127 (M.Sub Unit) = M.aux_sym_127 from rfl]
  ring

theorem eventually_filter_le_lem_66 (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (aux_decl_664 R z) z ≤ √M.aux_sym_127 + 1 := by
  filter_upwards [(aux_sym_6440.tendsto_nhds_lem_263 z).eventually_le_const one_pos] with R hR
  refine (dist_triangle_left _ _ (z.aux_decl_133 R)).trans (add_le_add ?_ (by rwa [dist_comm]))
  exact (aux_sym_6440.dist_le_lem_299 one_pos _).trans_eq (one_mul _)

theorem le_of_dist_lem_11 {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (aux_sym_2804 x ^ 2 - aux_sym_2804 y ^ 2) / 2 ≤ 4 * c * (aux_sym_2804 z + 2 * c) := by
  have h₁ : aux_sym_2804 x ≤ dist x z + aux_sym_2804 z := dist_triangle x z 0
  have h₂ : aux_sym_2804 y ≤ dist y z + aux_sym_2804 z := dist_triangle y z 0
  have h₃ : aux_sym_2804 z ≤ dist y z + aux_sym_2804 y := dist_comm y z ▸ dist_triangle z y 0
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h₄ : (aux_sym_2804 x - aux_sym_2804 y) * (aux_sym_2804 x + aux_sym_2804 y) ≤ 4 * c * (2 * aux_sym_2804 z + 4 * c) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (aux_sym_6881 x) (aux_sym_6881 y)) (by positivity)
  linarith

namespace AuxNs2746
variable (S : AuxNs2746 M)

theorem aux_le_lem_1778 {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    aux_sym_6360 (S.G.aux_decl_218 H ⊓ S.aux_sym_9554 θ H) ≤ aux_sym_6360 (S.L₀.step (H * S.h)) - aux_sym_6360 (S.L₀.step (H * S.h + θ)) := by
  have h := aux_eq_lem_14465 (S.G.aux_decl_218 H ⊓ S.aux_sym_9554 θ H) (S.L₀.step (H * S.h + θ))
  have bot : S.G.aux_decl_218 H ⊓ S.aux_sym_9554 θ H ⊓ S.L₀.step (H * S.h + θ) = ⊥ := by
    rw [inf_assoc, inf_comm (S.aux_sym_9554 θ H), aux_sym_9554, (S.compl _).inf_eq_bot, inf_bot_eq]
  have le : S.G.aux_decl_218 H ⊓ S.aux_sym_9554 θ H ⊔ S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) :=
    sup_le (inf_le_left.trans (S.ge H).le) (S.L₀.anti (by linarith))
  rw [bot, aux_eq_zero_lem_1398] at h
  linarith [aux_le_lem_1915 le]

theorem eventually_nhds_le_lem (hh : 0 < S.h) (ha : ∀ a, S.L₀.aux_decl_3 {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → aux_sym_6360 (aux_sym_9380 S.G (S.aux_sym_9554 θ) N) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₀, h'⟩ := (((aux_sym_6440.tendsto_nhds_lem_78 S.L₀).eventually_le_const h3).and
    ((aux_sym_6440.tendsto_nhds_lem_78 S.L').eventually_le_const h3)).exists
  obtain ⟨N, hN⟩ := exists_nat_ge (n / S.h)
  have hN : (n : ℝ) ≤ N * S.h := (div_le_iff₀ hh).1 hN
  have lim : Tendsto (fun θ : ℝ => ∑ H ∈ Finset.Ico (-N : ℤ) N,
      (aux_sym_6360 (S.L₀.step (H * S.h)) - aux_sym_6360 (S.L₀.step (H * S.h + θ)))) (𝓝 0) (𝓝 (∑ _H ∈ Finset.Ico (-N : ℤ) N, 0)) := by
    refine tendsto_finsetSum _ fun H _ => ?_
    have : Tendsto (fun θ : ℝ => H * S.h + θ) (𝓝 0) (𝓝 (H * S.h)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (H * S.h)
    have := ((S.L₀.continuous_lem_199 (ha _)).tendsto.comp this).const_sub (val (S.L₀.step (H * S.h)))
    rwa [sub_self] at this
  rw [Finset.sum_const_zero] at lim
  refine ⟨N, (lim.eventually_le_const h3).mono fun θ hθ h => (finset_sum_le_lem_111 _).trans ?_⟩
  have t₀ : aux_sym_6360 (S.G.aux_decl_218 N) ≤ ε / 3 := by
    rw [S.ge]; exact (aux_le_lem_1915 (S.L₀.anti (by simpa using hN))).trans h₀
  have t' : aux_sym_6360 (S.G.aux_sym_117 (-N)) ≤ ε / 3 := by
    rw [S.lt]; exact (aux_le_lem_1915 (S.L'.anti (by simpa using hN))).trans h'
  linarith [Finset.sum_le_sum fun H (_ : H ∈ Finset.Ico (-N : ℤ) N) => S.aux_le_lem_1778 h H]

variable [Infinite K]

def AuxNs177 (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : aux_sym_6093 M, dist (T.aux_decl_135.aux_sym_228.aux_sym_347 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem eventually_filter_ne_zero_lem_5 (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.AuxNs177 v Λ → ∀ᶠ R in atTop,
    (aux_sym_2804 (S.aux_sym_5829 hΛ R).x₁ ^ 2 - aux_sym_2804 ((S.aux_sym_5829 hΛ R).aux_decl_135.aux_sym_228.aux_sym_347 v) ^ 2) / 2 ≤ E * Λ := by
  set c : ℝ := 2 * √M.aux_sym_127 + 1 with hc
  have μ := Real.sqrt_nonneg M.aux_sym_127
  refine ⟨4 * c * (aux_sym_2804 S.L₁ + 2 * c), fun Λ hΛ h₁ hfix => ?_⟩
  filter_upwards [eventually_filter_le_lem_66 (Λ • S.L₀), eventually_filter_le_lem_66 (Λ • S.L₁),
    eventually_filter_le_lem_66 ((Λ • S.L').aux_sym_366 1)] with R d₀ d₁ d'
  have d'' := dist_triangle (aux_decl_664 R ((Λ • S.L').aux_sym_366 1)) ((Λ • S.L').aux_sym_366 1) (Λ • S.L')
  rw [dist_eq_lem_144] at d''
  have hx : dist (S.aux_sym_5829 hΛ R).x₁ (Λ • S.L₁) ≤ c := d₁.trans (by linarith)
  have hy : dist ((S.aux_sym_5829 hΛ R).aux_decl_135.aux_sym_228.aux_sym_347 v) (Λ • S.L₁) ≤ 3 * c :=
    (hfix _).trans ((add_le_add (add_le_add d₀ d₁) d'').trans (by linarith))
  refine (le_of_dist_lem_11 hx hy).trans ?_
  have : (1 : ℝ) ≤ Λ := h₁
  rw [aux_eq_lem_14871, mul_assoc (4 * c)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem le_of_nnreal_lem_147 {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (aux_sym_6589 : v ≠ 0) (hfix : ∀ e, S.AuxNs177 v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    AuxStruct315.rel ((S.L₁.step β).linearMapDef_4 (S.G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ aux_sym_6360 (aux_sym_9380 S.G (S.aux_sym_9554 (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := S.eventually_filter_ne_zero_lem_5 v
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b + aux_sym_6360 (aux_sym_9380 S.G (S.aux_sym_9554 (1 / p ^ (j + a))) N)) atTop
      (𝓝 (0 + _)) := ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (S.aux_sym_7796 p hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ aux_sym_6589).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

theorem aux_sym_2126 {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.aux_decl_3 {a} = 0) {v : K × K} (aux_sym_6589 : v ≠ 0)
    (hfix : ∀ e, S.AuxNs177 v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).linearMapDef_4 (S.G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => AuxStruct315.aux_le_lem_4638 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.eventually_nhds_le_lem (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (AuxStruct315.aux_le_lem_9646 _ (S.L₁.anti (by linarith))).trans
    ((S.le_of_nnreal_lem_147 p hh aux_sym_6589 hfix n a β N).trans (h₁ (by positivity)))

end AuxNs2746
end aux_sym_4249.aux_sym_1256.AuxNs1007
