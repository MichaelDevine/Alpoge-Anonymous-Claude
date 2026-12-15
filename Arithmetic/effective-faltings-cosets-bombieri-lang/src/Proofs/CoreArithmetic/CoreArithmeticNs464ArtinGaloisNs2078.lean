module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs760
public import Proofs.CoreArithmetic.CoreArithmeticNs464CoreArithmeticNs2426

@[expose] public section

open Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Type} [Lattice L] [BoundedOrder L]

def ArtinGaloisNs2078 {T : Type} (K : T → L) (B : L) : Prop := ∃ (κ : Type) (_ : Fintype κ) (b : κ → T), B = univ.inf (K ∘ b)
def CoreArithmeticNs2326 {T : Type} (U : T → L) (S : L) : Prop := ∃ (ι : Type) (_ : Fintype ι) (a : ι → T), S = univ.sup (U ∘ a)

theorem ArtinGaloisNs2078.mvpoly_poly_eq_lem {T : Type} (K : T → L) (k : T) : ArtinGaloisNs2078 K (K k) := ⟨Unit, inferInstance, fun _ => k, by simp⟩
theorem CoreArithmeticNs2326.mvpoly_poly_eq_lem {T : Type} (U : T → L) (u : T) : CoreArithmeticNs2326 U (U u) := ⟨Unit, inferInstance, fun _ => u, by simp⟩
theorem ArtinGaloisNs2078.convex_measure_prop_lem_8 {T : Type} {K : T → L} {B B' : L} (h : ArtinGaloisNs2078 K B) (h' : ArtinGaloisNs2078 K B') : ArtinGaloisNs2078 K (B ⊓ B') := by
  obtain ⟨κ, _, b, rfl⟩ := h
  obtain ⟨κ', _, b', rfl⟩ := h'
  exact ⟨κ ⊕ κ', inferInstance, Sum.elim b b', by rw [← univ_disjSum_univ, inf_disjSum]; rfl⟩
theorem CoreArithmeticNs2326.abs_eq_lem_14 {T : Type} {U : T → L} {S S' : L} (h : CoreArithmeticNs2326 U S) (h' : CoreArithmeticNs2326 U S') : CoreArithmeticNs2326 U (S ⊔ S') := by
  obtain ⟨κ, _, b, rfl⟩ := h
  obtain ⟨κ', _, b', rfl⟩ := h'
  exact ⟨κ ⊕ κ', inferInstance, Sum.elim b b', by rw [← univ_disjSum_univ, sup_disjSum]; rfl⟩

structure CoreArithmeticNs2172 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Type) [Lattice L] [BoundedOrder L]
    extends CoreArithmeticNs3936 L where
  U : Tag E → L
  K : Tag E → L
  mono_fld_14 : Monotone U
  mono_fld_2 : Monotone K
  pair : ∀ ξ ζ c d, rel (U ⟨ξ, c⟩) (K ⟨ζ, d⟩) = .ofReal (Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2))
  core_arithmetic_le_lem_3824 : ∀ ξ val_fld_48 c c' θ, θ ∈ Set.Icc (0 : ℝ) 1 → ∀ B, ArtinGaloisNs2078 K B →
    U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ≤ U ⟨ξ, c⟩ ⊔ U ⟨val_fld_48, c'⟩ ⊔ B
  core_arithmetic_le_lem_6384 : ∀ ζ ζ' d d' θ, θ ∈ Set.Icc (0 : ℝ) 1 → ∀ S, CoreArithmeticNs2326 U S →
    K ⟨ζ, d⟩ ⊓ K ⟨ζ', d'⟩ ⊓ S ≤ K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩
  scale : ∀ u c B, ArtinGaloisNs2078 K B → rel (U (u.up c)) B = .ofReal (Real.exp c) * rel (U u) B
  shift : ∀ (u₀ u₁ u k : Tag E) {κ : Type} [Fintype κ] (b : κ → Tag E) (i : κ), b i ≤ k → ∀ c,
    rel ((U (u₀.up c) ⊔ univ.inf (K ∘ Tag.up c ∘ b)) ⊓ (U (u₁.up c) ⊔ univ.inf (K ∘ Tag.up c ∘ b)))
        (U (u.up c) ⊔ K (k.up c)) =
      rel ((U u₀ ⊔ univ.inf (K ∘ b)) ⊓ (U u₁ ⊔ univ.inf (K ∘ b))) (U u ⊔ K k)

namespace CoreArithmeticNs2172
variable (F : CoreArithmeticNs2172 E L)

theorem core_arithmetic_le_lem_1444 (ξ : E) {c c' : ℝ} (h : c ≤ c') : F.U ⟨ξ, c⟩ ≤ F.U ⟨ξ, c'⟩ := F.mono_fld_14 ⟨rfl, h⟩
theorem core_arithmetic_ne_lem_180 (ζ : E) {d d' : ℝ} (h : d ≤ d') : F.K ⟨ζ, d⟩ ≤ F.K ⟨ζ, d'⟩ := F.mono_fld_2 ⟨rfl, h⟩

variable [IsModularLattice L] {S B : L}

theorem core_arithmetic_ne_of_matrix_lem (u : Tag E) (hB : ArtinGaloisNs2078 F.K B) : F.rel (F.U u) B ≠ ∞ := by
  obtain ⟨κ, _, b, rfl⟩ := hB
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun k _ => ?_) (F.sum_le_lem_2 _ _ _)
  exact (F.pair u.c (b k).c u.h (b k).h).trans_ne ENNReal.ofReal_ne_top

theorem tendsto_eq_lem_424 (ξ : E) (c : ℝ) (hB : ArtinGaloisNs2078 F.K B) :
    Tendsto (fun y : ℝ => F.rel (F.U ⟨ξ, c + -y⟩) B) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const (b := F.rel (F.U ⟨ξ, c⟩) B)
    (ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero) (.inr (F.core_arithmetic_ne_of_matrix_lem _ hB))
  rw [ENNReal.ofReal_zero, zero_mul] at h
  exact h.congr fun y => (F.scale ⟨ξ, c⟩ (-y) B hB).symm

theorem tendsto_eq_lem_352 (hS : CoreArithmeticNs2326 F.U S) (ζ : E) (d : ℝ) :
    Tendsto (fun R : ℝ => F.rel S (F.K ⟨ζ, d + R⟩)) atTop (𝓝 0) := by
  obtain ⟨ι, _, a, rfl⟩ := hS
  have h : ∀ i, Tendsto (fun R : ℝ => F.rel (F.U (a i)) (F.K ⟨ζ, d + R⟩)) atTop (𝓝 0) := fun i => by
    refine (F.tendsto_eq_lem_424 (a i).c (a i).h (.mvpoly_poly_eq_lem F.K ⟨ζ, d⟩)).congr fun R => ?_
    rw [F.pair, F.pair (a i).c ζ (a i).h]
    congr 2; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    fun R => F.sum_le_lem_986 _ _ _
  simpa using tendsto_finsetSum univ fun i _ => h i

theorem deep (hS : CoreArithmeticNs2326 F.U S) (hB : ArtinGaloisNs2078 F.K B) :
    Tendsto (fun R : ℝ => F.rel (S ⊓ F.K ⟨0, -R⟩) B) atTop (𝓝 0) := by
  obtain ⟨κ, _, b, rfl⟩ := hB
  have h : ∀ k, Tendsto (fun R : ℝ => F.rel (S ⊓ F.K ⟨0, -R⟩) (F.K (b k))) atTop (𝓝 0) := fun k => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (F.tendsto_eq_lem_352 hS ((2 : ℝ) • (b k).c) (2 * (b k).h)) (fun _ => zero_le) fun R => ?_
    have artin_galois_le_lem_3434 := F.core_arithmetic_le_lem_6384 0 ((2 : ℝ) • (b k).c) (-R) (2 * (b k).h + R) (1 / 2) (by norm_num) S hS
    have e : (⟨(1 - 1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • (2 : ℝ) • (b k).c,
        (1 - 1 / 2) * -R + 1 / 2 * (2 * (b k).h + R)⟩ : Tag E) = b k :=
      Tag.ext (by simp [smul_smul]) (by ring)
    rw [e] at artin_galois_le_lem_3434
    calc _ ≤ F.rel (S ⊓ F.K ⟨0, -R⟩) (S ⊓ F.K ⟨(2 : ℝ) • (b k).c, 2 * (b k).h + R⟩ ⊓ F.K ⟨0, -R⟩) :=
          F.core_arithmetic_le_lem_88 _ (le_of_eq_of_le (by ac_rfl) artin_galois_le_lem_3434)
      _ ≤ _ := (F.core_arithmetic_le_lem_60 _ _ _).trans_eq (F.inf _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    fun R => F.sum_le_lem_2 _ _ _
  simpa using tendsto_finsetSum univ fun k _ => h k

omit [IsModularLattice L] in
theorem chains_2 (ξ val_fld_48 ζ : E) (c c' d : ℝ) {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) : ∃ (v C : ℝ) (h_step_hyp_11688 ζ₁ : E) (d₀ d₁ : ℝ),
    CoreArithmeticNs2426 F.toCoreArithmeticNs3936 (1 - θ) θ v C (fun a => F.U ⟨ξ, c + a⟩) (fun a => F.U ⟨val_fld_48, c' + a⟩)
      (fun a => F.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c' + a⟩)
      (fun a => F.K ⟨h_step_hyp_11688, d₀ + a⟩) (fun a => F.K ⟨ζ₁, d₁ + a⟩) (fun a => F.K ⟨ζ, d + a⟩)
      (univ.inf (F.K ∘ ![⟨h_step_hyp_11688, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d⟩])) := by
  set h_step_hyp_11688 := ζ - θ • (val_fld_48 - ξ) with h_norm_hyp_150
  set ζ₁ := ζ + (1 - θ) • (val_fld_48 - ξ) with hζ₁
  set d₀ := d - θ * (c' - c) with hd₀
  set d₁ := d + (1 - θ) * (c' - c) with hd₁
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨h₀.le, h₁.le⟩
  have val : ∀ ξ ζ c d a a', F.rel (F.U ⟨ξ, c + a⟩) (F.K ⟨ζ, d + a'⟩) =
      .ofReal (Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) * Real.exp (a - a')) := fun ξ ζ c d a a' => by
    rw [F.pair, ← Real.exp_add]; congr 2; ring
  have bot : ∀ i, univ.inf (F.K ∘ ![⟨h_step_hyp_11688, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d⟩]) ≤ F.K (![⟨h_step_hyp_11688, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d⟩] i) :=
    fun i => Finset.inf_le (mem_univ i)
  refine ⟨Real.exp ((1 - θ) * c + θ * c' - d + ‖(1 - θ) • ξ + θ • val_fld_48 - ζ‖ ^ 2 / 2),
    Real.exp (c - d₁ + ‖ξ - ζ₁‖ ^ 2 / 2) + Real.exp (c' - d₀ + ‖val_fld_48 - h_step_hyp_11688‖ ^ 2 / 2), h_step_hyp_11688, ζ₁, d₀, d₁,
    by linarith, h₀, by ring, by positivity, by positivity,
    fun _ _ h => F.core_arithmetic_le_lem_1444 _ (by linarith), fun _ _ h => F.core_arithmetic_le_lem_1444 _ (by linarith), fun _ _ h => F.core_arithmetic_le_lem_1444 _ (by linarith),
    fun _ _ h => F.core_arithmetic_ne_lem_180 _ (by linarith), fun _ _ h => F.core_arithmetic_ne_lem_180 _ (by linarith), fun _ _ h => F.core_arithmetic_ne_lem_180 _ (by linarith),
    fun a a' => ?_, fun a a' Λ => ?_, by simpa using bot 0, by simpa using bot 1, by simpa using bot 2,
    fun a a' => ?_, fun a a' => ?_, val _ _ _ _, fun a a' => ?_, fun a a' => ?_⟩
  · exact (F.core_arithmetic_le_lem_1444 _ (by ring_nf; rfl)).trans (F.core_arithmetic_le_lem_3824 ξ val_fld_48 (c + a) (c' + a') θ hθ _ ⟨_, _, _, rfl⟩)
  · refine (F.core_arithmetic_le_lem_6384 h_step_hyp_11688 ζ₁ (d₀ + a) (d₁ + a') θ hθ _ ((CoreArithmeticNs2326.mvpoly_poly_eq_lem _ _).abs_eq_lem_14 (.mvpoly_poly_eq_lem _ _))).trans (F.mono_fld_2 ⟨?_, ?_⟩)
    · simp only [h_norm_hyp_150, hζ₁]; module
    · simp only [hd₀, hd₁]; ring_nf; rfl
  · rw [val, (by rw [h_norm_hyp_150]; module : ξ - h_step_hyp_11688 = (1 - θ) • ξ + θ • val_fld_48 - ζ), hd₀]; congr 3; ring
  · rw [val, (by rw [hζ₁]; module : val_fld_48 - ζ₁ = (1 - θ) • ξ + θ • val_fld_48 - ζ), hd₁]; congr 3; ring
  · rw [val]; gcongr; exact le_add_of_nonneg_right (by positivity)
  · rw [val]; gcongr; exact le_add_of_nonneg_left (by positivity)

theorem core_arithmetic_exists_lem_648 (ξ val_fld_48 ζ : E) (c c' d : ℝ) {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, ArtinGaloisNs2078 F.K B ∧ F.rel ((F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨val_fld_48, c'⟩ ⊔ B))
      (F.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ⊔ F.K ⟨ζ, d⟩) ≤ .ofReal ε := by
  obtain ⟨v, C, h_step_hyp_11688, ζ₁, d₀, d₁, h⟩ := F.chains_2 ξ val_fld_48 ζ c c' (d - 1) h₀ h₁
  obtain ⟨a, ha₀, ha⟩ := h.core_arithmetic_exists_lem_1166 hε
  have up : ∀ (ξ : E) (c : ℝ), Tag.up (-a) ⟨ξ, c + a⟩ = ⟨ξ, c⟩ := fun ξ c => by simp [Tag.up]
  have hs := F.shift ⟨ξ, c + a⟩ ⟨val_fld_48, c' + a⟩ ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c' + a⟩ ⟨ζ, d + a⟩
    ![⟨h_step_hyp_11688, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d - 1⟩] 2 ⟨rfl, by simp; linarith⟩ (-a)
  simp only [up] at hs
  refine ⟨_, ⟨_, _, _, rfl⟩, hs.trans_le ?_⟩
  rwa [(by ring : d - 1 + (a + 1) = d + a)] at ha

theorem exp_le_of_measurable_lem (ξ val_fld_48 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hB : ArtinGaloisNs2078 F.K B) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ B', ArtinGaloisNs2078 F.K B' ∧ B' ≤ B ∧ F.rel ((F.U ⟨ξ, c⟩ ⊔ B') ⊓ (F.U ⟨val_fld_48, c'⟩ ⊔ B'))
      (F.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ⊔ B) ≤ ε := by
  rcases hθ.1.eq_or_lt with rfl | h₀
  · exact ⟨B, hB, le_rfl, (F.of_le (by simp)).trans_le zero_le⟩
  rcases hθ.2.eq_or_lt with rfl | h₁
  · exact ⟨B, hB, le_rfl, (F.of_le (by simp)).trans_le zero_le⟩
  set u : Tag E := ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩
  have hS : CoreArithmeticNs2326 F.U (F.U ⟨ξ, c⟩ ⊔ F.U ⟨val_fld_48, c'⟩ ⊔ F.U u) := ((CoreArithmeticNs2326.mvpoly_poly_eq_lem _ _).abs_eq_lem_14 (.mvpoly_poly_eq_lem _ _)).abs_eq_lem_14 (.mvpoly_poly_eq_lem _ _)
  have hε' : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨R, hR⟩ := (ENNReal.tendsto_nhds_zero.1 (F.deep hS hB) _ hε').exists
  obtain ⟨δ, -, hδ, prop_fld_1140⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε'
  obtain ⟨B₀, hB₀, h⟩ := F.core_arithmetic_exists_lem_648 ξ val_fld_48 0 c c' (-R) h₀ h₁ (ENNReal.ofReal_pos.1 hδ)
  refine ⟨B₀ ⊓ F.K ⟨0, -R⟩ ⊓ B, (hB₀.convex_measure_prop_lem_8 (.mvpoly_poly_eq_lem _ _)).convex_measure_prop_lem_8 hB, inf_le_right, ?_⟩
  set B' := B₀ ⊓ F.K ⟨0, -R⟩ ⊓ B
  have hB' : B' ≤ B₀ := inf_le_left.trans inf_le_left
  have hA : (F.U ⟨ξ, c⟩ ⊔ B') ⊓ (F.U ⟨val_fld_48, c'⟩ ⊔ B') ≤ F.U ⟨ξ, c⟩ ⊔ F.U ⟨val_fld_48, c'⟩ ⊔ F.U u ⊔ B' :=
    inf_le_left.trans (sup_le_sup_right (le_sup_of_le_left le_sup_left) _)
  have h' := (F.core_arithmetic_le_lem_80 (inf_le_inf (sup_le_sup_left hB' _) (sup_le_sup_left hB' _)) _).trans h
  rw [F.core_arithmetic_eq_lem_10864 hA le_sup_right (inf_le_left.trans inf_le_right)] at h'
  rw [← ENNReal.add_halves ε]
  refine (F.core_arithmetic_le_lem_26 _ _ _).trans (add_le_add (h'.trans prop_fld_1140.le) (le_trans ?_ hR))
  have h_le_hyp_15102 : B' ≤ F.U u ⊔ B := le_sup_of_le_right inf_le_right
  rw [sup_comm, F.core_arithmetic_le_lem_5726 _ (sup_le le_sup_left h_le_hyp_15102), F.core_arithmetic_le_lem_5726 _ h_le_hyp_15102]
  exact F.core_arithmetic_le_lem_88 _ le_sup_right

theorem tendsto_eq_lem_100 (ξ val_fld_48 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hB : ArtinGaloisNs2078 F.K B) :
    Tendsto (fun R : ℝ => F.rel ((F.U ⟨ξ, c⟩ ⊔ F.K ⟨0, -R⟩) ⊓ (F.U ⟨val_fld_48, c'⟩ ⊔ F.K ⟨0, -R⟩) ⊓
        (F.U ⟨ξ, c⟩ ⊔ F.U ⟨val_fld_48, c'⟩))
      (F.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ⊔ B)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε' : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨B', hB', -, h⟩ := F.exp_le_of_measurable_lem ξ val_fld_48 c c' hθ hB hε'
  have hS : CoreArithmeticNs2326 F.U (F.U ⟨ξ, c⟩ ⊔ F.U ⟨val_fld_48, c'⟩) := (CoreArithmeticNs2326.mvpoly_poly_eq_lem _ _).abs_eq_lem_14 (.mvpoly_poly_eq_lem _ _)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (F.deep hS hB') _ (ENNReal.half_pos hε'.ne')] with R hR
  rw [← ENNReal.add_halves ε, ← ENNReal.add_halves (ε / 2)]
  refine (F.core_arithmetic_le_lem_26 _ _ _).trans (add_le_add ?_ (h.trans_eq (ENNReal.add_halves _).symm))
  have trace : ∀ {A}, A ≤ F.U ⟨ξ, c⟩ ⊔ F.U ⟨val_fld_48, c'⟩ →
      F.rel ((A ⊔ F.K ⟨0, -R⟩) ⊓ (F.U ⟨ξ, c⟩ ⊔ F.U ⟨val_fld_48, c'⟩)) (A ⊔ B') ≤ ε / 2 / 2 := fun hA => by
    rw [sup_inf_assoc_of_le _ hA, sup_comm, F.core_arithmetic_le_lem_5726 _ le_sup_left, inf_comm]
    exact (F.core_arithmetic_le_lem_88 _ le_sup_right).trans hR
  rw [inf_inf_distrib_right]
  exact (F.core_arithmetic_le_lem_2050 _ _ _ _).trans (add_le_add (trace le_sup_left) (trace le_sup_right))

theorem IsAbsExistsPred210 (ξ e : E) (c : ℝ) (β : ℕ → ℝ) (hB : ArtinGaloisNs2078 F.K B) {ε : ℝ≥0∞} (hε : 0 < ε) (n : ℕ) :
    ∃ B', ArtinGaloisNs2078 F.K B' ∧ B' ≤ B ∧ ∀ i < n,
      F.rel ((F.U ⟨ξ + e, c - β i⟩ ⊔ B') ⊓ (F.U ⟨ξ - e, c + β i⟩ ⊔ B')) (F.U ⟨ξ, c⟩ ⊔ B) ≤ ε := by
  induction n with
  | zero => exact ⟨B, hB, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨B₁, h₁, h₁', h_step_hyp_15278⟩ := ih
    obtain ⟨B₂, h₂, -, h_eq_hyp_2806⟩ := F.exp_le_of_measurable_lem (ξ + e) (ξ - e) (c - β n) (c + β n) (θ := 1 / 2) (by norm_num) hB hε
    rw [(by module : (1 - 1 / 2 : ℝ) • (ξ + e) + (1 / 2 : ℝ) • (ξ - e) = ξ),
      (by ring : (1 - 1 / 2) * (c - β n) + 1 / 2 * (c + β n) = c)] at h_eq_hyp_2806
    refine ⟨B₁ ⊓ B₂, h₁.convex_measure_prop_lem_8 h₂, inf_le_left.trans h₁', fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
    · exact (F.core_arithmetic_le_lem_80 (by gcongr <;> exact inf_le_right) _).trans h_eq_hyp_2806
    · exact (F.core_arithmetic_le_lem_80 (by gcongr <;> exact inf_le_left) _).trans (h_step_hyp_15278 i hi)

theorem core_arithmetic_le_lem_640 (ξ e : E) (c β : ℝ) (hB : ArtinGaloisNs2078 F.K B) {η : ℝ} (hη : 0 < η) :
    F.U ⟨ξ, c + -η⟩ ≤ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ + e, c - β⟩ ⊔ B) ⊔ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ - e, c + β⟩ ⊔ B) := by
  set W := (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ + e, c - β⟩ ⊔ B) ⊔ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ - e, c + β⟩ ⊔ B)
  have hW : B ≤ W := le_sup_of_le_left (le_inf le_sup_right le_sup_right)
  refine F.core_arithmetic_le_lem_1438 fun ε hε => ?_
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_lt_hyp_1512 : 0 < ε / 2 / 2 := ENNReal.half_pos hε₂.ne'
  have lim : Tendsto (fun k : ℕ => k * η) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hη
  obtain ⟨k, hk₀, hk₁⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 ((F.tendsto_eq_lem_424 (ξ + e) (c - β) hB).comp lim) _ h_lt_hyp_1512).and
      (ENNReal.tendsto_nhds_zero.1 ((F.tendsto_eq_lem_424 (ξ - e) (c + β) hB).comp lim) _ h_lt_hyp_1512)).exists
  obtain ⟨δ, hδ, prop_fld_1140⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ (2 * k + 1) • δ ≤ ε / 2 :=
    ⟨ε / 2 / (2 * k + 1 : ℕ), ENNReal.div_pos hε₂.ne' (ENNReal.natCast_ne_top _), by
      rw [nsmul_eq_mul]; exact ENNReal.mul_div_le⟩
  obtain ⟨B', hB', hle, hm⟩ := F.IsAbsExistsPred210 ξ e c (fun i => β + (k - i) * η) hB hδ (2 * k + 1)
  let a : ℕ → L := fun i => F.U ⟨ξ + e, c - (β + (k - i) * η)⟩ ⊔ B'
  let b : ℕ → L := fun i => F.U ⟨ξ - e, c + (β + (k - i) * η)⟩ ⊔ B'
  have cast : ∀ {i j : ℕ}, i ≤ j → (i : ℝ) * η ≤ j * η := fun h => by gcongr
  have ha : Monotone a := fun i j h => sup_le_sup_right (F.core_arithmetic_le_lem_1444 _ (by linarith [cast h])) _
  have hb : Antitone b := fun i j h => sup_le_sup_right (F.core_arithmetic_le_lem_1444 _ (by linarith [cast h])) _
  have artin_galois_iff_of_coprime_lem : F.U ⟨ξ, c + -η⟩ ≤ a 0 ⊔ (range (2 * k + 1)).sup (fun i => a i ⊓ b i) ⊔ b (2 * k + 1) := by
    refine core_arithmetic_le_of_mono_lem_6 ha hb (2 * k) (fun i _ => ?_) le_sup_left
      fun i hi => le_sup_of_le_right (Finset.le_sup (f := fun i => a i ⊓ b i) (mem_range.2 (by omega)))
    have h := F.core_arithmetic_le_lem_3824 (ξ + e) (ξ - e) (c - (β + (k - i) * η)) (c + (β + (k - (i + 1 : ℕ)) * η)) (1 / 2)
      (by norm_num) B' hB'
    rw [(by module : (1 - 1 / 2 : ℝ) • (ξ + e) + (1 / 2 : ℝ) • (ξ - e) = ξ)] at h
    refine (F.core_arithmetic_le_lem_1444 _ (by push_cast; linarith)).trans (h.trans ?_)
    exact sup_le (sup_le_sup le_sup_left le_sup_left) (le_sup_of_le_left le_sup_right)
  have corner : ∀ i ∈ range (2 * k + 1), F.rel (a i ⊓ b i) W ≤ δ := fun i hi => by
    refine le_trans ?_ (hm i (mem_range.1 hi))
    rcases le_total i k with h | h
    · have : a i ⊓ b i ≤ F.U ⟨ξ + e, c - β⟩ ⊔ B :=
        inf_le_left.trans (sup_le_sup (F.core_arithmetic_le_lem_1444 _ (by linarith [cast h])) hle)
      exact (F.core_arithmetic_le_lem_88 _ le_sup_left).trans_eq (F.core_arithmetic_ne_lem_222 this _)
    · have : a i ⊓ b i ≤ F.U ⟨ξ - e, c + β⟩ ⊔ B :=
        inf_le_right.trans (sup_le_sup (F.core_arithmetic_le_lem_1444 _ (by linarith [cast h])) hle)
      exact (F.core_arithmetic_le_lem_88 _ le_sup_right).trans_eq (F.core_arithmetic_ne_lem_222 this _)
  have h_step_hyp_660 : F.rel (a 0) W ≤ ε / 2 / 2 := by
    rw [F.core_arithmetic_le_lem_5726 _ (hle.trans hW)]
    exact (F.mono (F.core_arithmetic_le_lem_1444 _ (by push_cast; linarith)) hW).trans hk₀
  have h_step_hyp_16186 : F.rel (b (2 * k + 1)) W ≤ ε / 2 / 2 := by
    rw [F.core_arithmetic_le_lem_5726 _ (hle.trans hW)]
    exact (F.mono (F.core_arithmetic_le_lem_1444 _ (by push_cast; linarith)) hW).trans hk₁
  have mid : F.rel ((range (2 * k + 1)).sup fun i => a i ⊓ b i) W ≤ ε / 2 :=
    (F.sum_le_lem_986 _ _ _).trans ((sum_le_card_nsmul _ _ _ corner).trans (by rwa [card_range]))
  calc _ ≤ ε / 2 / 2 + ε / 2 + ε / 2 / 2 := (F.core_arithmetic_le_lem_80 artin_galois_iff_of_coprime_lem W).trans <| (F.core_arithmetic_le_lem_4724 _ _ _).trans <|
        add_le_add ((F.core_arithmetic_le_lem_4724 _ _ _).trans (add_le_add h_step_hyp_660 mid)) h_step_hyp_16186
    _ = ε := by rw [add_right_comm, ENNReal.add_halves, ENNReal.add_halves]

theorem core_arithmetic_le_lem_3996 (ξ : E) (c : ℝ) (hB : ArtinGaloisNs2078 F.K B) {W : L} (hW : B ≤ W) (h : ∀ η > 0, F.U ⟨ξ, c + -η⟩ ≤ W) :
    F.U ⟨ξ, c⟩ ≤ W := by
  have hfin := F.core_arithmetic_ne_of_matrix_lem ⟨ξ, c⟩ hB
  have key : ∀ η > 0, F.rel (F.U ⟨ξ, c⟩) W + .ofReal (Real.exp (-η)) * F.rel (F.U ⟨ξ, c⟩) B ≤ F.rel (F.U ⟨ξ, c⟩) B :=
    fun η hη => by
    rw [← F.scale ⟨ξ, c⟩ (-η) B hB]
    calc _ ≤ F.rel (F.U ⟨ξ, c⟩ ⊔ B) (F.U ⟨ξ, c + -η⟩ ⊔ B) + F.rel (F.U ⟨ξ, c + -η⟩ ⊔ B) B :=
          add_le_add (F.mono le_sup_left (sup_le (h η hη) hW)) (F.core_arithmetic_le_lem_80 le_sup_left _)
      _ = _ := by rw [← F.add le_sup_right (sup_le_sup_right (F.core_arithmetic_le_lem_1444 _ (by linarith)) _), F.sup]
  have lim : Tendsto (fun η : ℝ => F.rel (F.U ⟨ξ, c⟩) W + .ofReal (Real.exp (-η)) * F.rel (F.U ⟨ξ, c⟩) B) (𝓝[>] 0)
      (𝓝 (F.rel (F.U ⟨ξ, c⟩) W + .ofReal (Real.exp (-0)) * F.rel (F.U ⟨ξ, c⟩) B)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      (((by fun_prop : Continuous fun η : ℝ => Real.exp (-η)).tendsto 0).mono_left nhdsWithin_le_nhds)) (.inr hfin))
  have h0 := le_of_tendsto lim (eventually_nhdsWithin_of_forall key)
  rw [neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h0
  exact F.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right hfin).1 (h0.trans_eq (zero_add _).symm)))

theorem split (ξ e : E) (c β : ℝ) (hB : ArtinGaloisNs2078 F.K B) :
    F.U ⟨ξ, c⟩ ≤ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ + e, c - β⟩ ⊔ B) ⊔ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ - e, c + β⟩ ⊔ B) :=
  F.core_arithmetic_le_lem_3996 ξ c hB (le_sup_of_le_left (le_inf le_sup_right le_sup_right)) fun _ hη => F.core_arithmetic_le_lem_640 ξ e c β hB hη

end CoreArithmeticNs2172
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464
