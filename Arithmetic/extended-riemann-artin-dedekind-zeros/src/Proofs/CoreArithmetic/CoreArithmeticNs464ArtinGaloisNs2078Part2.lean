module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs760Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs464CoreArithmeticNs2426Part2

@[expose] public section

open Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Type} [Lattice L]
  [BoundedOrder L]

def ArtinGaloisNs2078 {T : Type} (K : T → L) (B : L) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (b : κ → T), B = univ.inf (K ∘ b)
def CoreArithmeticNs2326 {T : Type} (U : T → L) (S : L) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → T), S = univ.sup (U ∘ a)

theorem ArtinGaloisNs2078.mvpoly_poly_eq_lem {T : Type} (K : T → L) (k : T) : ArtinGaloisNs2078 K (K k) :=
  ⟨Unit, inferInstance, fun _ => k, by simp⟩
theorem CoreArithmeticNs2326.mvpoly_poly_eq_lem {T : Type} (U : T → L) (u : T) : CoreArithmeticNs2326 U (U u) :=
  ⟨Unit, inferInstance, fun _ => u, by simp⟩
theorem ArtinGaloisNs2078.convex_measure_prop_lem_8 {T : Type} {K : T → L} {B B' : L} (h : ArtinGaloisNs2078 K B) (h' : ArtinGaloisNs2078 K B') :
    ArtinGaloisNs2078 K (B ⊓ B') := by
  obtain ⟨κ, _, b, rfl⟩ := h
  obtain ⟨κ', _, b', rfl⟩ := h'
  exact ⟨κ ⊕ κ', inferInstance, Sum.elim b b', by rw [← univ_disjSum_univ, inf_disjSum]; rfl⟩
theorem CoreArithmeticNs2326.abs_eq_lem_14 {T : Type} {U : T → L} {S S' : L} (h : CoreArithmeticNs2326 U S) (h' : CoreArithmeticNs2326 U S') :
    CoreArithmeticNs2326 U (S ⊔ S') :=
  ArtinGaloisNs2078.convex_measure_prop_lem_8 (L := Lᵒᵈ) h h'

structure CoreArithmeticNs2172 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Type) [Lattice L]
    [BoundedOrder L]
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

private theorem exp_norm_eq_lem_16 (u k : Tag E) :
    F.rel (F.U u) (F.K k) = .ofReal (Real.exp (u.h - k.h + ‖u.c - k.c‖ ^ 2 / 2)) :=
  F.pair _ _ _ _

private theorem matrix_linear_lt_lem_12 {ι : Type} (s : Finset ι) {f : ℝ → ℝ≥0∞} {g : ι → ℝ → ℝ≥0∞}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) (h : ∀ R, f R ≤ ∑ i ∈ s, g i R) :
    Tendsto f atTop (𝓝 0) := by
  have := tendsto_finsetSum s hg
  rw [sum_const_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) h

variable [IsModularLattice L] {S B : L}

theorem core_arithmetic_ne_of_matrix_lem (u : Tag E) (hB : ArtinGaloisNs2078 F.K B) : F.rel (F.U u) B ≠ ∞ := by
  obtain ⟨κ, _, b, rfl⟩ := hB
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => by simp [exp_norm_eq_lem_16])
    (F.sum_le_lem_2 _ _ _)

theorem tendsto_eq_lem_424 (ξ : E) (c : ℝ) (hB : ArtinGaloisNs2078 F.K B) :
    Tendsto (fun y : ℝ => F.rel (F.U ⟨ξ, c + -y⟩) B) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero)
    (.inr (F.core_arithmetic_ne_of_matrix_lem ⟨ξ, c⟩ hB))
  rw [ENNReal.ofReal_zero, zero_mul] at h
  exact h.congr fun y => (F.scale ⟨ξ, c⟩ (-y) B hB).symm

theorem tendsto_eq_lem_352 (hS : CoreArithmeticNs2326 F.U S) (ζ : E) (d : ℝ) :
    Tendsto (fun R : ℝ => F.rel S (F.K ⟨ζ, d + R⟩)) atTop (𝓝 0) := by
  obtain ⟨ι, _, a, rfl⟩ := hS
  refine matrix_linear_lt_lem_12 univ (g := fun i R => F.rel (F.U (a i)) (F.K ⟨ζ, d + R⟩))
    (fun i _ => (F.tendsto_eq_lem_424 (a i).c (a i).h (ArtinGaloisNs2078.mvpoly_poly_eq_lem F.K ⟨ζ, d⟩)).congr fun R => ?_)
    fun R => F.sum_le_lem_986 _ _ _
  simp only [exp_norm_eq_lem_16]
  congr 2
  ring

theorem deep (hS : CoreArithmeticNs2326 F.U S) (hB : ArtinGaloisNs2078 F.K B) :
    Tendsto (fun R : ℝ => F.rel (S ⊓ F.K ⟨0, -R⟩) B) atTop (𝓝 0) := by
  obtain ⟨κ, _, b, rfl⟩ := hB
  refine matrix_linear_lt_lem_12 univ (fun k _ => F.tendsto_eq_lem_352 hS (2 • (b k).c) (2 * (b k).h)) fun R => ?_
  refine (F.sum_le_lem_2 _ _ _).trans (sum_le_sum fun k _ => ?_)
  have h := F.core_arithmetic_le_lem_6384 0 (2 • (b k).c) (-R) (2 * (b k).h + R) (1 / 2) ⟨by norm_num, by norm_num⟩ S hS
  have hm : (⟨(1 - 1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • 2 • (b k).c,
      (1 - 1 / 2) * -R + 1 / 2 * (2 * (b k).h + R)⟩ : Tag E) = b k :=
    Tag.ext (by dsimp only; module) (by dsimp only; ring)
  rw [hm] at h
  exact (F.core_arithmetic_le_lem_88 _ (le_trans (le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    (inf_le_left.trans inf_le_left)) h)).trans ((F.inf _ _).trans_le (F.core_arithmetic_le_lem_80 inf_le_left _))

omit [IsModularLattice L] in
theorem chains_2 (ξ val_fld_48 ζ : E) (c c' d : ℝ) {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) :
    ∃ (v C : ℝ) (h_step_hyp_11688 ζ₁ : E) (d₀ d₁ : ℝ),
    CoreArithmeticNs2426 F.toCoreArithmeticNs3936 (1 - θ) θ v C (fun a => F.U ⟨ξ, c + a⟩) (fun a => F.U ⟨val_fld_48, c' + a⟩)
      (fun a => F.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c' + a⟩)
      (fun a => F.K ⟨h_step_hyp_11688, d₀ + a⟩) (fun a => F.K ⟨ζ₁, d₁ + a⟩) (fun a => F.K ⟨ζ, d + a⟩)
      (univ.inf (F.K ∘ ![⟨h_step_hyp_11688, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d⟩])) := by
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨h₀.le, h₁.le⟩
  have hp : ∀ (x y : E) (h k a a' : ℝ), F.rel (F.U ⟨x, h + a⟩) (F.K ⟨y, k + a'⟩) =
      .ofReal (Real.exp (h - k + ‖x - y‖ ^ 2 / 2) * Real.exp (a - a')) := fun x y h k a a' => by
    rw [F.pair, ← Real.exp_add]
    congr 2
    ring
  have v₀ : ξ - (ζ - θ • (val_fld_48 - ξ)) = (1 - θ) • ξ + θ • val_fld_48 - ζ := by module
  have v₁ : val_fld_48 - (ζ + (1 - θ) • (val_fld_48 - ξ)) = (1 - θ) • ξ + θ • val_fld_48 - ζ := by module
  have e₀ : c - (d - θ * (c' - c)) = (1 - θ) * c + θ * c' - d := by ring
  have e₁ : c' - (d + (1 - θ) * (c' - c)) = (1 - θ) * c + θ * c' - d := by ring
  refine ⟨_, _, ζ - θ • (val_fld_48 - ξ), ζ + (1 - θ) • (val_fld_48 - ξ), d - θ * (c' - c),
    d + (1 - θ) * (c' - c),
    { hs := (by linarith), ht := h₀, hst := (by ring), core_arithmetic_eq_lem_15176 := (Real.exp_pos _).le
      hC := (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
      mono_fld_10 := fun a b h => F.core_arithmetic_le_lem_1444 _ (by linarith), mono_fld_6 := fun a b h => F.core_arithmetic_le_lem_1444 _ (by linarith)
      matrix_linear_mem_lem_2048 := fun a b h => F.core_arithmetic_le_lem_1444 _ (by linarith), mono_fld_8 := fun a b h => F.core_arithmetic_ne_lem_180 _ (by linarith)
      mono_fld_4 := fun a b h => F.core_arithmetic_ne_lem_180 _ (by linarith), mQ := fun a b h => F.core_arithmetic_ne_lem_180 _ (by linarith)
      col := fun a a' =>
        le_trans (le_of_eq ?_) (F.core_arithmetic_le_lem_3824 ξ val_fld_48 (c + a) (c' + a') θ hθ _ ⟨_, _, _, rfl⟩)
      row := fun a a' Λ => (F.core_arithmetic_le_lem_6384 _ _ (_ + a) (_ + a') θ hθ _
        ((CoreArithmeticNs2326.mvpoly_poly_eq_lem F.U ⟨ξ, c + Λ⟩).abs_eq_lem_14 (CoreArithmeticNs2326.mvpoly_poly_eq_lem F.U ⟨val_fld_48, c' + Λ⟩))).trans (le_of_eq ?_)
      prop_fld_1382 := (inf_le (mem_univ 0)).trans (by simp)
      prop_fld_400 := (inf_le (mem_univ 1)).trans (by simp)
      bot := (inf_le (mem_univ 2)).trans (by simp)
      exp_eq_fld_2 := fun a a' => (by rw [hp, v₀, e₀])
      exp_eq_fld_4 := fun a a' => (by rw [hp, v₁, e₁])
      val := fun a a' => hp _ _ _ _ _ _
      exp_le_fld_20 := fun a a' => (hp _ _ _ _ _ _).trans_le (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le)
          (Real.exp_pos _).le))
      exp_le_fld_8 := fun a a' => (hp _ _ _ _ _ _).trans_le (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le)
          (Real.exp_pos _).le)) }⟩
  · congr 2
    ring
  · exact congrArg F.K (Tag.ext (by dsimp only; module) (by dsimp only; ring))

theorem core_arithmetic_exists_lem_648 (ξ val_fld_48 ζ : E) (c c' d : ℝ) {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, ArtinGaloisNs2078 F.K B ∧ F.rel ((F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨val_fld_48, c'⟩ ⊔ B))
      (F.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ⊔ F.K ⟨ζ, d⟩) ≤ .ofReal ε := by
  obtain ⟨v, C, h_step_hyp_11688, ζ₁, d₀, d₁, hc⟩ := F.chains_2 ξ val_fld_48 ζ c c' (d - 1) h₀ h₁
  obtain ⟨a, ha, hl⟩ := hc.core_arithmetic_exists_lem_1166 hε
  have e := F.shift ⟨ξ, c + a⟩ ⟨val_fld_48, c' + a⟩ ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c' + a⟩
    ⟨ζ, d - 1 + (a + 1)⟩ ![⟨h_step_hyp_11688, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d - 1⟩] 2
    (show (⟨ζ, d - 1⟩ : Tag E) ≤ ⟨ζ, d - 1 + (a + 1)⟩ from ⟨rfl, by linarith⟩) (-a)
  simp only [Tag.up, add_neg_cancel_right, show d - 1 + (a + 1) + -a = d by ring] at e
  exact ⟨_, ⟨Fin 3, inferInstance, _, rfl⟩, e.trans_le hl⟩

theorem exp_le_of_measurable_lem (ξ val_fld_48 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hB : ArtinGaloisNs2078 F.K B)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B', ArtinGaloisNs2078 F.K B' ∧ B' ≤ B ∧
      F.rel ((F.U ⟨ξ, c⟩ ⊔ B') ⊓ (F.U ⟨val_fld_48, c'⟩ ⊔ B'))
      (F.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ⊔ B) ≤ ε := by
  rcases hθ.1.eq_or_lt with rfl | h₀
  · exact ⟨B, hB, le_rfl, (F.of_le (by simp)).trans_le zero_le⟩
  rcases hθ.2.eq_or_lt with rfl | h₁
  · exact ⟨B, hB, le_rfl, (F.of_le (by simp)).trans_le zero_le⟩
  set P := F.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩
  set S := F.U ⟨ξ, c⟩ ⊔ F.U ⟨val_fld_48, c'⟩ ⊔ P
  have hS : CoreArithmeticNs2326 F.U S := ((CoreArithmeticNs2326.mvpoly_poly_eq_lem _ _).abs_eq_lem_14 (CoreArithmeticNs2326.mvpoly_poly_eq_lem _ _)).abs_eq_lem_14 (CoreArithmeticNs2326.mvpoly_poly_eq_lem _ _)
  obtain ⟨R, hR⟩ := (ENNReal.tendsto_nhds_zero.1 (F.deep hS hB) _ (ENNReal.half_pos hε.ne')).exists
  obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos hε.ne')
  obtain ⟨B₀, hB₀, hm⟩ := F.core_arithmetic_exists_lem_648 ξ val_fld_48 0 c c' (-R) h₀ h₁ (ENNReal.ofReal_pos.1 hr)
  set K₀ := F.K ⟨0, -R⟩
  refine ⟨B₀ ⊓ K₀ ⊓ B, (hB₀.convex_measure_prop_lem_8 (ArtinGaloisNs2078.mvpoly_poly_eq_lem _ _)).convex_measure_prop_lem_8 hB, inf_le_right, ?_⟩
  set B' := B₀ ⊓ K₀ ⊓ B
  set A := (F.U ⟨ξ, c⟩ ⊔ B') ⊓ (F.U ⟨val_fld_48, c'⟩ ⊔ B')
  have hA : A ≤ S ⊔ B' := inf_le_left.trans (sup_le_sup_right (le_sup_left.trans le_sup_left) _)
  have h₀' : B' ≤ B₀ := inf_le_left.trans inf_le_left
  set W := P ⊔ B' ⊔ (S ⊓ B ⊔ B')
  rw [F.core_arithmetic_eq_lem_10864 hA le_sup_right inf_le_right]
  calc F.rel A W ≤ F.rel A (P ⊔ B' ⊔ (S ⊓ K₀ ⊔ B')) + F.rel (P ⊔ B' ⊔ (S ⊓ K₀ ⊔ B')) W :=
        F.core_arithmetic_le_lem_26 _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ?_ ?_
    _ = ε := ENNReal.add_halves ε
  · rw [← F.core_arithmetic_eq_lem_10864 hA le_sup_right (inf_le_left.trans inf_le_right)]
    exact (F.core_arithmetic_le_lem_80 (inf_le_inf (sup_le_sup_left h₀' _) (sup_le_sup_left h₀' _)) _).trans
      (hm.trans hrε.le)
  refine (F.core_arithmetic_le_lem_4724 _ _ _).trans ?_
  rw [F.of_le le_sup_left, zero_add]
  refine (F.core_arithmetic_le_lem_4724 _ _ _).trans ?_
  rw [F.of_le (le_sup_of_le_left le_sup_right), add_zero]
  exact (F.core_arithmetic_le_lem_88 _ (le_sup_of_le_right (le_sup_of_le_left (inf_comm B S).le))).trans
    ((F.core_arithmetic_ne_lem_222 inf_le_left _).trans_le hR)

theorem tendsto_eq_lem_100 (ξ val_fld_48 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hB : ArtinGaloisNs2078 F.K B) :
    Tendsto (fun R : ℝ => F.rel ((F.U ⟨ξ, c⟩ ⊔ F.K ⟨0, -R⟩) ⊓ (F.U ⟨val_fld_48, c'⟩ ⊔ F.K ⟨0, -R⟩) ⊓
        (F.U ⟨ξ, c⟩ ⊔ F.U ⟨val_fld_48, c'⟩))
      (F.U ⟨(1 - θ) • ξ + θ • val_fld_48, (1 - θ) * c + θ * c'⟩ ⊔ B)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨B', hB', -, h⟩ := F.exp_le_of_measurable_lem ξ val_fld_48 c c' hθ hB (ENNReal.half_pos hε.ne')
  have hS := (CoreArithmeticNs2326.mvpoly_poly_eq_lem F.U ⟨ξ, c⟩).abs_eq_lem_14 (CoreArithmeticNs2326.mvpoly_poly_eq_lem F.U ⟨val_fld_48, c'⟩)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (F.deep hS hB') _
    (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne')] with R hR
  have e : ∀ X, X ≤ F.U ⟨ξ, c⟩ ⊔ F.U ⟨val_fld_48, c'⟩ → F.rel ((X ⊔ F.K ⟨0, -R⟩) ⊓
      (F.U ⟨ξ, c⟩ ⊔ F.U ⟨val_fld_48, c'⟩)) (X ⊔ B') ≤ ε / 2 / 2 := fun X hX => by
    rw [sup_inf_assoc_of_le _ hX]
    refine (F.core_arithmetic_le_lem_4724 _ _ _).trans ?_
    rw [F.of_le le_sup_left, zero_add, inf_comm]
    exact (F.core_arithmetic_le_lem_88 _ le_sup_right).trans hR
  rw [inf_inf_distrib_right]
  calc _ ≤ _ := F.core_arithmetic_le_lem_26 _ ((F.U ⟨ξ, c⟩ ⊔ B') ⊓ (F.U ⟨val_fld_48, c'⟩ ⊔ B')) _
    _ ≤ ε / 2 / 2 + ε / 2 / 2 + ε / 2 :=
        add_le_add ((F.core_arithmetic_le_lem_2050 _ _ _ _).trans
          (add_le_add (e _ le_sup_left) (e _ le_sup_right))) h
    _ = ε := by rw [ENNReal.add_halves, ENNReal.add_halves]

theorem IsAbsExistsPred210 (ξ e : E) (c : ℝ) (β : ℕ → ℝ) (hB : ArtinGaloisNs2078 F.K B) {ε : ℝ≥0∞} (hε : 0 < ε) (n : ℕ) :
    ∃ B', ArtinGaloisNs2078 F.K B' ∧ B' ≤ B ∧ ∀ i < n,
      F.rel ((F.U ⟨ξ + e, c - β i⟩ ⊔ B') ⊓ (F.U ⟨ξ - e, c + β i⟩ ⊔ B')) (F.U ⟨ξ, c⟩ ⊔ B) ≤ ε := by
  induction n with
  | zero => exact ⟨B, hB, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨B₁, hB₁, hle₁, h₁⟩ := ih
    obtain ⟨B₂, hB₂, -, h₂⟩ := F.exp_le_of_measurable_lem (ξ + e) (ξ - e) (c - β n) (c + β n) (θ := 1 / 2)
      ⟨by norm_num, by norm_num⟩ hB hε
    have hm : (⟨(1 - 1 / 2 : ℝ) • (ξ + e) + (1 / 2 : ℝ) • (ξ - e),
        (1 - 1 / 2) * (c - β n) + 1 / 2 * (c + β n)⟩ : Tag E) = ⟨ξ, c⟩ :=
      Tag.ext (by dsimp only; module) (by dsimp only; ring)
    rw [hm] at h₂
    refine ⟨B₁ ⊓ B₂, hB₁.convex_measure_prop_lem_8 hB₂, inf_le_left.trans hle₁, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (F.core_arithmetic_le_lem_80 (inf_le_inf (sup_le_sup_left inf_le_left _)
        (sup_le_sup_left inf_le_left _)) _).trans (h₁ i hi)
    · exact (F.core_arithmetic_le_lem_80 (inf_le_inf (sup_le_sup_left inf_le_right _)
        (sup_le_sup_left inf_le_right _)) _).trans h₂

theorem core_arithmetic_le_lem_640 (ξ e : E) (c β : ℝ) (hB : ArtinGaloisNs2078 F.K B) {η : ℝ} (hη : 0 < η) :
    F.U ⟨ξ, c + -η⟩ ≤ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ + e, c - β⟩ ⊔ B) ⊔
      (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ - e, c + β⟩ ⊔ B) := by
  refine F.core_arithmetic_le_lem_1438 fun ε hε => ?_
  have hq := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  obtain ⟨y₀, hy⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1
    (F.tendsto_eq_lem_424 (ξ + e) (c - β) hB) _ hq).and
    (ENNReal.tendsto_nhds_zero.1 (F.tendsto_eq_lem_424 (ξ - e) (c + β) hB) _ hq))
  obtain ⟨k, hk⟩ := exists_nat_ge (y₀ / η)
  have h_mvpoly_poly_hyp_4 : y₀ ≤ k * η := (div_le_iff₀ hη).1 hk
  set δ : ℝ≥0∞ := ε / 2 / ((2 * k + 1 : ℕ) : ℝ≥0∞)
  have hδ : 0 < δ := ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (ENNReal.natCast_ne_top _)
  set b : ℕ → ℝ := fun i => β + (k - i) * η
  obtain ⟨B', hB', hle, hm⟩ := F.IsAbsExistsPred210 ξ e c b hB hδ (2 * k + 1)
  set P : ℕ → L := fun i => F.U ⟨ξ + e, c - b i⟩ ⊔ B'
  set Q : ℕ → L := fun i => F.U ⟨ξ - e, c + b i⟩ ⊔ B'
  set W := (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ + e, c - β⟩ ⊔ B) ⊔ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ - e, c + β⟩ ⊔ B)
  have hb : ∀ i, b (i + 1) = b i - η := fun i => by simp only [b]; push_cast; ring
  have hP : Monotone P := monotone_nat_of_le_succ fun i =>
    sup_le_sup_right (F.core_arithmetic_le_lem_1444 _ (by rw [hb]; linarith)) _
  have hQ : Antitone Q := antitone_nat_of_succ_le fun i =>
    sup_le_sup_right (F.core_arithmetic_le_lem_1444 _ (by rw [hb]; linarith)) _
  have hz := core_arithmetic_le_of_mono_lem_6 hP hQ (u := F.U ⟨ξ, c + -η⟩)
    (w := P 0 ⊔ (range (2 * k + 1)).sup fun i => P i ⊓ Q i) (2 * k) (fun i _ => ?_) le_sup_left
    fun i hi => le_sup_of_le_right ((Finset.le_sup (f := fun i => P i ⊓ Q i)
      (mem_range.2 (by omega))))
  · have hW : B ≤ W := le_sup_of_le_left (le_inf le_sup_right le_sup_right)
    have IsTensorLiouvillePropPred10 : ∀ x y, F.rel (F.U ⟨x, y⟩ ⊔ B') W ≤ F.rel (F.U ⟨x, y⟩) B := fun x y =>
      (F.core_arithmetic_le_lem_4724 _ _ _).trans
        (by rw [F.of_le (hle.trans hW), add_zero]; exact F.core_arithmetic_le_lem_88 _ hW)
    calc _ ≤ _ := F.core_arithmetic_le_lem_80 hz _
      _ ≤ F.rel (P 0) W + ∑ i ∈ range (2 * k + 1), F.rel (P i ⊓ Q i) W + F.rel (Q (2 * k + 1)) W :=
          (F.core_arithmetic_le_lem_4724 _ _ _).trans (add_le_add ((F.core_arithmetic_le_lem_4724 _ _ _).trans
            (add_le_add le_rfl (F.sum_le_lem_986 _ _ _))) le_rfl)
      _ ≤ ε / 2 / 2 + ∑ i ∈ range (2 * k + 1), δ + ε / 2 / 2 :=
          add_le_add (add_le_add ?_ (sum_le_sum fun i hi => ?_)) ?_
      _ ≤ ε / 2 / 2 + ε / 2 + ε / 2 / 2 := by
          gcongr
          rw [sum_const, card_range, nsmul_eq_mul]
          exact ENNReal.mul_div_le
      _ = ε := by rw [add_right_comm, ENNReal.add_halves, ENNReal.add_halves]
    · refine (IsTensorLiouvillePropPred10 _ _).trans (le_of_eq_of_le ?_ (hy _ h_mvpoly_poly_hyp_4).1)
      simp only [b, Nat.cast_zero]
      ring_nf
    · have hi := hm i (mem_range.1 hi)
      rcases le_total i k with h | h
      · refine (F.core_arithmetic_le_lem_88 _ le_sup_left).trans ((F.core_arithmetic_ne_lem_222
          (inf_le_left.trans (sup_le_sup (F.core_arithmetic_le_lem_1444 _ ?_) hle)) _).trans_le hi)
        nlinarith [(Nat.cast_le (α := ℝ)).2 h]
      · refine (F.core_arithmetic_le_lem_88 _ le_sup_right).trans ((F.core_arithmetic_ne_lem_222
          (inf_le_right.trans (sup_le_sup (F.core_arithmetic_le_lem_1444 _ ?_) hle)) _).trans_le hi)
        nlinarith [(Nat.cast_le (α := ℝ)).2 h]
    · refine (IsTensorLiouvillePropPred10 _ _).trans (le_of_eq_of_le ?_ (hy ((k + 1) * η) (by nlinarith)).2)
      simp only [b]
      push_cast
      ring_nf
  · have hmid : (⟨(1 - 1 / 2 : ℝ) • (ξ + e) + (1 / 2 : ℝ) • (ξ - e),
        (1 - 1 / 2) * (c - b i) + 1 / 2 * (c + b (i + 1))⟩ : Tag E) = ⟨ξ, c - η / 2⟩ :=
      Tag.ext (by dsimp only; module) (by dsimp only; rw [hb]; ring)
    have h := F.core_arithmetic_le_lem_3824 (ξ + e) (ξ - e) (c - b i) (c + b (i + 1)) (1 / 2)
      ⟨by norm_num, by norm_num⟩ B' hB'
    rw [hmid] at h
    exact (F.core_arithmetic_le_lem_1444 ξ (by linarith)).trans (h.trans (sup_le (sup_le (le_sup_of_le_left le_sup_left)
      (le_sup_of_le_right le_sup_left)) (le_sup_of_le_left le_sup_right)))

theorem core_arithmetic_le_lem_3996 (ξ : E) (c : ℝ) (hB : ArtinGaloisNs2078 F.K B) {W : L} (hW : B ≤ W)
    (h : ∀ η > 0, F.U ⟨ξ, c + -η⟩ ≤ W) : F.U ⟨ξ, c⟩ ≤ W := by
  have hf := F.core_arithmetic_ne_of_matrix_lem ⟨ξ, c⟩ hB
  have key : ∀ η > 0, F.rel (F.U ⟨ξ, c⟩) W + .ofReal (Real.exp (-η)) * F.rel (F.U ⟨ξ, c⟩) B ≤
      F.rel (F.U ⟨ξ, c⟩) B := fun η hη => by
    rw [← F.scale ⟨ξ, c⟩ (-η) B hB]
    calc _ ≤ F.rel (F.U ⟨ξ, c⟩ ⊔ B) (F.U ⟨ξ, c + -η⟩ ⊔ B) + F.rel (F.U ⟨ξ, c + -η⟩ ⊔ B) B :=
          add_le_add (F.mono le_sup_left (sup_le (h η hη) hW)) (F.sup _ _).ge
      _ = F.rel (F.U ⟨ξ, c⟩ ⊔ B) B :=
          (F.add le_sup_right (sup_le_sup_right (F.core_arithmetic_le_lem_1444 ξ (by linarith)) B)).symm
      _ = _ := F.sup _ _
  have ht : Tendsto (fun η : ℝ => F.rel (F.U ⟨ξ, c⟩) W + .ofReal (Real.exp (-η)) *
      F.rel (F.U ⟨ξ, c⟩) B) (𝓝[>] 0) (𝓝 (F.rel (F.U ⟨ξ, c⟩) W + F.rel (F.U ⟨ξ, c⟩) B)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add ?_)
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      ((Real.continuous_exp.comp continuous_neg).tendsto 0)) (.inr hf)
  have := le_of_tendsto ht (eventually_nhdsWithin_of_forall key)
  exact F.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right hf).1 (by rwa [zero_add])))

theorem split (ξ e : E) (c β : ℝ) (hB : ArtinGaloisNs2078 F.K B) :
    F.U ⟨ξ, c⟩ ≤ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ + e, c - β⟩ ⊔ B) ⊔
      (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ - e, c + β⟩ ⊔ B) :=
  F.core_arithmetic_le_lem_3996 ξ c hB (le_sup_of_le_left (le_inf le_sup_right le_sup_right))
    fun _ hη => F.core_arithmetic_le_lem_640 ξ e c β hB hη

end CoreArithmeticNs2172
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs464
