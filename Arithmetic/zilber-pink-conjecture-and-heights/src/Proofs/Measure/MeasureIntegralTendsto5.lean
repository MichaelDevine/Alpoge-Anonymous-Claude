module

public import Proofs.Measure.MeasureIntegrableIntegralLe64
import Proofs.Measure.MeasurableMeasureIntegrableLe55

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249.AuxNs5654
open AuxNs423 AuxNs3889 AuxStruct315
variable {L : Type*} [Lattice L] [AuxNs3889 L] (F G H : AuxNs423 L)

def aux_decl_164 (β γ : ℝ) : AuxNs423 L := (F.shift β).aux_decl_208 (G.shift γ)
def term (τ s : ℝ) : AuxNs423 L := aux_decl_164 F G (τ * s) (-(1 - τ) * s)
def aux_sym_3831 (τ a δ : ℝ) : ℕ → AuxNs423 L
  | 0 => term F G τ a
  | k + 1 => (aux_sym_3831 τ a δ k).aux_decl_213 (term F G τ (a + (k + 1) * δ))
def aux_sym_23 (s : ℝ) : ℝ := ((F.shift s).aux_decl_208 G).aux_sym_10069
def aux_sym_3103 (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).aux_decl_208 G) ^ 2 - 2 * (1 - τ) * (s * aux_sym_23 F G s - ∫ r in (0:ℝ)..s, aux_sym_23 F G r)

theorem aux_lem_6050 (β γ : ℝ) :
    (aux_decl_164 F G β γ).pt = AuxNs3889.shift β F.pt ⊓ AuxNs3889.shift γ G.pt := rfl

theorem aux_eq_lem_1424 (β γ : ℝ) : aux_decl_164 F G β γ = ((F.shift (β - γ)).aux_decl_208 G).shift γ := by
  ext1
  rw [aux_lem_6050, aux_eq_lem_8339, aux_eq_lem_8303, aux_eq_lem_8339, OrderIso.map_inf, ← AuxNs3889.shift_add, add_sub_cancel]

theorem dist_eq_lem_51 (β γ : ℝ) : dist H (aux_decl_164 F G β γ) ^ 2 = dist H ((F.shift (β - γ)).aux_decl_208 G) ^ 2 +
    2 * γ * (aux_sym_23 F G (β - γ) - H.aux_sym_10069) + γ ^ 2 * rank L := by
  rw [aux_eq_lem_1424, dist_comm, AuxNs423.dist_eq_lem_37, dist_comm]
  rfl

theorem dist_eq_lem_55 (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).aux_decl_208 G) ^ 2 -
    2 * (1 - τ) * s * (aux_sym_23 F G s - H.aux_sym_10069) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, dist_eq_lem_51, show τ * s - -(1 - τ) * s = s by ring]
  ring

theorem aux_eq_lem_11924 (s : ℝ) : aux_sym_23 F G s = G.aux_sym_10069 - aux_sym_3447 G F s := by
  unfold aux_sym_23 AuxNs423.aux_sym_10069 AuxNs423.aux_sym_3447 AuxStruct315.rel
  rw [aux_eq_lem_8303, aux_eq_lem_8339, inf_comm]
  ring

theorem aux_eq_lem_12911 (r : ℝ) : (F.shift (-r)).aux_decl_208 G = ((G.shift r).aux_decl_208 F).shift (-r) := by
  ext1
  simp only [aux_eq_lem_8303, aux_eq_lem_8339, OrderIso.map_inf, AuxNs3889.aux_eq_lem_9899, inf_comm]

theorem aux_eq_lem_9146 (r : ℝ) : aux_sym_23 F G (-r) = aux_sym_23 G F r - r * rank L := by
  unfold aux_sym_23
  rw [aux_eq_lem_12911, AuxNs423.aux_eq_lem_10937]
  ring

theorem aux_mono_lem_55 : Monotone (aux_sym_23 F G) := fun _ _ h =>
  AuxStruct315.aux_sym_5520 (inf_le_inf_right _ (AuxNs423.aux_mono_lem_124 F h))

theorem continuous_lem_154 : Continuous (aux_sym_23 F G) :=
  AuxNs423.continuous_lem_89.comp (AuxNs423.continuous_lem_57 F G)

private theorem continuous_dist_lem : Continuous fun s => dist H ((F.shift s).aux_decl_208 G) :=
  continuous_const.dist (AuxNs423.continuous_lem_57 F G)

theorem continuous_lem_60 (τ : ℝ) : Continuous (aux_sym_3103 F G H τ) := by
  have := intervalIntegral.continuous_primitive
    ((continuous_lem_154 F G).intervalIntegrable (μ := volume)) 0
  have := continuous_dist_lem F G H
  have := continuous_lem_154 F G
  unfold aux_sym_3103
  fun_prop

theorem continuous_dist_lem_2 (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  simp_rw [dist_eq_lem_55]
  have := continuous_dist_lem F G H
  have := continuous_lem_154 F G
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem aux_le_lem_2522 (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) :
    (term F G τ (a + j * δ)).pt ≤ (aux_sym_3831 F G τ a δ k).pt := by
  induction k with
  | zero => simp [Nat.le_zero.mp h, aux_sym_3831]
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · exact (ih h).trans le_sup_left
    · simp [aux_sym_3831]

theorem aux_le_lem_1352 {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (aux_sym_3831 F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [aux_sym_3831] using h 0 le_rfl
  | succ k ih =>
    exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by exact_mod_cast h (k + 1) le_rfl)

include hτ

theorem aux_lem_5134 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (aux_sym_3831 F G τ a δ k).aux_decl_208 (term F G τ (a + (k + 1) * δ)) =
      aux_decl_164 F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have h0 := hτ.1
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  ext1
  refine le_antisymm (le_inf (inf_le_left.trans (aux_le_lem_1352 F G fun j hj =>
    inf_le_left.trans (AuxNs423.aux_mono_lem_124 F (by gcongr))))
      (inf_le_right.trans inf_le_right)) (le_inf ?_ ?_)
  · exact (inf_le_inf_left _ (AuxNs423.aux_mono_lem_124 G (by nlinarith [mul_nonneg h1 hδ]))).trans
      (aux_le_lem_2522 F G τ a δ le_rfl)
  · exact inf_le_inf_right _ (AuxNs423.aux_mono_lem_124 F (by nlinarith [mul_nonneg h0 hδ]))

theorem aux_lem_13978 (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (aux_decl_164 F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤
      aux_sym_3103 F G H τ s - aux_sym_3103 F G H τ (s - τ * δ) := by
  have hss : s - τ * δ ≤ s := by nlinarith [mul_nonneg hτ.1 hδ]
  have hc := continuous_lem_154 F G
  have hint : (s - (s - τ * δ)) * aux_sym_23 F G (s - τ * δ) ≤
      (∫ r in (0:ℝ)..s, aux_sym_23 F G r) - ∫ r in (0:ℝ)..(s - τ * δ), aux_sym_23 F G r := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    simpa using intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ => aux_sym_23 F G (s - τ * δ)) hss
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun r hr => aux_mono_lem_55 F G hr.1)
  rw [dist_eq_lem_51, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, dist_eq_lem_55]
  unfold aux_sym_3103
  nlinarith [mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hτ.2)]

theorem dist_finset_le_lem_16 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (aux_sym_3831 F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k,
        (aux_sym_3103 F G H τ (a + (j + 1) * δ) - aux_sym_3103 F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [aux_sym_3831]
  | succ k ih =>
    have h := AuxNs423.dist_le_lem_169 H (aux_sym_3831 F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have := aux_lem_13978 F G H hτ (a + (k + 1) * δ) hδ
    rw [aux_lem_5134 F G hτ a hδ k] at h
    rw [show a + ((k:ℝ) + 1) * δ - δ = a + k * δ by ring] at this
    rw [Finset.sum_range_succ, aux_sym_3831]
    linarith

theorem aux_le_lem_3504 (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  simp only [term, aux_lem_6050]
  refine (aux_le_lem_4895 _ _ _).trans ((add_le_add
    ((aux_le_lem_5168 inf_le_left _).trans (AuxNs423.aux_le_lem_661 F _ _))
    ((aux_le_lem_5168 inf_le_right _).trans (AuxNs423.aux_le_lem_661 G _ _))).trans ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ.1,
    abs_of_nonneg (sub_nonneg.mpr hτ.2)]
  linarith

omit hτ

theorem aux_lem_23262 (τ c : ℝ) :
    dist H (term F G τ (-c)) ^ 2 + τ * (aux_sym_3103 F G H τ c - aux_sym_3103 F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).aux_decl_208 F) ^ 2 + τ * dist H ((F.shift c).aux_decl_208 G) ^ 2 -
      τ * (1 - τ) * (2 * (((∫ r in (0:ℝ)..c, aux_sym_3447 F G r) - c * aux_sym_3447 F G c) +
        ((∫ r in (0:ℝ)..c, aux_sym_3447 G F r) - c * aux_sym_3447 G F c))) := by
  have e : ∀ (X Y : AuxNs423 L) r, aux_sym_3447 Y X r = Y.aux_sym_10069 - aux_sym_23 X Y r := fun X Y r => by
    rw [aux_eq_lem_11924]; ring
  have h_step_38355 : ∀ X Y : AuxNs423 L,
      ∫ r in (0:ℝ)..c, aux_sym_3447 Y X r = c * Y.aux_sym_10069 - ∫ r in (0:ℝ)..c, aux_sym_23 X Y r := fun X Y => by
    simp_rw [e X Y]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_lem_154 X Y).intervalIntegrable _ _)]
    simp
  have h_step_56065 : ∫ r in (0:ℝ)..(-c), aux_sym_23 F G r =
      -(∫ r in (0:ℝ)..c, aux_sym_23 G F r) + rank L * c ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := c) (fun r => aux_sym_23 F G r)
    simp only [aux_eq_lem_9146, neg_zero] at h
    rw [intervalIntegral.integral_sub ((continuous_lem_154 G F).intervalIntegrable _ _)
      ((continuous_mul_const _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_id,
      intervalIntegral.integral_symm (0:ℝ) (-c)] at h
    linarith
  have hX : dist H ((F.shift (-c)).aux_decl_208 G) ^ 2 =
      dist H ((G.shift c).aux_decl_208 F) ^ 2 - 2 * c * (aux_sym_23 G F c - H.aux_sym_10069) + c ^ 2 * rank L := by
    rw [aux_eq_lem_12911, dist_comm, AuxNs423.dist_eq_lem_37, dist_comm]
    unfold aux_sym_23
    ring
  unfold aux_sym_3103
  rw [dist_eq_lem_55, hX, aux_eq_lem_9146, h_step_56065, h_step_38355 F G, h_step_38355 G F, e G F c, e F G c]
  ring

theorem tendsto_nhds_lem_279 (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (aux_sym_3103 F G H τ c - aux_sym_3103 F G H τ (-c)))
      atTop (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  simp_rw [aux_lem_23262]
  have d (X Y : AuxNs423 L) := ((tendsto_const_nhds (x := H)).dist (AuxNs423.tendsto_nhds_lem_58 X Y)).pow 2
  have i (X Y : AuxNs423 L) := integral_tendsto_of_integrable_lem (AuxNs423.aux_lem_19822 X Y)
    (AuxNs423.aux_le_lem_9860 X Y) (AuxNs423.integrable_lem_15 X Y)
  rw [AuxNs423.aux_sym_4449 F G, integral_add (AuxNs423.integrable_lem_15 F G) (AuxNs423.integrable_lem_15 G F)]
  exact ((tendsto_const_nhds.mul (d G F)).add (tendsto_const_nhds.mul (d F G))).sub
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((i F G).add (i G F))))

end aux_sym_4249.AuxNs5654
