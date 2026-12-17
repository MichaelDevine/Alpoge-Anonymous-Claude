module

public import Proofs.Measure.MeasureIntegrableIntegralLe16
import Proofs.Measure.MeasureIntegrableIntegralLe15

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

theorem aux_lem_6050 (β γ : ℝ) : (aux_decl_164 F G β γ).pt = AuxNs3889.shift β F.pt ⊓ AuxNs3889.shift γ G.pt := rfl

theorem aux_eq_lem_1424 (β γ : ℝ) : aux_decl_164 F G β γ = ((F.shift (β - γ)).aux_decl_208 G).shift γ :=
  AuxNs423.ext (by simp only [aux_lem_6050, aux_eq_lem_8339, aux_eq_lem_8303, OrderIso.map_inf, ← shift_add, add_sub_cancel])

theorem dist_eq_lem_51 (β γ : ℝ) : dist H (aux_decl_164 F G β γ) ^ 2 = dist H ((F.shift (β - γ)).aux_decl_208 G) ^ 2 +
    2 * γ * (aux_sym_23 F G (β - γ) - H.aux_sym_10069) + γ ^ 2 * rank L := by
  rw [aux_eq_lem_1424, dist_comm, dist_eq_lem_37, dist_comm, aux_sym_23]

theorem dist_eq_lem_55 (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).aux_decl_208 G) ^ 2 -
    2 * (1 - τ) * s * (aux_sym_23 F G s - H.aux_sym_10069) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, dist_eq_lem_51, show τ * s - -(1 - τ) * s = s by ring]; ring

theorem aux_eq_lem_11924 (s : ℝ) : aux_sym_23 F G s = G.aux_sym_10069 - aux_sym_3447 G F s := by
  simp only [aux_sym_23, aux_sym_10069, aux_sym_3447, rel, aux_eq_lem_8303, aux_eq_lem_8339, inf_comm G.pt, sub_sub_cancel]

theorem aux_eq_lem_12911 (r : ℝ) : (F.shift (-r)).aux_decl_208 G = ((G.shift r).aux_decl_208 F).shift (-r) :=
  AuxNs423.ext (by simp only [aux_eq_lem_8339, aux_eq_lem_8303, OrderIso.map_inf, aux_eq_lem_9899, inf_comm])

theorem aux_eq_lem_9146 (r : ℝ) : aux_sym_23 F G (-r) = aux_sym_23 G F r - r * rank L := by
  rw [aux_sym_23, aux_eq_lem_12911, aux_eq_lem_10937, aux_sym_23]; ring

theorem aux_mono_lem_55 : Monotone (aux_sym_23 F G) := fun _ _ h => aux_sym_5520 (inf_le_inf_right _ (F.aux_mono_lem_124 h))

theorem continuous_lem_154 : Continuous (aux_sym_23 F G) := continuous_lem_89.comp (continuous_lem_57 F G)

theorem continuous_lem_60 (τ : ℝ) : Continuous (aux_sym_3103 F G H τ) := by
  have h₁ := continuous_lem_57 F G
  have h₂ := continuous_lem_154 F G
  have h₃ : Continuous fun s => ∫ r in (0:ℝ)..s, aux_sym_23 F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold aux_sym_3103
  fun_prop

theorem continuous_dist_lem_2 (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have h₁ := continuous_lem_57 F G
  have h₂ := continuous_lem_154 F G
  simp only [dist_eq_lem_55]
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem aux_le_lem_2522 (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) : (term F G τ (a + j * δ)).pt ≤ (aux_sym_3831 F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [aux_sym_3831]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left

theorem aux_le_lem_1352 {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (aux_sym_3831 F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [aux_sym_3831] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k + 1) le_rfl)

include hτ

theorem aux_lem_5134 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (aux_sym_3831 F G τ a δ k).aux_decl_208 (term F G τ (a + (k + 1) * δ)) =
      aux_decl_164 F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have upper : (aux_sym_3831 F G τ a δ k).pt ≤ AuxNs3889.shift (τ * (a + k * δ)) F.pt := aux_le_lem_1352 F G fun j hj =>
    inf_le_left.trans (F.aux_mono_lem_124 (by have := hτ.1; gcongr))
  refine AuxNs423.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (aux_le_lem_2522 F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.aux_mono_lem_124 (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.aux_mono_lem_124 (by nlinarith [mul_nonneg hτ.1 hδ]))

theorem aux_lem_13978 (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (aux_decl_164 F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤ aux_sym_3103 F G H τ s - aux_sym_3103 F G H τ (s - τ * δ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (aux_mono_lem_55 F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low : ∫ _ in (s - τ * δ)..s, aux_sym_23 F G (s - τ * δ) ≤ ∫ r in (s - τ * δ)..s, aux_sym_23 F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => aux_mono_lem_55 F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [dist_eq_lem_55, dist_eq_lem_51, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, aux_sym_3103, aux_sym_3103]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]

theorem dist_finset_le_lem_16 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (aux_sym_3831 F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k, (aux_sym_3103 F G H τ (a + (j + 1) * δ) - aux_sym_3103 F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [aux_sym_3831]
  | succ k ih =>
    have sub := dist_le_lem_169 H (aux_sym_3831 F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have step := aux_lem_13978 F G H hτ (a + (k + 1) * δ) hδ
    rw [show a + (k + 1) * δ - δ = a + k * δ by ring] at step
    rw [aux_lem_5134 F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, aux_sym_3831]
    linarith

theorem aux_le_lem_3504 (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  have h₁ := (aux_le_lem_5168 (inf_le_left : (term F G τ s).pt ≤ _) _).trans (aux_le_lem_661 F (τ * s) (τ * t))
  have h₂ := (aux_le_lem_5168 (inf_le_right : (term F G τ s).pt ≤ _) _).trans
    (aux_le_lem_661 G (-(1 - τ) * s) (-(1 - τ) * t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (aux_le_lem_4895 ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit hτ

theorem aux_lem_23262 (τ c : ℝ) : dist H (term F G τ (-c)) ^ 2 + τ * (aux_sym_3103 F G H τ c - aux_sym_3103 F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).aux_decl_208 F) ^ 2 + τ * dist H ((F.shift c).aux_decl_208 G) ^ 2 - τ * (1 - τ) *
      (2 * (((∫ r in (0:ℝ)..c, aux_sym_3447 F G r) - c * aux_sym_3447 F G c) + ((∫ r in (0:ℝ)..c, aux_sym_3447 G F r) - c * aux_sym_3447 G F c))) := by
  have right : ∀ F G : AuxNs423 L, ∫ r in (0:ℝ)..c, aux_sym_23 F G r = c * G.aux_sym_10069 - ∫ r in (0:ℝ)..c, aux_sym_3447 G F r := fun F G => by
    simp only [aux_eq_lem_11924]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (aux_lem_19822 G F).intervalIntegrable]
    simp
  have left : ∫ r in (0:ℝ)..(-c), aux_sym_23 F G r = c ^ 2 / 2 * rank L - ∫ r in (0:ℝ)..c, aux_sym_23 G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (aux_sym_23 F G)
    simp only [aux_eq_lem_9146] at flip
    rw [intervalIntegral.integral_sub (aux_mono_lem_55 G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have aux_sym_3399 : dist H ((F.shift (-c)).aux_decl_208 G) ^ 2 =
      dist H ((G.shift c).aux_decl_208 F) ^ 2 - 2 * c * (aux_sym_23 G F c - H.aux_sym_10069) + c ^ 2 * rank L := by
    rw [aux_eq_lem_12911, dist_comm, dist_eq_lem_37, dist_comm, aux_sym_23]; ring
  rw [dist_eq_lem_55, aux_sym_3103, aux_sym_3103, aux_sym_3399, left, right, right, aux_eq_lem_9146, aux_eq_lem_11924, aux_eq_lem_11924]
  ring

theorem tendsto_nhds_lem_279 (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (aux_sym_3103 F G H τ c - aux_sym_3103 F G H τ (-c))) atTop
      (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have tail := fun F G : AuxNs423 L => integral_tendsto_of_integrable_lem (aux_lem_19822 F G) (aux_le_lem_9860 F G) (integrable_lem_15 F G)
  have aux_sym_3679 := fun F G : AuxNs423 L => (tendsto_const_nhds (x := H).dist (tendsto_nhds_lem_58 F G)).pow 2
  simp only [aux_lem_23262]
  rw [aux_sym_4449 F G, integral_add (integrable_lem_15 F G) (integrable_lem_15 G F)]
  exact (((aux_sym_3679 G F).const_mul _).add ((aux_sym_3679 F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)

end aux_sym_4249.AuxNs5654
