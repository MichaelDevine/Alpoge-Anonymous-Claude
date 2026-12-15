module
public import Foundations.TensorSpectrum.MArtinGaloisNs28
public import Foundations.TensorSpectrum.TensorLiouvilleExists

@[expose] public section
namespace CoreArithmeticNs226.M
open Filter Topology Set
variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : ConvexMeasureNs1970 S) {Y : Type} {d : Y → Y → ℝ} {N : ℝ × ℝ → ℝ}

include I
lemma MatrixLinearNs1586.add (h : MatrixLinearNs1586 S N) (u v) : N (u + v) ≤ N u + N v := by simpa using I.det_eq_lem_342 h.1 (u + v) v 0
lemma MatrixLinearNs1586.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs1586 S N) (v) : N (-v) = N v := by simpa using I.comm h.1 0 v

end CoreArithmeticNs226.M

namespace CoreArithmeticNs226
open TensorSpectrum Filter Topology
variable (K : Type) [Field K]
def Spec (Y : Type) (D : Y → Y → ℝ) : Prop := D ∈ closure (Base K Y)
theorem schemes_curves_prop_lem_758 : M.ConvexMeasureNs1970 (Spec K) where
  self {Y _} h x := closure_minimal (t := {D : Y → Y → ℝ | D x x = 0}) (by
    rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩; simp [h.tensor_liouville_eq_zero_lem_36])
    (isClosed_eq (by fun_prop) (by fun_prop)) h
  comm {Y _} h x y := closure_minimal (t := {D : Y → Y → ℝ | D x y = D y x}) (by
    rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩; simp [log_card_ne_zero_lem (f x)])
    (isClosed_eq (by fun_prop) (by fun_prop)) h
  det_eq_lem_342 := tensor_liouville_le_lem_248
  pull h g := map_mem_closure (f := fun D x y => D (g x) (g y)) (by fun_prop) h (by
    rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩; exact ⟨V, _, _, ‹_›, φ, s, f ∘ g, h, s0, rfl⟩)
  scale h t t0 := map_mem_closure (f := fun D x y => t * D x y) (by fun_prop) h (by
    rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩
    exact ⟨V, _, _, ‹_›, φ, t * s, f, h, by positivity, by simp [mul_assoc]⟩)
  lim F _ e he ht := isClosed_closure.mem_of_tendsto (f := e) (b := F) (tendsto_pi_nhds.2 fun x =>
    tendsto_pi_nhds.2 fun y => ht x y) (.of_forall he)
  convexMeasureDef_324 h a c b b' e e' := ⟨_, fun m v core_arithmetic_eq_lem_15176 => (convexMeasureDef_324 (K := K) m v core_arithmetic_eq_lem_15176).imp fun l H =>
    abs_le_lem_2022 (F := fun d => l * d a c + m * d b e)
      (G := fun d => (d a b + d a c + d a e + d a b' + d a e') +
      max (l * (d a b + d b b' + d b' c) + m * d b' e + (v + 1) * d b b')
        (l * (d a e + d e e' + d e' c) + m * d b e' - v * d e e')) h (by fun_prop) (by fun_prop) (by
      rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩
      simp only [← mul_add s, mul_left_comm _ s, ← mul_sub s, ← mul_max_of_nonneg _ _ s0.le]
      exact mul_le_mul_of_nonneg_left (H V φ h ..) s0.le)⟩
  sat {Y D} h := by
    obtain ⟨E, h1, h2, h3⟩ := tensor_liouville_exists_of_cont_closed_lem (s := Base K Y ×ˢ Set.Ioi (0:ℝ)) (a := (D, 0))
      (t := {t : ((Y → Y → ℝ) × ℝ) × (Y ⊕ Y × Y × ℝ → Y ⊕ Y × Y × ℝ → ℝ) |
      t.2 ∈ closure (Base K _) ∧ (∀ u v, t.2 (.inl u) (.inl v) = t.1.1 u v) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, t.2 (.inl x) (.inr (x, y, r)) ≤ r * t.1.1 x y ∧
      t.2 (.inr (x, y, r)) (.inl y) ≤ (1 - r) * t.1.1 x y + t.1.2 ∧ (∀ r', r ≤ r' → r' ≤ 1 →
        t.2 (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r' - r) * t.1.1 x y + t.1.2) ∧ ∀ x' y',
        t.2 (.inr (x, y, r)) (.inr (x', y', r)) ≤ (1 - r) * t.1.1 x x' + r * t.1.1 y y' + t.1.2})
      (by tac_step_34) (fun z w D => D.1 (z.elim id (·.1)) (z.elim id (·.2.1)) +
        D.1 (z.elim id (·.1)) (w.elim id (·.1)) + D.1 (w.elim id (·.1)) (w.elim id (·.2.1)))
      (fun _ _ => by fun_prop) (fun D h => by
        obtain ⟨E, h1, h2, h3, h4⟩ := Base.IsAbsExistsPred10 h.1 h.2
        refine ⟨E, ⟨subset_closure h1, h2, h4⟩, fun z w => ?_⟩
        have := Base.IsMvpolyPolyCardExistsPred10 h1 (fun z => .inl (z.elim id (·.1))) z w
        have b : ∀ z : Y ⊕ Y × Y × ℝ, E (.inl (z.elim id (·.1))) z ≤
            D.1 (z.elim id (·.1)) (z.elim id (·.2.1)) := by
          rintro (z | z); exacts [(h2 ..).le, h3 ..]
        exact ⟨this.1, this.2.trans (add_le_add_three (b z) (h2 ..).le (b w))⟩)
      (by rw [closure_prod_eq]; exact ⟨h, by simp⟩)
    simp only [add_zero] at h1 h2 h3
    have cm : ∀ x y, E x y = E y x := fun x y => closure_minimal (t := {D : _ → _ → ℝ | D x y = D y x}) (by
      rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩; simp [log_card_ne_zero_lem (f x)])
      (isClosed_eq (by fun_prop) (by fun_prop)) h1
    refine ⟨_, E, .inl, fun x y r => .inr (x, y, r), h1, h2, fun x y r hr => ?_, fun x y r hr r' hr' => ?_,
      fun x y x' y' r hr => (h3 r hr.1 hr.2 x y).2.2.2 x' y'⟩
    · obtain ⟨a, b, c⟩ := h3 r hr.1 hr.2 x y
      have := tensor_liouville_le_lem_248 h1 (.inl x) (.inr (x, y, r)) (.inl y)
      rw [h2] at this
      rw [M.ArtinGaloisNs28, h2]; exact ⟨by linarith, by linarith⟩
    · rcases le_total r r' with k | k
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 k)]; exact (h3 r hr.1 hr.2 x y).2.2.1 r' k hr'.2
      · rw [cm, abs_of_nonneg (sub_nonneg.2 k)]; exact (h3 r' hr'.1 hr'.2 x y).2.2.1 r k hr.2

end CoreArithmeticNs226
