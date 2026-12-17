import Proofs.Polynomial.PolyLaurentComplexNeZero
import Proofs.Polynomial.PolyLaurentMatrixLe2

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_29639 : AuxNs2438 := by
  intro cl aux_sym_8265 fl dl aux_sym_8801 fa g k d C a u β φ f hk hg ⟨r, hr, hd, aux_sym_6589⟩ hφ hf
  have h₀ : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hp := (aux_sym_6589 0 h₀).2.2 φ f hφ hf
  have hA := aux_sym_8265.1 g _ (aux_sym_6589 0 h₀).2.1
  obtain ⟨⟨h, hh⟩, -, -, h_step_23817⟩ := fl _ g k φ f hA hk hp.1 hp.2.1
  obtain ⟨χ, E, P, H, han, h_step_265, hH⟩ :=
    aux_sym_7059 cl aux_sym_8801 fa d h₀ hd (fun s hs => ⟨(aux_sym_6589 s hs).1, (aux_sym_6589 s hs).2.1⟩) hk hg a h
  have h_step_29227 := (hH 0 h₀).2 φ f h (u 0) hφ hf (fun i => (h_step_265 i).symm) hp
  refine ⟨fun z i => (∑ j, P i j (z.1, z.2.1) * z.2.2 ^ (j : ℕ)) / E (z.1, z.2.1), h,
    ⟨χ, (han (0, β) h₀).1.continuousAt, ?_, ?_⟩, fun w hw i => ?_⟩
  · obtain ⟨c, hc, h_step_36264⟩ := (dl _ g k φ f hA hk hp.1 hp.2.1).2.2.1 _ h hp.2.2.2 hh
    refine ne_zero_of_poly_complex_lem_2 (χ := fun T => χ (0, T)) (poly_of_complex_lem_3 (u 0).2).ne_zero hc
      ((han (0, β) h₀).1.continuousAt.comp (Continuous.prodMk_right (0 : ℂ)).continuousAt) ?_
    filter_upwards [(h_step_23817 d (u 0) hp.2.2.1).1] with T hT
    obtain ⟨-, aux_sym_8921, hb⟩ := (h_step_23817 d (u 0) hp.2.2.1).2 T
    rw [← h_step_36264 T (eq_of_poly_complex_lem_12 hT aux_sym_8921 (hb hT)), (h_step_29227 T hT).1]
  · filter_upwards [isOpen_ball.mem_nhds h₀] with s hs
    obtain ⟨-, hC, aux_sym_7039⟩ := aux_sym_6589 s hs
    let φ' : (C s).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
    let f' : (C s).ring := ⟨(C s).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
    let h' : Fin k → (C s).ring := fun i => ⟨H s i, (hH s hs).1 i⟩
    have hp' := aux_sym_7039 φ' f' rfl rfl
    have key := (hH s hs).2 φ' f' h' (u s) rfl rfl (fun _ => rfl) hp'
    obtain ⟨⟨b', hb'⟩, -, -, h_step_51252⟩ := fl _ g k φ' f' (aux_sym_8265.1 g _ hC) hk hp'.1 hp'.2.1
    have hbij := (h_step_51252 d (u s) hp'.2.2.1).2
    have hx : ∀ T, ((u s).F T).Separable → ∀ x ∈ aux_sym_8060 φ' T, ∀ i,
        (∑ j, P i j (s, T) * x f' ^ (j : ℕ)) / E (s, T) = x (h' i) := fun T hT x hx i => by
      rw [← (key T hT).2.2 x hx i, mul_div_cancel_left₀ _ (key T hT).2.1]
    refine ⟨fun z hz => complex_analytic_lem_11 z.2 (han (s, z.1) hs).2.1 (han (s, z.1) hs).2.2 (key z.1 hz.2.1).2.1, ?_,
      fun T hT => ?_⟩
    · choose M hM using fun i => hb'.aux_sym_385 (h' i) β 1
      refine ⟨∑ i, |M i|, fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      obtain ⟨x, h_step_14262, hxz⟩ := ((hbij z.1).2.2 hz.2.1).surjOn
        (mem_rootSet.2 ⟨(hbij z.1).1.ne_zero, by simpa using hz.2.2⟩)
      have hxi := hx z.1 hz.2.1 x h_step_14262 i
      simp only at hxz ⊢
      rw [← hxz, hxi]
      exact ((hM i x (h_step_14262.symm ▸ hz.1)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i))
    · rw [← (key T hT).1]
      exact matrix_det_eq_of_poly_lem_4 hT ((hbij T).2.2 hT) h'
        (fun Y i => (∑ j, P i j (s, T) * Y ^ (j : ℕ)) / E (s, T)) (hx T hT)
  · simp only
    rw [← (h_step_29227 _ hw).2.2 w rfl i, mul_div_cancel_left₀ _ (h_step_29227 _ hw).2.1]

end aux_sym_5167.aux_sym_7962.AuxNs5282
