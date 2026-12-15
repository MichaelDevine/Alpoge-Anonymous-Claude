import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic

section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem artin_galois_eq_lem_2400 {κ : Type} {g : κ → K} {f : K} (h : Dominates k g f) (c : K) :
    Dominates k (fun j => g j / c) (f / c) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  refine ⟨j, ?_⟩
  simp only [div_eq_inv_mul, map_mul]
  exact IsOrderedMonoid.mul_le_mul_right _ _ hj _

private theorem artin_galois_prop_of_submodule_lem_14 {κ : Type} [Finite κ] [Nonempty κ] {m : ℕ} {g : κ → K}
    {v : Fin m → K} (core_arithmetic_eq_lem_15176 : ∀ i, Dominates k g (v i)) {f : K}
    (hf : f ∈ Submodule.span k (Set.range v)) : Dominates k g f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  intro O hO
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (g j)
  refine ⟨j, Valuation.map_sum_le _ fun i _ => ?_⟩
  obtain ⟨j', hj'⟩ := core_arithmetic_eq_lem_15176 i O hO
  rw [Algebra.smul_def, map_mul]
  have hc : O.valuation (algebraMap k K (c i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  calc O.valuation (algebraMap k K (c i)) * O.valuation (v i) ≤ O.valuation (v i) :=
        mul_le_of_le_one_left' hc
    _ ≤ O.valuation (g j') := hj'
    _ ≤ O.valuation (g j) := hj j'

private theorem artin_galois_eq_of_submodule_lem_8 {m l : ℕ} (w : Fin m → K) (ζ : Fin l → K)
    (hζ : ∀ i, ζ i ∈ Submodule.span k (Set.range w)) (t : K) :
    polynomial_rings_eq_lem_4130 k (Fin.append ζ w) t = polynomial_rings_eq_lem_4130 k w t := by
  unfold polynomial_rings_eq_lem_4130
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hζ j)
      simp only [Fin.append_left, SetLike.mem_coe, ← hc, Finset.sum_div, smul_div_assoc]
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) i)) _
    · simp only [Fin.append_right, SetLike.mem_coe]
      exact Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) j)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨Fin.natAdd l i, by simp⟩

end

theorem abs_exists_lem_302 : SchemesCurvesNs148 := by
  intro h_step_hyp_54414 h_step_hyp_12012 h_eq_hyp_9294 h_step_hyp_58044 h_step_hyp_32066 h_step_hyp_5960 k K _ _ _ _ n d y hY hn hinj h0 h1
  obtain ⟨Y, h_step_hyp_4014⟩ := h_eq_hyp_9294 k K n d y hY hn hinj h0 h1
  obtain ⟨M, N, w, s, hw0, htop, hdom, hch⟩ := h_step_hyp_5960 k K Y
    (fun R => ∃ (z : Fin n → K) (a : Fin n → ℕ), IsChart y R z a) fun b q hq => by
      obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, hloc⟩ := h_step_hyp_4014 b
      obtain ⟨z, a, hz⟩ := hloc q hq
      obtain ⟨u, hu, hzu⟩ := h_step_hyp_32066 k K n (d + 2) y (Y.artin_galois_eq_lem_7100 b) q z a
        (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩) hz
      have hu0 : (u : K) ≠ 0 := fun h => hu (by
        rw [show u = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
      exact ⟨u, hu, z, a, (h_step_hyp_58044 k K (Y.artin_galois_eq_lem_7100 b) u u.2 hu0).2.1 polynomial_rings_eq_of_mvpoly_poly_lem_560, hzu⟩
  obtain ⟨ζ, h_step_hyp_26006, prop_fld_972, h_step_hyp_42968, h_step_hyp_38964⟩ := h_step_hyp_54414 k K (Fin (M + 1)) n w 0 hn (by simp [hw0])
    (by simpa [hw0] using htop)
  obtain ⟨D, hD⟩ := (h_step_hyp_12012 k K n).1 _ h_step_hyp_42968
  choose z a hza using fun b => (hch b).2
  have : Nonempty (Fin N) := by
    obtain ⟨j, -⟩ := hdom 0 ⊤ fun _ => ValuationSubring.mem_top _
    exact ⟨j⟩
  have h_step_hyp_11184 : ∀ i, Dominates k ζ (Fin.append ζ w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact fun O _ => ⟨j, le_rfl⟩
    · simpa only [Fin.append_right] using h_step_hyp_38964 j
  have h_step_hyp_14074 : ∀ i, Dominates k (w ∘ s) (Fin.append ζ w i) := by
    intro i
    refine artin_galois_prop_of_submodule_lem_14 hdom ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using h_step_hyp_26006 j
    · rw [Fin.append_right]
      exact Submodule.subset_span (Set.mem_range_self (f := w) j)
  have hr : ∀ b, polynomial_rings_eq_lem_4130 k (fun i => Fin.append ζ w i / ζ 0)
      (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) = polynomial_rings_eq_lem_4130 k w (w (s b)) := by
    intro b
    rw [← artin_galois_eq_of_submodule_lem_8 w ζ h_step_hyp_26006 (w (s b))]
    unfold polynomial_rings_eq_lem_4130
    congr 2
    funext i
    simp only [Fin.append_right, div_div_div_cancel_right₀ prop_fld_972]
  exact ⟨{
    M := n + 1 + (M + 1)
    N := N
    w := fun i => Fin.append ζ w i / ζ 0
    o := Fin.castAdd (M + 1)
    s := fun b => Fin.natAdd (n + 1) (s b)
    z := z
    a := a
    D := D
    one := by simp only [Fin.append_left]; exact div_self prop_fld_972
    basis := by simpa only [Fin.append_left] using h_step_hyp_42968
    dual := fun i j => by simpa only [Fin.append_left] using hD i j
    ne := fun b => div_ne_zero (by simpa only [Fin.append_right] using (hch b).1) prop_fld_972
    top := by
      rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h1 : w i / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) i, by simp⟩
      have h2 : 1 / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) 0, by simp [hw0]⟩
      have h3 := IntermediateField.div_mem _ h1 h2
      rwa [div_div_div_cancel_right₀ prop_fld_972, div_one] at h3
    dom := fun i => ⟨by
        convert artin_galois_eq_lem_2400 (h_step_hyp_11184 i) (ζ 0) using 1
        funext j
        simp,
      by
        convert artin_galois_eq_lem_2400 (h_step_hyp_14074 i) (ζ 0) using 1
        funext j
        simp⟩
    artin_galois_eq_lem_7100 := fun b => by
      obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, hc⟩ := hza b
      exact ⟨by rw [hr b]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560, by rw [hr b]; exact hc⟩ }⟩

end Arithmetic2.MilnorWood.MatrixLinearNs110
