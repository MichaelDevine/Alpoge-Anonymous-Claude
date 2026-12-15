import Proofs.ArtinGalois.ArtinGaloisNs52ArtinGalois678

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal

theorem submodule_inj_abs_exists_lem : IsCoreArithmeticEqPred1606 := by
  intro _ F M _ _ _ v core_arithmetic_eq_lem_15176 hr d f hf
  classical
  suffices h : ∀ e ≤ d, ∃ g : Fin e → M, (∀ i, g i ∈ Submodule.span F (range f)) ∧ (∀ i, g i ≠ 0) ∧
      Function.Injective fun i => v (g i) from h d le_rfl
  intro e
  induction e with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ e ih =>
    intro he
    obtain ⟨g, hg, matrixLinearDef_936, hi⟩ := ih (by omega)
    by_cases h : ∃ u ∈ Submodule.span F (range f), u ≠ 0 ∧ v u ∉ range fun i => v (g i)
    · obtain ⟨u, hu, u0, hn⟩ := h
      refine ⟨Fin.cons u g, Fin.cases hu hg, Fin.cases u0 matrixLinearDef_936, ?_⟩
      convert Fin.cons_injective_of_injective hn hi using 1
      exact funext (Fin.cases rfl fun _ => rfl)
    push Not at h
    have key : ∀ u ∈ Submodule.span F (range f), u ∉ Submodule.span F (range g) → ∃ i ∈ Finset.univ.filter fun i =>
        ∃ u ∈ Submodule.span F (range f), u ∉ Submodule.span F (range g) ∧ v (g i) = v u, v (g i) = v u :=
      fun u hu hn => by
        obtain ⟨i, hi⟩ := h u hu fun e => hn (e ▸ zero_mem _)
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, u, hu, hn, hi⟩, hi⟩
    have hlt : ¬Submodule.span F (range f) ≤ Submodule.span F (range g) := fun hle => by
      have := FiniteDimensional.span_of_finite F (finite_range g)
      have h1 := (Submodule.finrank_mono hle).trans (finrank_range_le_card g)
      rw [finrank_span_eq_card hf, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨u₀, h₀, h₀'⟩ := SetLike.not_le_iff_exists.1 hlt
    obtain ⟨i, hi, hm⟩ := Finset.exists_min_image _ (fun i => v (g i)) ((key u₀ h₀ h₀').imp fun _ h => h.1)
    obtain ⟨-, u, hu, hn, e1⟩ := Finset.mem_filter.1 hi
    have abs_sum_le_lem_246 : v (g i) ≠ 0 := (map_ne_zero v).2 (matrixLinearDef_936 i)
    obtain ⟨c, hc⟩ := hr (u / g i) (by rw [map_div₀, ← e1, div_self abs_sum_le_lem_246])
    obtain ⟨j, hj, e2⟩ := key (u - c • g i) (sub_mem hu (Submodule.smul_mem _ c (hg i))) fun h' => hn (by
      simpa using add_mem h' (Submodule.smul_mem _ c (Submodule.subset_span (mem_range_self i))))
    refine absurd (hm j hj) (not_le.2 ?_)
    rw [e2, show u - c • g i = (u / g i - algebraMap F M c) * g i by
      rw [sub_mul, div_mul_cancel₀ _ (matrixLinearDef_936 i), Algebra.smul_def], map_mul]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 abs_sum_le_lem_246) hc

theorem polynomial_rings_prop_lem_1170 : IsMatrixLinearEqPred724 := by
  intro hD hP hS hW hF hV F M _ _ _ _ m x hx
  classical
  obtain ⟨q, q0, hq⟩ := hW m
  obtain ⟨v, core_arithmetic_eq_lem_15176, hvx⟩ := hP F M _ x q hx.free q0
  obtain ⟨hr, he⟩ := hF F M m x v ⟨hx.mvpoly_poly_exists_of_ideal_prime_lem⟩ core_arithmetic_eq_lem_15176 hx.free.ne_zero (by simpa only [hvx] using hq)
  simp only [hvx] at he
  have hX : ∀ s : Finset (Fin m), ∃ X : Finset M, s.image x ⊆ X ∧ ∑ i ∈ s, core_arithmetic_eq_lem_154 id {x i} ≤ core_arithmetic_eq_lem_154 id X := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, by simp, log_le_lem_442 _ _⟩
    | insert i s hi ih =>
      obtain ⟨X, h1, h2⟩ := ih
      obtain ⟨S, h3, h4, h5⟩ := hS M {x i} X
      refine ⟨S, ?_, by rw [Finset.sum_insert hi, h5]; gcongr⟩
      rw [Finset.image_insert]
      exact Finset.insert_subset (h3 (by simp)) (h1.trans h4)
  obtain ⟨X, h1, h2⟩ := hX .univ
  refine ⟨X, hx.matrix_linear_mem_of_mvpoly_poly_lem_134.mono h1, fun φ d ⟨f, hf, hl⟩ p₀ => ?_⟩
  obtain ⟨g, hg, matrixLinearDef_936, hi⟩ := hV F M v core_arithmetic_eq_lem_15176 hr d f hl
  choose e β e0 hβ using fun l => he (g l) (matrixLinearDef_936 l)
  obtain ⟨n, n0, hn⟩ : ∃ n : ℕ, 0 < n ∧ ∀ l, ∃ γ : Fin m → ℤ, v (g l) ^ n = ∏ i, q i ^ γ i := by
    refine ⟨∏ l, e l, Finset.prod_pos fun l _ => e0 l, fun l => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem e (Finset.mem_univ l)
    exact ⟨fun i => β l i * k, by simp only [hk, pow_mul, hβ, ← Finset.prod_pow, zpow_mul, zpow_natCast]⟩
  choose γ hγ using hn
  refine ⟨n * p₀ + 1, by nlinarith, ConvexMeasureNs74.matrix_linear_prop_of_lin_indep_card_lem (ι := Fin d × (Fin m → Fin (n * p₀ + 1)))
    (fun a => g a.1 ^ (n * p₀ + 1) * ∏ i, x i ^ (a.2 i : ℕ)) (fun a => ?_) ((hD F M v core_arithmetic_eq_lem_15176).1 _ _ (fun a =>
      mul_ne_zero (pow_ne_zero _ (matrixLinearDef_936 _)) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx.free.ne_zero i)))
      ?_) (by simp)⟩
  · rw [nsmul_add]
    refine PolynomialRingsNs2238.mul (PolynomialRingsNs2238.pow (PolynomialRingsNs2238.submodule_abs_le_of_matrix_lem (range_subset_iff.2 hf) (hg _)) _) (PolynomialRingsNs2238.mono ?_
      (PolynomialRingsNs2238.sum_prod_mem_of_mvpoly_poly_lem _ fun i _ => PolynomialRingsNs2238.pow (PolynomialRingsNs2238.core_arithmetic_eq_lem_154 id (Finset.mem_singleton_self (x i))) _))
    refine le_trans ?_ (nsmul_le_nsmul_right h2 _)
    rw [← Finset.sum_nsmul]
    exact Finset.sum_le_sum fun i _ => nsmul_le_nsmul_left (log_le_lem_442 _ _) (a.2 i).2.le
  rintro ⟨l, α⟩ ⟨l', α'⟩ h
  simp only [map_mul, map_pow, map_prod, hvx] at h
  have hp : ∀ (l : Fin d) (α : Fin m → Fin (n * p₀ + 1)), (v (g l) ^ (n * p₀ + 1) * ∏ i, q i ^ (α i : ℕ)) ^ n =
      ∏ i, q i ^ (γ l i * (n * p₀ + 1 : ℕ) + (α i : ℕ) * n) := fun l α => by
    simp only [fun i => zpow_add₀ (q0 i), zpow_mul, zpow_natCast, Finset.prod_mul_distrib, Finset.prod_pow, ← hγ,
      mul_pow]
    rw [pow_right_comm]
  have h3 := hq (fun i => γ l i * (n * p₀ + 1 : ℕ) + (α i : ℕ) * n - (γ l' i * (n * p₀ + 1 : ℕ) + (α' i : ℕ) * n)) (by
    simp only [fun i => zpow_sub₀ (q0 i), Finset.prod_div_distrib]
    rw [← hp l, h, hp]
    exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (q0 i)))
  have h4 : α = α' := funext fun i => Fin.ext (by
    have h5 := congrFun h3 i
    have core_arithmetic_eq_lem_23628 : ((n * p₀ + 1 : ℕ) : ℤ) ∣ (α i : ℕ) - (α' i : ℕ) :=
      ⟨(α i : ℕ) - (α' i : ℕ) + p₀ * (γ l i - γ l' i), by
        simp only [Pi.zero_apply] at h5
        push_cast at h5 ⊢
        linear_combination (-p₀) * h5⟩
    have := Int.eq_zero_of_abs_lt_dvd core_arithmetic_eq_lem_23628 (abs_lt.2 (by have := (α i).2; have := (α' i).2; omega))
    omega)
  subst h4
  rw [mul_left_inj' (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (q0 i)),
    pow_left_inj₀ zero_le zero_le (by omega)] at h
  rw [hi h]

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
