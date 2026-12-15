import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

namespace Arithmetic2.MilnorWood.Cone
open MatrixLinearNs110 Arithmetic2.V.SchemeSetting
open Hyperbolic (Dominates)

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

private theorem schemes_curves_le_lem_104 (A : Subalgebra k K) (s : K) : A ≤ matrixLinearDef_4 A s :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

private theorem core_arithmetic_mem_lem_550 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ matrixLinearDef_4 A s :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private theorem artin_galois_le_lem_1878 {A : Subalgebra k K} {s t : K} (ht : t ∈ A) (matrix_linear_exists_lem_1318 : t ≠ 0) :
    matrixLinearDef_4 A s ≤ matrixLinearDef_4 A (s * t) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | hx)
  · have hinv : s⁻¹ = t * (s * t)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ matrix_linear_exists_lem_1318, mul_one]
    rw [SetLike.mem_coe, hinv]
    exact Subalgebra.mul_mem _ (schemes_curves_le_lem_104 A _ ht) (core_arithmetic_mem_lem_550 A _)
  · exact schemes_curves_le_lem_104 A _ hx

private theorem artin_galois_eq_lem_5844 {A : Subalgebra k K} {s t : K} (hs : s ∈ A) (ht : t ∈ A) (hs0 : s ≠ 0)
    (matrix_linear_exists_lem_1318 : t ≠ 0) : matrixLinearDef_4 (matrixLinearDef_4 A s) t = matrixLinearDef_4 A (s * t) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [mul_comm]
      exact artin_galois_le_lem_1878 hs hs0 (core_arithmetic_mem_lem_550 A t)
    · exact artin_galois_le_lem_1878 ht matrix_linear_exists_lem_1318 hx
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe, mul_inv]
      exact Subalgebra.mul_mem _ (schemes_curves_le_lem_104 _ _ (core_arithmetic_mem_lem_550 A s)) (core_arithmetic_mem_lem_550 _ t)
    · exact schemes_curves_le_lem_104 _ _ (schemes_curves_le_lem_104 A s hx)

private theorem artin_galois_ne_zero_of_ideal_prime_lem_2 {A : Subalgebra k K} (q : PrimeSpectrum A) {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 := fun h =>
  ht (by rw [show t = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private theorem ideal_mem_of_prime_lem_26 {A : Subalgebra k K} (q : PrimeSpectrum A) {ι : Type}
    [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ IsIdealAbsPrimeExistsPred A q) :
    ∃ t : A, t ∉ q.asIdeal ∧ ∀ i, f i ∈ matrixLinearDef_4 A t := by
  classical
  choose s hs polynomial_rings_eq_of_mvpoly_poly_lem_1140 using hf
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, s i ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hs i hi
  refine ⟨∏ i, s i, mvpoly_poly_tot_deg_le_lem_206, fun i => ?_⟩
  have hA : ((∏ j, s j : A) : K) * f i ∈ A := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), MulMemClass.coe_mul,
      mul_comm ((s i : A) : K), mul_assoc]
    exact Subalgebra.mul_mem _ (Subtype.mem _) (polynomial_rings_eq_of_mvpoly_poly_lem_1140 i)
  have coeff_ne_zero_of_val_lem := artin_galois_ne_zero_of_ideal_prime_lem_2 q mvpoly_poly_tot_deg_le_lem_206
  have hfi : f i = ((∏ j, s j : A) : K) * f i * ((∏ j, s j : A) : K)⁻¹ := by
    field_simp
  rw [hfi]
  exact Subalgebra.mul_mem _ (schemes_curves_le_lem_104 A _ hA) (core_arithmetic_mem_lem_550 A _)

private theorem ConvexMeasureNs12.ArtinGaloisNs932.mono {P : ConvexMeasureNs12 K} {S T : Set K} (hST : S ⊆ T) {n : ℕ}
    {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len} (h : P.ArtinGaloisNs932 S z a l) :
    P.ArtinGaloisNs932 T z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i => ⟨(h1 i).1, fun j => hST ((h1 i).2 j)⟩, h2.imp (fun h => hST h) (fun h => hST h),
    hST h3, hST h4⟩

private theorem ConvexMeasureNs12.ArtinGaloisNs932.core_arithmetic_mem_lem_22 {A : Subalgebra k K} (q : PrimeSpectrum A)
    {P : ConvexMeasureNs12 K} {n : ℕ} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len}
    (h : P.ArtinGaloisNs932 (IsIdealAbsPrimeExistsPred A q) z a l) : ∃ t : A, t ∉ q.asIdeal ∧ P.ArtinGaloisNs932 (matrixLinearDef_4 A t) z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_mem_hyp_2832⟩ : ∃ v, (v = P.w 4 (l 4) ∨ v = (P.w 4 (l 4))⁻¹) ∧ v ∈ IsIdealAbsPrimeExistsPred A q := by
    rcases h2 with h2 | h2
    · exact ⟨_, Or.inl rfl, h2⟩
    · exact ⟨_, Or.inr rfl, h2⟩
  obtain ⟨t, ht, hmem⟩ := ideal_mem_of_prime_lem_26 q
    (Sum.elim (fun p : Fin 5 × Fin P.len => P.w p.1 p.2 / P.w p.1 (l p.1))
      ![v, P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i, (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2))])
    (by
      rintro (⟨i, j⟩ | m)
      · exact (h1 i).2 j
      · fin_cases m
        · exact h_mem_hyp_2832
        · exact h3
        · exact h4)
  refine ⟨t, ht, fun i => ⟨(h1 i).1, fun j => hmem (Sum.inl (i, j))⟩, ?_, hmem (Sum.inr 1),
    hmem (Sum.inr 2)⟩
  rcases core_arithmetic_eq_lem_15176 with rfl | rfl
  · exact Or.inl (hmem (Sum.inr 0))
  · exact Or.inr (hmem (Sum.inr 0))

end

theorem artin_galois_eq_lem_6406 : IsCoreArithmeticEqPred2238 := by
  intro h hloc k K _ _ _ _ n P hY hn hP hdom
  obtain ⟨Y, h_step_hyp_53050⟩ := hloc k K n P hY hn hP hdom
  obtain ⟨M, N, w, s, hw0, htop, h_step_hyp_28900, hch⟩ := h.val_fld_6632 k K Y
    (fun R => ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len),
      IsChart (![0, 1] : Fin (0 + 2) → K) R z 0 ∧ P.ArtinGaloisNs932 R z a l) fun b q hq => by
      obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, hlocal⟩ := h_step_hyp_53050 b
      obtain ⟨z, a, l, hz, h_eq_hyp_5914⟩ := hlocal q hq
      obtain ⟨u, hu, hzu⟩ := h.MatrixLinearNs2798 k K n (0 + 2) ![0, 1] (Y.artin_galois_eq_lem_7100 b) q z 0
        (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩) hz
      obtain ⟨t, ht, hft⟩ := h_eq_hyp_5914.core_arithmetic_mem_lem_22 q
      have hu0 := artin_galois_ne_zero_of_ideal_prime_lem_2 q hu
      have matrix_linear_exists_lem_1318 := artin_galois_ne_zero_of_ideal_prime_lem_2 q ht
      have hut : ((u * t : Y.artin_galois_eq_lem_7100 b) : K) = u * t := rfl
      refine ⟨u * t, fun hmul => (q.isPrime.mem_or_mem hmul).elim hu ht, z, a, l, ⟨?_, ?_⟩, ?_⟩
      · exact (h.away k K (Y.artin_galois_eq_lem_7100 b) _ (u * t).2 (hut ▸ mul_ne_zero hu0 matrix_linear_exists_lem_1318)).2.1 polynomial_rings_eq_of_mvpoly_poly_lem_560
      · rw [hut, ← artin_galois_eq_lem_5844 u.2 t.2 hu0 matrix_linear_exists_lem_1318]
        exact (h.away k K (matrixLinearDef_4 (Y.artin_galois_eq_lem_7100 b) u) t (schemes_curves_le_lem_104 _ _ t.2) matrix_linear_exists_lem_1318).2.2 n (0 + 2) ![0, 1] z 0 hzu
      · rw [hut, mul_comm]
        exact hft.mono fun x hx => artin_galois_le_lem_1878 u.2 hu0 hx
  obtain ⟨ζ, h_step_hyp_26006, prop_fld_972, h_step_hyp_42968, h_step_hyp_38964⟩ := h.mvpoly_poly_exists_lem_94 k K (Fin (M + 1)) n w 0 hn (by simp [hw0])
    (by simpa [hw0] using htop)
  obtain ⟨D, hD⟩ := (h.deriv_sum_eq_of_coeff_lem k K n).1 _ h_step_hyp_42968
  choose z a l hza using fun b => (hch b).2
  have : Nonempty (Fin N) := by
    obtain ⟨j, -⟩ := h_step_hyp_28900 0 ⊤ fun _ => ValuationSubring.mem_top _
    exact ⟨j⟩
  have h_step_hyp_11184 : ∀ i, Dominates k ζ (Fin.append ζ w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact fun O _ => ⟨j, le_rfl⟩
    · simpa only [Fin.append_right] using h_step_hyp_38964 j
  have h_step_hyp_14074 : ∀ i, Dominates k (w ∘ s) (Fin.append ζ w i) := by
    intro i
    refine artin_galois_prop_of_submodule_lem_14 h_step_hyp_28900 ?_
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
  refine ⟨{
    M := n + 1 + (M + 1)
    N := N
    w := fun i => Fin.append ζ w i / ζ 0
    o := Fin.castAdd (M + 1)
    s := fun b => Fin.natAdd (n + 1) (s b)
    z := z
    a := fun _ => 0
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
      obtain ⟨hc, -⟩ := hza b
      rw [hr b]
      exact hc }, a, l, fun b => ?_⟩
  change P.ArtinGaloisNs932 (polynomial_rings_eq_lem_4130 k (fun i => Fin.append ζ w i / ζ 0)
    (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) : Set K) (z b) (a b) (l b)
  rw [hr b]
  exact (hza b).2

end Arithmetic2.MilnorWood.Cone
