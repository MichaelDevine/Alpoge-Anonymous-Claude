import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V
open scoped Classical

namespace CoreArithmeticNs3596
variable {K L ι : Type} [Field K] [Field L] [Algebra K L]

theorem polynomial_rings_mem_of_val_lem_8 (ρ : ι → K) (i j : ι) : ρ i / ρ j ∈ mvpoly_poly_finrank_eq_zero_lem ρ j := Subring.subset_closure (.inr ⟨i, rfl⟩)

theorem clear (ρ : ι → K) (j : ι) {j' : ι} (h : ρ j' ≠ 0) {a : K} (ha : a ∈ mvpoly_poly_finrank_eq_zero_lem ρ j') :
    ∀ᶠ M : ℕ in Filter.atTop, (ρ j' / ρ j) ^ M * a ∈ mvpoly_poly_finrank_eq_zero_lem ρ j := by
  have up : ∀ (a : K) (N : ℕ), (ρ j' / ρ j) ^ N * a ∈ mvpoly_poly_finrank_eq_zero_lem ρ j →
      ∀ᶠ M : ℕ in Filter.atTop, (ρ j' / ρ j) ^ M * a ∈ mvpoly_poly_finrank_eq_zero_lem ρ j := fun a N hN =>
    (Filter.eventually_ge_atTop N).mono fun M hM => by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hM
      rw [pow_add, mul_assoc]
      exact mul_mem (pow_mem (polynomial_rings_mem_of_val_lem_8 ρ j' j) c) hN
  induction ha using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨q, rfl⟩ | ⟨i, rfl⟩
    · exact up _ 0 (by rw [pow_zero, one_mul]; exact Subring.subset_closure (.inl ⟨q, rfl⟩))
    · refine up _ 1 ?_
      have : (ρ j' / ρ j) ^ 1 * (ρ i / ρ j') = ρ i / ρ j := by field_simp
      exact this ▸ polynomial_rings_mem_of_val_lem_8 ρ i j
  | zero => exact up _ 0 (by simp)
  | one => exact up _ 0 (by simp)
  | add x y _ _ hx hy => exact (hx.and hy).mono fun M c => by rw [mul_add]; exact add_mem c.1 c.2
  | neg x _ hx => exact hx.mono fun M c => by rw [mul_neg]; exact neg_mem c
  | mul x y _ _ hx hy =>
    obtain ⟨M, c⟩ := (hx.and hy).exists
    exact up _ (M + M) (by rw [pow_add, mul_mul_mul_comm]; exact mul_mem c.1 c.2)

theorem core_arithmetic_prop_lem_2520 {R : Subring K} {n : ℕ} {e : Fin n → L} {y : L} {c : K} (hc : c ∈ R) (h : ArtinGaloisNs544 R e y) :
    ArtinGaloisNs544 R e (c • y) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨fun i => c * a i, fun i => mul_mem hc (ha i), by simp only [Finset.smul_sum, mul_smul]⟩

theorem sum_prop_lem_106 {R : Subring K} {n : ℕ} {e : Fin n → L} [Fintype ι] {y : ι → L} (h : ∀ i, ArtinGaloisNs544 R e (y i)) :
    ArtinGaloisNs544 R e (∑ i, y i) := by
  choose a ha e' using h
  refine ⟨fun i => ∑ j, a j i, fun i => sum_mem fun j _ => ha j i, ?_⟩
  simp only [Finset.sum_smul, e']
  exact Finset.sum_comm

theorem matrix_linear_eq_zero_lem_904 {R : Subring K} {n : ℕ} (e : Fin n → L) (i : Fin n) : ArtinGaloisNs544 R e (e i) :=
  ⟨Pi.single i 1, fun j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by
    simp [Pi.single_apply]⟩

end CoreArithmeticNs3596
open CoreArithmeticNs3596

theorem core_arithmetic_eq_lem_15788 (h : CoreArithmeticStruct414) : PolynomialRingsStruct268 := by
  intro K L _ _ _ _ _ _ m Q d Δ s hQ hg hd hΔ
  obtain ⟨C, hC⟩ := schemes_curves_exists_lem_208 hd
  have h1 : ∀ W : ValuationSubring K, ∃ (D : SchemesCurvesNs262 K L m) (t : Finset K), Set.range (Rat.cast : ℚ → K) ⊆ W →
      ↑t ⊆ (W : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → D.CoreArithmeticNs3170 R' Q d 16 := fun W => by
    by_cases hW : Set.range (Rat.cast : ℚ → K) ⊆ W
    · obtain ⟨D, hD⟩ := h.matrix_linear_eq_lem_9562 K L W (fun q => hW ⟨q, rfl⟩) m Q d hQ hg hd
      obtain ⟨t, ht⟩ := ((h.MatrixLinearNs2798 K L).2 m Q d 16 D).1 _ hD
      exact ⟨D, t, fun _ => ht⟩
    · exact ⟨Δ, ∅, fun c => (hW c).elim⟩
  choose D t ht using h1
  obtain ⟨T, hT, polynomial_rings_iff_lem_290⟩ := (h.val_fld_6454 K).2 _ t fun W c => (ht W c).1
  obtain ⟨t₀, -, ht₀⟩ := ((h.MatrixLinearNs2798 K L).2 m Q d 16 Δ).1 _ hΔ
  let D' : Option T → SchemesCurvesNs262 K L m := fun i => i.elim Δ fun W => D W
  let t' : Option T → Finset K := fun i => i.elim (t₀ ∪ s) fun W => t W
  have good : ∀ i, ∀ R' : Subring K, ↑(t' i) ⊆ (R' : Set K) → (D' i).CoreArithmeticNs3170 R' Q d 16 := by
    rintro (_ | W) R' c
    · exact ht₀ R' fun x hx => c (Finset.mem_union_left s hx)
    · exact (ht W (hT _ W.2)).2 R' c
  obtain ⟨N, ρ, r, J, τ, combinatorics_graph_eq_lem_462, ne, cover, glue⟩ := h.schemesCurvesDef_318 K L (Option T) t' (fun i => (D' i).n) (fun i => (D' i).e)
    (fun i => (good i ⊤ (by simp)).indep) fun W hW => by
      refine ⟨?_, fun i i' c c' a => ?_⟩
      · obtain ⟨W', c, c'⟩ := polynomial_rings_iff_lem_290 W (by rintro _ ⟨q, rfl⟩; exact hW q)
        exact ⟨some ⟨W', c⟩, c'⟩
      · have g := good i W.toSubring c
        have g' := good i' W.toSubring c'
        have := ((h.canonical K L W hW m Q d 16 _ hd g').2 _).1 (matrix_linear_eq_zero_lem_904 _ a)
        rw [g'.span C hC, ← g.span C hC] at this
        exact ((h.canonical K L W hW m Q d 16 _ hd g).2 _).2 this
  have h2 : ∀ (j' : J) b, ArtinGaloisNs544 (mvpoly_poly_finrank_eq_zero_lem ρ j') (D' (τ j')).e ((D' (τ j')).u b) := fun j' b =>
    ((good _ _ (ne _ j'.2).2.2).mem b).1
  choose a ha matrix_linear_eq_lem_13958 using h2
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ (j : Fin N) (j' : J) b i, (ρ j' / ρ j) ^ M * a j' b i ∈ mvpoly_poly_finrank_eq_zero_lem ρ j := by
    refine Filter.Eventually.exists (f := Filter.atTop) ?_
    simp only [Filter.eventually_all]
    exact fun j j' b i => clear ρ j (ne _ j'.2).1 (ha j' b i)
  have q : ∀ j j', r j' * ρ j' ^ M / (r j * ρ j ^ M) = (ρ j' / ρ j) ^ M * (r j' / r j) := fun j j' => by
    rw [mul_div_mul_comm, div_pow, mul_comm]
  obtain ⟨j, hj, e⟩ := combinatorics_graph_eq_lem_462 none
  refine ⟨⟨N, ρ, J, fun j => D' (τ j), fun j => r j * ρ j ^ M, fun j c => ⟨(ne j c).1,
    mul_ne_zero (ne j c).2.1 (pow_ne_zero _ (ne j c).1)⟩, cover, fun j c => good _ _ (ne j c).2.2,
    fun j c j' c' => ?_⟩, j, hj, congrArg D' e, fun x hx => (ne j hj).2.2 ?_⟩
  · have p := pow_mem (polynomial_rings_mem_of_val_lem_8 ρ j' j) M
    rw [q]
    refine ⟨mul_mem p (glue j c j' c').1, fun i => ?_, fun b => ?_⟩
    · rw [mul_smul]; exact core_arithmetic_prop_lem_2520 p ((glue j c j' c').2 i)
    · rw [matrix_linear_eq_lem_13958 ⟨j', c'⟩ b, Finset.smul_sum]
      refine sum_prop_lem_106 fun i => ?_
      rw [← mul_smul, mul_right_comm, mul_smul]
      exact core_arithmetic_prop_lem_2520 (hM j ⟨j', c'⟩ b i) ((glue j c j' c').2 i)
  · rw [e]; exact Finset.mem_union_right t₀ hx

end Arithmetic2.CoreArithmeticNs50
