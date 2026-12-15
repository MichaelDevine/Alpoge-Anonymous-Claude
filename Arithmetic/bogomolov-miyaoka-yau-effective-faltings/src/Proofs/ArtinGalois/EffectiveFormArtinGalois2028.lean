import Proofs.AbelianHeights.AbelianHeightsNs320ComplexAnalyticEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial CoreArithmeticNs3662 Parshin SearchHeights AbelianHeightsNs320
open Parshin.LinearRecurrenceNs8 (IsIntegralExistsPred)
open scoped Classical Pointwise NNReal

namespace ArtinGaloisNs1538

theorem artin_galois_prop_lem_2028 {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (A : IntermediateField ℚ K) (h : ∀ c, algebraMap F K c ∈ A) : Algebra.IsAlgebraic A K := by
  let : Algebra F A := ((algebraMap F K).codRestrict A h).toAlgebra
  have : IsScalarTower F A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := F) A

theorem convex_measure_eq_lem_122 (x : ℕ → ℂ) : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (σ : K →+* ℂ)
    (y : ℕ → K), (∀ u, x u = σ (y u)) ∧ ∀ A : IntermediateField ℚ K, (∀ u, y u ∈ A) → Algebra.IsAlgebraic A K := by
  let F := Subfield.closure (Set.range x)
  have gen : ∀ (K : Type) [Field K] [CharZero K] [Algebra F K] [Algebra.IsAlgebraic F K] (A : IntermediateField ℚ K),
      (∀ u, algebraMap F K ⟨x u, Subfield.subset_closure ⟨u, rfl⟩⟩ ∈ A) → Algebra.IsAlgebraic A K := by
    intro K _ _ _ _ A h
    refine artin_galois_prop_lem_2028 (F := F) A fun ⟨c, hc⟩ => ?_
    have : F ≤ (A.toSubfield.comap (algebraMap F K)).map F.subtype := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨u, rfl⟩
      exact ⟨_, h u, rfl⟩
    obtain ⟨c', h1, rfl⟩ := this hc
    exact h1
  let σ : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨AlgebraicClosure F, _, inferInstance, inferInstance, σ, _, fun u => (σ.commutes ⟨x u, _⟩).symm,
    gen (AlgebraicClosure F)⟩

theorem artin_galois_eq_lem_30 {K ι : Type} [Fintype ι] (g : K → ℝ) (c : ι → K) :
    (⨆ a : (Finset.univ.image c : Finset K), g a) = ⨆ j, g (c j) := by
  unfold iSup
  congr 1
  ext t
  simp

theorem artin_galois_le_of_nat_deg_lem {K : Type} [Field K] (β : Valuation K ℝ≥0) {S : Finset K} {c : ℝ≥0} (h : ∀ s ∈ S, β s ≤ c) (a : ℕ) :
    ∀ t ∈ S ^ a, β t ≤ c ^ a := by
  induction a with
  | zero => intro t ht; rw [pow_zero, Finset.mem_one] at ht; simp [ht]
  | succ a ih =>
    intro t ht
    rw [pow_succ] at ht
    obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_mul.1 ht
    rw [map_mul, pow_succ]
    exact mul_le_mul' (ih s hs) (h s' hs')

theorem artin_galois_lt_lem_346 {K : Type} [Field K] (r : ℕ) (y : ℕ → K) (i j : ℕ) : (Set.range (complex_analytic_eq_lem_98 r y i j)).Finite := by
  refine (((Set.finite_Iio (4 * r + 2)).image (complex_analytic_eq_lem_98 r y i j)).insert 0).subset ?_
  rintro _ ⟨u, rfl⟩
  by_cases hu : u < 4 * r + 2
  · exact Or.inr ⟨u, hu, rfl⟩
  · left
    unfold complex_analytic_eq_lem_98
    split_ifs
    · rw [core_arithmetic_prop_lem_2, ite_eq_right (by omega), zero_div]
    · rw [abelian_heights_eq_zero_lem_108 y (by omega), zero_div]

theorem statement_type_bridge {K k k' : Type} [Field K] [Field k] [Field k'] (σ : K →+* k) (ι : K →+* k') (y : ℕ → K) :
    CombinatoricsGraphNs772 (fun u => σ (y u)) fun u => ι (y u) := by
  intro p
  have h1 : aeval (fun u => σ (y u)) p = σ (aeval y p) := (comp_aeval_apply y σ.toIntAlgHom p).symm
  have h2 : aeval (fun u => ι (y u)) p = ι (aeval y p) := (comp_aeval_apply y ι.toIntAlgHom p).symm
  rw [h1, h2, map_eq_zero σ, map_eq_zero ι]

end ArtinGaloisNs1538

open ArtinGaloisNs1538 in
theorem artin_galois_eq_lem_2346 : IsPolynomialRingsEqPred1190 := by
  intro h_step_hyp_7826 hInt hC r m x ⟨⟨i₀, hi₀, hs₀⟩, l₀, hl₀, ht₀⟩
  refine or_iff_not_imp_right.2 fun core_arithmetic_eq_lem_7230 => ?_
  rw [not_not] at core_arithmetic_eq_lem_7230
  obtain ⟨K, _, _, _, σ, y, hy, halg⟩ := convex_measure_eq_lem_122 (core_arithmetic_prop_lem_2 r x)
  have hx : ∀ u < 2 * r, x u = σ (y u) := fun u hu => by rw [← hy, core_arithmetic_prop_lem_2, ite_eq_left hu]
  let S : Finset K := Finset.univ.image fun i : Fin r => y (2 * i)
  let T : Finset K := Finset.univ.image fun i : Fin r => y (2 * i + 1)
  let H : Finset K := Finset.univ.image fun j : Fin (2 * r + 1) => computable_eq_lem_6 1 y j
  have matrix_linear_ne_zero_lem_350 : ∀ l < r, y (2 * l + 1) ∈ T := fun l hl => Finset.mem_image.2 ⟨⟨l, hl⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨f, n, hf, hD⟩ := h_step_hyp_7826 K S T H m (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩)
    ⟨y (2 * i₀), Finset.mem_image.2 ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, rfl⟩, fun h => hs₀ (by
      rw [hx _ (by omega), h, map_zero])⟩
    ⟨y (2 * l₀ + 1), matrix_linear_ne_zero_lem_350 _ hl₀, fun h => ht₀ (by rw [hx _ (by omega), h, map_zero])⟩
    (halg _ fun u => by
      by_cases hu : u < 2 * r
      · exact IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨u + 1, by omega⟩, Finset.mem_univ _, rfl⟩))
      · have : y u = 0 := by rw [← map_eq_zero σ, ← hy, core_arithmetic_prop_lem_2, ite_eq_right hu]
        rw [this]
        exact zero_mem _)
    (fun L Ω _ _ _ t ht ι => by
      have := core_arithmetic_eq_lem_7230 L Ω t ht (fun u => ι (y u)) (by rw [funext hy]; exact statement_type_bridge σ ι y)
      have e (c : Fin r → K) : (fun b : ArtinGaloisDefsNs6 L t => Real.log (LinearRecurrenceNs8.ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, ι, IsIntegralExistsPred b.1⟩ (Finset.univ.image c))) =
          fun b : ArtinGaloisDefsNs6 L t => Real.log (⨆ i, (b.1 (ι (c i)) : ℝ)) :=
        funext fun b => congrArg Real.log (artin_galois_eq_lem_30 (fun a => (b.1 (ι a) : ℝ)) c)
      rw [e, e]
      exact this)
  have key : ∀ p : Fin r × Fin (2 * r + 1) × Fin r, ∃ N, y (2 * p.1) * computable_eq_lem_6 1 y p.2.1 = 0 ∨
      CoreArithmeticNs156 N (f * y (2 * p.2.2 + 1) ^ (m * n + 1) / (y (2 * p.1) ^ (m * n) * computable_eq_lem_6 1 y p.2.1 ^ n))
        (complex_analytic_eq_lem_98 r y p.1 p.2.1) := by
    rintro ⟨i, j, l⟩
    dsimp only
    by_cases h0 : y (2 * i) * computable_eq_lem_6 1 y j = 0
    · exact ⟨0, .inl h0⟩
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    have := hInt K (artin_galois_lt_lem_346 r y i j).toFinset
      (f * y (2 * l + 1) ^ (m * n + 1) / (y (2 * i) ^ (m * n) * computable_eq_lem_6 1 y j ^ n)) fun β hβ hz => by
        have hz' (u) : β (complex_analytic_eq_lem_98 r y i j u) ≤ 1 := hz _ ((Set.Finite.mem_toFinset _).2 ⟨u, rfl⟩)
        have p1 : 0 < β (y (2 * i)) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff β).2 h1)
        have p2 : 0 < β (computable_eq_lem_6 1 y j) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff β).2 h2)
        have hS : ∀ s ∈ S, β s ≤ β (y (2 * i)) := fun s hs => by
          obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hs
          have := hz' (2 * i')
          rwa [complex_analytic_eq_lem_98, ite_eq_left (by omega), core_arithmetic_prop_lem_2, ite_eq_left (by omega), map_div₀, div_le_one₀ p1] at this
        have hH : ∀ s ∈ H, β s ≤ β (computable_eq_lem_6 1 y j) := fun s hs => by
          obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hs
          have := hz' (2 * j' + 1)
          rwa [complex_analytic_eq_lem_98, ite_eq_right (by omega), show (2 * j' + 1) / 2 = (j' : ℕ) by omega, abelian_heights_eq_lem_1638 y (by omega), map_div₀,
            div_le_one₀ p2] at this
        obtain ⟨t, ht, le⟩ := hD β hβ _
          (Finset.mul_mem_mul (Finset.mem_singleton_self f) (Finset.pow_mem_pow (matrix_linear_ne_zero_lem_350 l l.2)))
        obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_mul.1 ht
        rw [map_div₀, map_mul β (_ ^ _), map_pow β (y (2 * i)), map_pow β (computable_eq_lem_6 1 y j), div_le_one₀ (by positivity)]
        rw [map_mul β s] at le
        exact le.trans (mul_le_mul' (artin_galois_le_of_nat_deg_lem β hS _ s hs) (artin_galois_le_of_nat_deg_lem β hH _ s' hs'))
    rw [Set.Finite.coe_toFinset] at this
    obtain ⟨N, hN⟩ := (hC.ex _ _).1 this
    exact ⟨N, .inr hN⟩
  choose N hN using key
  refine ⟨n, Finset.univ.sup N, core_arithmetic_iff_lem_14.2 ⟨σ f, (map_ne_zero σ).2 hf, (abelian_heights_iff_lem_144 σ hC hx).2 fun i hi j hj l hl => ?_⟩⟩
  exact (hN (⟨i, hi⟩, ⟨j, by omega⟩, ⟨l, hl⟩)).imp_right (hC.mono (Finset.le_sup (Finset.mem_univ _)))

end Arithmetic2.EffectiveForm
