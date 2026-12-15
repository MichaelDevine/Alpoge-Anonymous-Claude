module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2
public import Proofs.WittSubspace.LogCotangentIntegralAt
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace ArtinGaloisNs2386
open MvPolynomial PolynomialRingsNs1216
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem artin_galois_eq_of_mvpoly_poly_lem_32 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem mvpoly_poly_eq_lem_1168 {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (t : Fin (r + 1) → T) (c : Fin (r + 1) → E)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := artin_galois_eq_of_mvpoly_poly_lem_32 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_eq_hyp_9734 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_eq_hyp_9734, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem artin_galois_mem_of_mvpoly_poly_lem_90 {R K σ : Type} [CommSemiring R] [Field K] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ a, algebraMap R K a ∈ O) {z : σ → K} (hz : ∀ l, z l ∈ O) (p : MvPolynomial σ R) :
    aeval z p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hR a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hz i)

def mvpolyPolyMvpolyDef_326 (G : ω.PolynomialRingsNs1508) {E : Type} [Field E] [Algebra k E] (Q : MvPolynomial (Fin (r + 1)) E)
    (c : Fin (r + 1) → E) (j : Fin G.n) : MvPolynomial (Fin (r + 1)) E :=
  bind₁ (fun l => (aeval (Sum.elim X fun m => C (c m)) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q

private theorem matrix_linear_eq_of_mvpoly_poly_lem_440 (G : ω.PolynomialRingsNs1508) {E T : Type} [Field E] [Algebra k E] [CommRing T]
    [Algebra k T] [Algebra E T] [IsScalarTower k E T] (Q : MvPolynomial (Fin (r + 1)) E) (c : Fin (r + 1) → E)
    (j : Fin G.n) (t : Fin (r + 1) → T) :
    aeval t (mvpolyPolyMvpolyDef_326 G Q c j) =
      aeval (fun l => aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) (G.law j l)) Q := by
  rw [mvpolyPolyMvpolyDef_326, aeval_bind₁]
  simp only [mvpoly_poly_eq_lem_1168]

private theorem sum_mem_lem_528 (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ) {E K : Type} [Field E] [IsAlgClosed E]
    [Field K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.CoreArithmeticNs62 K}
    {ξ : Fin (r + 1) → K} (hP : P.ConvexMeasureNs74 ξ) {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (h_step_hyp_59752 : ξ o = 1)
    (S : G.CoreArithmeticNs62 E → Prop) (Q : MvPolynomial (Fin (r + 1)) E)
    (h : ∀ (p : G.CoreArithmeticNs62 E) (x : Fin (r + 1) → E), P.Specialises E p → p.ConvexMeasureNs74 x →
      ∃ (s : G.CoreArithmeticNs62 E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.ConvexMeasureNs74 c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ (n : ℕ) (b : Fin n → MvPolynomial (Fin (r + 1)) E) (s : Fin n → G.CoreArithmeticNs62 E) (c : Fin n → Fin (r + 1) → E)
      (j : Fin n → Fin G.n), (∀ i, S (s i) ∧ (s i).ConvexMeasureNs74 (c i)) ∧
      ∑ i, aeval ξ (b i) * aeval (fun l => aeval (Sum.elim ξ fun m => IsScalarTower.toAlgHom k E K (c i m))
        (G.law (j i) l)) Q = 1 := by
  classical
  let F : {t : G.CoreArithmeticNs62 E × (Fin (r + 1) → E) × Fin G.n // S t.1 ∧ t.1.ConvexMeasureNs74 t.2.1} →
      MvPolynomial (Fin (r + 1)) E := fun t => mvpolyPolyMvpolyDef_326 G Q t.1.2.1 t.1.2.2
  have htop : RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K) ⊔ Ideal.span (Set.range F) = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
    obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
    have hx : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := fun q hq =>
      (mem_vanishingIdeal_singleton_iff x q).1 (hle (Ideal.mem_sup_left (RingHom.mem_ker.2 hq)))
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [h_step_hyp_59752])
      simpa [sub_eq_zero] using this
    have h_lt_hyp_2280 : ∀ i, aeval x (ρ i) = 0 := fun i => by
      have := hx (map (algebraMap k E) (ρ i))
        (by rw [aeval_map_algebraMap]; exact CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 hρ hP i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h_lt_hyp_2280 ⟨o, ho, by rw [hxo]; exact one_ne_zero⟩
    obtain ⟨s, c, j, hs, hc, hQ⟩ := h p x ((CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hP hp h_step_hyp_59752 hxo).2 hx) hp
    apply hQ
    have hmem : F ⟨(s, c, j), hs, hc⟩ ∈ vanishingIdeal E {x} :=
      hle (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩))
    rw [mem_vanishingIdeal_singleton_iff, matrix_linear_eq_of_mvpoly_poly_lem_440] at hmem
    simpa using hmem
  have h1 : (1 : MvPolynomial (Fin (r + 1)) E) ∈
      RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K) ⊔ Ideal.span (Set.range F) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨a, ha, z, hz, h_eventually_hyp_194⟩ := Submodule.mem_sup.1 h1
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose t ht using fun i => (g i).2
  refine ⟨n, f, fun i => (t i).1.1, fun i => (t i).1.2.1, fun i => (t i).1.2.2, fun i => (t i).2, ?_⟩
  have := congrArg (aeval ξ) h_eventually_hyp_194
  rw [map_add, RingHom.mem_ker.1 ha, zero_add, map_sum, map_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, map_mul, ← ht i, matrix_linear_eq_of_mvpoly_poly_lem_440]

private theorem matrix_linear_prop_of_mvpoly_poly_lem_328 (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ) {E K : Type} [Field E] [IsAlgClosed E]
    [Field K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.CoreArithmeticNs62 K}
    {ξ : Fin (r + 1) → K} (hP : P.ConvexMeasureNs74 ξ) {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (h_step_hyp_59752 : ξ o ≠ 0)
    (S : G.CoreArithmeticNs62 E → Prop) (Q : MvPolynomial (Fin (r + 1)) E) {e : ℕ} (hQ : Q.IsHomogeneous e) (he : 0 < e)
    (h : ∀ (p : G.CoreArithmeticNs62 E) (x : Fin (r + 1) → E), P.Specialises E p → p.ConvexMeasureNs74 x →
      ∃ (s : G.CoreArithmeticNs62 E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.ConvexMeasureNs74 c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ CoreArithmeticNs428 : List (G.CoreArithmeticNs62 E × (Fin (r + 1) → K)),
      (∀ t ∈ CoreArithmeticNs428, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).ConvexMeasureNs74 t.2 ∧ aeval t.2 Q ≠ 0) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, ξ l / ξ o ∈ O) →
        ∃ t ∈ CoreArithmeticNs428, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O := by
  classical
  obtain ⟨val_fld_48, hP', h_step_hyp_4366, h_step_hyp_43468⟩ : ∃ val_fld_48 : Fin (r + 1) → K, P.ConvexMeasureNs74 val_fld_48 ∧ val_fld_48 o = 1 ∧ ∀ l, val_fld_48 l = ξ l / ξ o :=
    ⟨(ξ o)⁻¹ • ξ, hP.smul (inv_ne_zero h_step_hyp_59752), by simp [h_step_hyp_59752], fun l => by simp [div_eq_inv_mul]⟩
  obtain ⟨n, b, s, c, j, mvpoly_poly_supp_mem_lem_114, hsum⟩ := sum_mem_lem_528 G hρ hP' ho h_step_hyp_4366 S Q h
  obtain ⟨y, hy⟩ : ∃ y : Fin n → Fin (r + 1) → K, ∀ i, y i =
      fun l => aeval (Sum.elim val_fld_48 fun m => IsScalarTower.toAlgHom k E K (c i m)) (G.law (j i) l) :=
    ⟨_, fun _ => rfl⟩
  simp only [← hy] at hsum
  have hmem : ∀ i, aeval (y i) Q ≠ 0 → (s i, y i) ∈
      (List.ofFn fun i => (s i, y i)).filter fun t => aeval t.2 Q ≠ 0 := fun i h0 =>
    List.mem_filter.2 ⟨List.mem_ofFn.2 ⟨i, rfl⟩, by simpa using h0⟩
  refine ⟨(List.ofFn fun i => (s i, y i)).filter fun t => aeval t.2 Q ≠ 0, ?_, ?_⟩
  · intro t ht
    obtain ⟨hti, h_step_hyp_45786⟩ := List.mem_filter.1 ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hti
    have hQi : aeval (y i) Q ≠ 0 := by simpa using h_step_hyp_45786
    refine ⟨(mvpoly_poly_supp_mem_lem_114 i).1, ?_, hQi⟩
    obtain ⟨l, hl⟩ : ∃ l, y i l ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push_neg at core_arithmetic_eq_lem_7230
      apply hQi
      have hy0 : y i = (0 : K) • y i := by
        funext l
        simp [core_arithmetic_eq_lem_7230 l]
      rw [hy0, polynomial_rings_eq_of_mvpoly_poly_lem_662 hQ, zero_pow he.ne', zero_mul]
    have mvpoly_poly_coeff_eq_lem_106 := PolynomialRingsNs1508.polynomial_rings_eq_lem_3870 G hρ (IsScalarTower.toAlgHom k E K) (mvpoly_poly_supp_mem_lem_114 i).2
    rw [hy i] at hl ⊢
    exact G.sound K P _ val_fld_48 _ hP' mvpoly_poly_coeff_eq_lem_106 (j i) l hl
  · intro O hO h_mem_hyp_2202
    have h_step_hyp_16402 : ∀ a : k, algebraMap k K a ∈ O := fun a => by
      rw [IsScalarTower.algebraMap_apply k E K]
      exact hO _
    have h_mem_hyp_2612 : ∀ i l, y i l ∈ O := fun i l => by
      rw [hy i]
      refine artin_galois_mem_of_mvpoly_poly_lem_90 O h_step_hyp_16402 (fun m => ?_) _
      cases m with
      | inl m => simpa [h_step_hyp_43468] using h_mem_hyp_2202 m
      | inr m => simpa using hO (c i m)
    have hbO : ∀ i, aeval val_fld_48 (b i) ∈ O := fun i =>
      artin_galois_mem_of_mvpoly_poly_lem_90 O hO (fun l => by simpa [h_step_hyp_43468] using h_mem_hyp_2202 l) _
    have h_step_hyp_61046 : ∀ i, aeval (y i) Q ∈ O := fun i => artin_galois_mem_of_mvpoly_poly_lem_90 O hO (h_mem_hyp_2612 i) _
    by_contra hno
    push_neg at hno
    have hlt : ∀ i, O.valuation (aeval (y i) Q) < 1 := by
      intro i
      by_cases h0 : aeval (y i) Q = 0
      · rw [h0, map_zero]
        exact zero_lt_one
      · have hnot := hno (s i, y i) (hmem i h0) (h_mem_hyp_2612 i)
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (h_step_hyp_61046 i)) fun h1 => hnot ?_
        rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
    have core_arithmetic_eq_lem_15176 := congrArg O.valuation hsum
    rw [map_one] at core_arithmetic_eq_lem_15176
    refine (ne_of_lt ?_) core_arithmetic_eq_lem_15176
    refine O.valuation.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hbO i))) (hlt i)

theorem core_arithmetic_prop_lem_2340 (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ) {E K : Type} [Field E] [IsAlgClosed E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.CoreArithmeticNs62 K} {ξ : Fin (r + 1) → K}
    (hP : P.ConvexMeasureNs74 ξ) (S : G.CoreArithmeticNs62 E → Prop) (Q : MvPolynomial (Fin (r + 1)) E) {e : ℕ} (hQ : Q.IsHomogeneous e)
    (he : 0 < e)
    (h : ∀ (p : G.CoreArithmeticNs62 E) (x : Fin (r + 1) → E), P.Specialises E p → p.ConvexMeasureNs74 x →
      ∃ (s : G.CoreArithmeticNs62 E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.ConvexMeasureNs74 c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ CoreArithmeticNs428 : List (G.CoreArithmeticNs62 E × (Fin (r + 1) → K)),
      (∀ t ∈ CoreArithmeticNs428, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).ConvexMeasureNs74 t.2 ∧ aeval t.2 Q ≠ 0) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → IntegralAt ω.Λ O ξ →
        ∃ t ∈ CoreArithmeticNs428, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O := by
  classical
  have key : ∀ o : Fin (r + 1), ∃ CoreArithmeticNs428 : List (G.CoreArithmeticNs62 E × (Fin (r + 1) → K)),
      (∀ t ∈ CoreArithmeticNs428, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).ConvexMeasureNs74 t.2 ∧ aeval t.2 Q ≠ 0) ∧
      (ω.Λ o = ∅ → ξ o ≠ 0 → ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, ξ l / ξ o ∈ O) →
        ∃ t ∈ CoreArithmeticNs428, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O) := by
    intro o
    by_cases ho : ω.Λ o = ∅ ∧ ξ o ≠ 0
    · obtain ⟨CoreArithmeticNs428, h1, h2⟩ := matrix_linear_prop_of_mvpoly_poly_lem_328 G hρ hP ho.1 ho.2 S Q hQ he h
      exact ⟨CoreArithmeticNs428, h1, fun _ _ => h2⟩
    · exact ⟨[], by simp, fun h1 h2 => (ho ⟨h1, h2⟩).elim⟩
  choose CoreArithmeticNs428 h_le_hyp_1048 using key
  refine ⟨(List.finRange (r + 1)).flatMap CoreArithmeticNs428, fun t ht => ?_, fun O hO hI => ?_⟩
  · obtain ⟨o, -, hto⟩ := List.mem_flatMap.1 ht
    exact (h_le_hyp_1048 o).1 t hto
  · obtain ⟨o, ho, h_step_hyp_59752, hl⟩ := hI
    obtain ⟨t, ht, h_mem_hyp_2992⟩ := (h_le_hyp_1048 o).2 ho h_step_hyp_59752 O hO hl
    exact ⟨t, List.mem_flatMap.2 ⟨o, List.mem_finRange o, ht⟩, h_mem_hyp_2992⟩

end ArtinGaloisNs2386
end Corollaries.LogCotangent
