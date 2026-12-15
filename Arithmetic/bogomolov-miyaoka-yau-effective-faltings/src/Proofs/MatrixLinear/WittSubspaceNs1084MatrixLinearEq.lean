module
public import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084
open AbcStatement MvPolynomial

namespace MatrixLinearNs736

variable (P : Pair)

theorem matrix_linear_eq_of_mvpoly_poly_lem_84 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    mvpolyPolyDef_1186 P b (p * p') = mvpolyPolyDef_1186 P b p * mvpolyPolyDef_1186 P b p' := map_mul _ _ _

theorem matrix_linear_eq_of_mvpoly_poly_lem_366 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) (e : ℕ) :
    mvpolyPolyDef_1186 P b (p ^ e) = mvpolyPolyDef_1186 P b p ^ e := map_pow _ _ _

theorem matrix_linear_eq_of_mvpoly_poly_lem_160 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    mvpolyPolyDef_1186 P b (p + p') = mvpolyPolyDef_1186 P b p + mvpolyPolyDef_1186 P b p' := map_add _ _ _

theorem mvpoly_poly_mem_lem_40 (b : Fin (P.M + 1)) (z : ℤ) : mvpolyPolyDef_1186 P b (C z) = z := by
  simp [mvpolyPolyDef_1186]

theorem matrix_linear_mem_of_mvpoly_poly_lem_100 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : mvpolyPolyDef_1186 P b p ∈ P.artin_galois_eq_lem_7100 b := by
  have h : mvpolyPolyDef_1186 P b p = aeval (fun i => P.x i / P.x b) (map (algebraMap ℤ ℚ) p) :=
    (aeval_map_algebraMap ℚ _ p).symm
  rw [h, Pair.artin_galois_eq_lem_7100, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem mvpoly_poly_eq_lem_1782 (b : Fin (P.M + 1)) {y : P.K} (hy : y ∈ P.artin_galois_eq_lem_7100 b) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, mvpolyPolyDef_1186 P b p = E * y := by
  let A : Subalgebra ℚ P.K :=
    { carrier := {y | ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, mvpolyPolyDef_1186 P b p = E * y}
      mul_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, p * p', ?_⟩
        rw [matrix_linear_eq_of_mvpoly_poly_lem_84, hp, hp']
        push_cast
        ring
      add_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, C (F : ℤ) * p + C (E : ℤ) * p', ?_⟩
        rw [matrix_linear_eq_of_mvpoly_poly_lem_160, matrix_linear_eq_of_mvpoly_poly_lem_84, matrix_linear_eq_of_mvpoly_poly_lem_84, mvpoly_poly_mem_lem_40, mvpoly_poly_mem_lem_40, hp, hp']
        push_cast
        ring
      algebraMap_mem' := fun r => by
        refine ⟨r.den, r.den_pos, C r.num, ?_⟩
        have hd : (r.den : P.K) ≠ 0 := by exact_mod_cast r.den_nz
        rw [mvpoly_poly_mem_lem_40, eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hd] }
  have hle : P.artin_galois_eq_lem_7100 b ≤ A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, one_pos, X i, by simp [mvpolyPolyDef_1186]⟩)
  exact hle hy

theorem mvpoly_poly_eq_lem_450 {ι : Type*} [Fintype ι] (β : ι → Fin (P.M + 1)) (y : ι → P.K)
    (hy : ∀ i, y i ∈ P.artin_galois_eq_lem_7100 (β i)) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : ι → MvPolynomial (Fin (P.M + 1)) ℤ, ∀ i, mvpolyPolyDef_1186 P (β i) (p i) = E * y i := by
  classical
  choose E hE p hp using fun i => mvpoly_poly_eq_lem_1782 P (β i) (hy i)
  refine ⟨∏ i, E i, Finset.prod_pos fun i _ => hE i,
    fun i => C ((∏ j ∈ Finset.univ.erase i, E j : ℕ) : ℤ) * p i, fun i => ?_⟩
  rw [matrix_linear_eq_of_mvpoly_poly_lem_84, mvpoly_poly_mem_lem_40, hp i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  push_cast
  ring

theorem ideal_prime_exists_lem_6 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b)) : P.ArtinGaloisRegularNs b q 0 :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using (P.artin_galois_eq_lem_7100 b).zero_mem⟩

theorem ideal_mem_of_prime_lem_14 {ι : Type*} [Fintype ι] (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b))
    (y : ι → P.K) (hy : ∀ i, P.ArtinGaloisRegularNs b q (y i)) :
    ∃ s : P.artin_galois_eq_lem_7100 b, s ∉ q.asIdeal ∧ ∀ i, (s : P.K) * y i ∈ P.artin_galois_eq_lem_7100 b := by
  classical
  choose s hs hsy using hy
  refine ⟨∏ i, s i, ?_, fun i => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, -, hi⟩
    exact hs i hi
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Subalgebra.coe_mul, mul_assoc]
    exact (P.artin_galois_eq_lem_7100 b).mul_mem (∏ j ∈ Finset.univ.erase i, s j).2 (hsy i)

theorem matrix_linear_prop_of_sum_lem_94 {A : Type*} [AddCommMonoid A] {T T' : ℕ} (h : T ≤ T') (F : ℕ → A)
    (hF : ∀ a, T ≤ a → F a = 0) : ∑ a : Fin T', F a = ∑ a : Fin T, F a := by
  rw [Fin.sum_univ_eq_sum_range F T', Fin.sum_univ_eq_sum_range F T]
  exact (Finset.sum_subset (Finset.range_mono h) fun a _ ha => hF a (by simpa using ha)).symm

theorem mvpoly_poly_exists_of_ideal_prime_lem_4 {m k N : ℕ} {f : Fin N → P.K} (hf : ∀ i, P.IsSumProdExistsPred2 m k (f i)) (b : Fin (P.M + 1))
    (q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b)) :
    ∃ s : P.artin_galois_eq_lem_7100 b, s ∉ q.asIdeal ∧ ∃ S : MvPolynomial (Fin (P.M + 1)) ℤ, mvpolyPolyDef_1186 P b S = s ∧
      ∃ (T : ℕ) (C : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ) (U : ℕ → Fin m → Fin P.n → P.K),
        (∀ T', T ≤ T' → ∀ i, mvpolyPolyDef_1186 P b S * (f i / P.x b ^ k) =
          ∑ a : Fin T', mvpolyPolyDef_1186 P b (C i a) * ∏ l, P.matrixDetDef_90 (U a l)) ∧
        ∀ a l i, U a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
          mvpolyPolyDef_1186 P b (S * P.g j ^ n) * U a l i = mvpolyPolyDef_1186 P b p ∧
          mvpolyPolyDef_1186 P b (S * P.g j ^ n) * (U a l i)⁻¹ = mvpolyPolyDef_1186 P b p' := by
  classical
  choose t c u hc hu heq using fun i => hf i b q
  have hu' : ∀ i a e i', u i a e i' ≠ 0 ∧ ∀ j, ∃ n : ℕ,
      P.ArtinGaloisRegularNs b q (mvpolyPolyDef_1186 P b (P.g j) ^ n * u i a e i') ∧
      P.ArtinGaloisRegularNs b q (mvpolyPolyDef_1186 P b (P.g j) ^ n * (u i a e i')⁻¹) := hu
  choose coeff_ne_zero_of_val_lem n hn₁ hn₂ using hu'
  let ι := Σ i, Fin (t i)
  let y : (Fin N × ι) ⊕ ((ι × Fin m × Fin P.n × Fin P.r) ⊕ (ι × Fin m × Fin P.n × Fin P.r)) → P.K :=
    Sum.elim (fun z => if z.2.1 = z.1 then c z.2.1 z.2.2 else 0)
      (Sum.elim (fun z => mvpolyPolyDef_1186 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          u z.1.1 z.1.2 z.2.1 z.2.2.1)
        (fun z => mvpolyPolyDef_1186 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          (u z.1.1 z.1.2 z.2.1 z.2.2.1)⁻¹))
  have hy : ∀ z, P.ArtinGaloisRegularNs b q (y z) := by
    rintro (⟨i, x⟩ | ⟨x, l, i', j⟩ | ⟨x, l, i', j⟩)
    · show P.ArtinGaloisRegularNs b q (if x.1 = i then c x.1 x.2 else 0)
      split_ifs
      exacts [hc x.1 x.2, ideal_prime_exists_lem_6 P b q]
    · exact hn₁ x.1 x.2 l i' j
    · exact hn₂ x.1 x.2 l i' j
  obtain ⟨s₀, hs₀, h_step_hyp_45522⟩ := ideal_mem_of_prime_lem_14 P b q y hy
  obtain ⟨E, hE, p, hp⟩ := mvpoly_poly_eq_lem_450 P (fun _ => b)
    (fun o => Option.elim o (s₀ : P.K) fun z => (s₀ : P.K) * y z)
    (by rintro (_ | z); exacts [s₀.2, h_step_hyp_45522 z])
  have hS : mvpolyPolyDef_1186 P b (p none) = (E : P.K) * s₀ := hp none
  have hpz : ∀ z, mvpolyPolyDef_1186 P b (p (some z)) = (E : P.K) * (s₀ * y z) := fun z => hp (some z)
  let e := Fintype.equivFin ι
  let MatrixLinearNs730 : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ := fun i a =>
    if h : a < Fintype.card ι then p (some (Sum.inl (i, e.symm ⟨a, h⟩))) else 0
  let sumDef_606 : ι → Fin m → Fin P.n → P.K := fun x => u x.1 x.2
  let CombinatoricsGraphNs1016 : ℕ → Fin m → Fin P.n → P.K := fun a =>
    if h : a < Fintype.card ι then sumDef_606 (e.symm ⟨a, h⟩) else fun _ _ => 1
  refine ⟨⟨_, matrix_linear_mem_of_mvpoly_poly_lem_100 P b (p none)⟩, ?_, p none, rfl, Fintype.card ι, MatrixLinearNs730, CombinatoricsGraphNs1016, ?_, ?_⟩
  · intro hmem
    have heq' : (⟨_, matrix_linear_mem_of_mvpoly_poly_lem_100 P b (p none)⟩ : P.artin_galois_eq_lem_7100 b) = (E : P.artin_galois_eq_lem_7100 b) * s₀ :=
      Subtype.ext (by show mvpolyPolyDef_1186 P b (p none) = _; rw [hS]; norm_cast)
    rw [heq'] at hmem
    rcases q.isPrime.mem_or_mem hmem with h | h
    · have h_step_hyp_57612 : IsUnit (E : P.artin_galois_eq_lem_7100 b) := by
        have h0 : IsUnit (E : ℚ) := (Nat.cast_ne_zero.2 hE.ne').isUnit
        simpa using h0.map (algebraMap ℚ (P.artin_galois_eq_lem_7100 b))
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h h_step_hyp_57612)
    · exact hs₀ h
  · intro T' hT' i
    have witt_subspace_eq_zero_lem_174 : ∀ a, Fintype.card ι ≤ a → mvpolyPolyDef_1186 P b (MatrixLinearNs730 i a) * ∏ l, P.matrixDetDef_90 (CombinatoricsGraphNs1016 a l) = 0 := by
      intro a ha
      simp [MatrixLinearNs730, not_lt.2 ha, mvpolyPolyDef_1186]
    rw [matrix_linear_prop_of_sum_lem_94 hT' (fun a => mvpolyPolyDef_1186 P b (MatrixLinearNs730 i a) * ∏ l, P.matrixDetDef_90 (CombinatoricsGraphNs1016 a l)) witt_subspace_eq_zero_lem_174]
    calc mvpolyPolyDef_1186 P b (p none) * (f i / P.x b ^ k)
        = (E : P.K) * s₀ * ∑ a, c i a * ∏ l, P.matrixDetDef_90 (u i a l) := by rw [hS, ← heq i]
      _ = ∑ x : ι, (E : P.K) * s₀ * ((if x.1 = i then c x.1 x.2 else 0) * ∏ l, P.matrixDetDef_90 (u x.1 x.2 l)) := by
          rw [← Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_eq_single i (fun i' hi' => by simp [hi'])]
          simp
      _ = ∑ a : Fin (Fintype.card ι), mvpolyPolyDef_1186 P b (MatrixLinearNs730 i a) * ∏ l, P.matrixDetDef_90 (CombinatoricsGraphNs1016 a l) := by
          refine Fintype.sum_equiv e _ _ fun x => ?_
          have hlt : ((e x : Fin (Fintype.card ι)) : ℕ) < Fintype.card ι := (e x).2
          have hx : e.symm ⟨(e x : ℕ), hlt⟩ = x := by simp
          have hC : MatrixLinearNs730 i (e x) = p (some (Sum.inl (i, x))) := by simp only [MatrixLinearNs730, dif_pos hlt, hx]
          have hU : CombinatoricsGraphNs1016 (e x) = sumDef_606 x := by simp only [CombinatoricsGraphNs1016, dif_pos hlt, hx]
          beta_reduce
          rw [hC, hU, hpz]
          simp only [y, sumDef_606, Sum.elim_inl]
          ring
  · intro a l i'
    by_cases h : a < Fintype.card ι
    · have hU : CombinatoricsGraphNs1016 a = sumDef_606 (e.symm ⟨a, h⟩) := by simp only [CombinatoricsGraphNs1016, dif_pos h]
      rw [hU]
      refine ⟨coeff_ne_zero_of_val_lem _ _ l i', fun j => ⟨n (e.symm ⟨a,    h⟩).1 (e.symm ⟨a, h⟩).2 l i' j,
        p (some (Sum.inr (Sum.inl (e.symm ⟨a, h⟩,          l, i', j)))),
        p (some (Sum.inr (Sum.inr (e.symm ⟨a, h⟩,          l, i', j)))), ?_, ?_⟩⟩
      · rw [hpz, matrix_linear_eq_of_mvpoly_poly_lem_84, matrix_linear_eq_of_mvpoly_poly_lem_366, hS]
        simp only [y, sumDef_606, Sum.elim_inr, Sum.elim_inl]
        ring
      · rw [hpz, matrix_linear_eq_of_mvpoly_poly_lem_84, matrix_linear_eq_of_mvpoly_poly_lem_366, hS]
        simp only [y, sumDef_606, Sum.elim_inr]
        ring
    · have hU : CombinatoricsGraphNs1016 a = fun _ _ => 1 := by simp only [CombinatoricsGraphNs1016, dif_neg h]
      rw [hU]
      exact ⟨one_ne_zero, fun j => ⟨0, p none   * P.g j ^ 0, p none * P.g j ^ 0, mul_one _,
        by rw [inv_one, mul_one]⟩⟩

end MatrixLinearNs736

open MatrixLinearNs736 in
theorem prime_exists_lem_56 : MatrixLinearNs736 := by
  classical
  intro P m k N f hf
  choose s hs S hS T C U matrix_linear_eq_lem_5150 hunit using fun b q => mvpoly_poly_exists_of_ideal_prime_lem_4 P hf b q
  have matrix_linear_le_lem_796 : ∀ b, ∃ c : PrimeSpectrum (P.artin_galois_eq_lem_7100 b) →₀ P.artin_galois_eq_lem_7100 b, (c.sum fun q a => a • s b q) = 1 := by
    intro b
    have htop : Ideal.span (Set.range (s b)) = ⊤ := by
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨M', hM, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
      exact hs b ⟨M', hM.isPrime⟩ (hle (Ideal.subset_span (Set.mem_range_self _)))
    have h1 : (1 : P.artin_galois_eq_lem_7100 b) ∈ Ideal.span (Set.range (s b)) := htop ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  choose c hc using matrix_linear_le_lem_796
  let ι := Σ b, (c b).support
  obtain ⟨E, hE, R, hR⟩ := mvpoly_poly_eq_lem_450 P (fun x : ι => x.1)
    (fun x => (c x.1 x.2 : P.K)) (fun x => (c x.1 x.2).2)
  let e := Fintype.equivFin ι
  refine ⟨{ convexMeasureDef_460 := Fintype.card ι
            sum_eq_lem_2612 := Finset.univ.sup fun x : ι => T x.1 x.2
            artin_galois_eq_lem_7100 := fun t => (e.symm t).1
            s := fun t => S (e.symm t).1 (e.symm t).2
            r := fun t => R (e.symm t)
            den := E
            den_pos := hE
            partition := ?_
            c := fun t i a => C (e.symm t).1 (e.symm t).2 i a
            u := fun t a => U (e.symm t).1 (e.symm t).2 a
            expand := ?_
            unit := ?_ }⟩
  · intro b
    rw [Finset.sum_filter, Fintype.sum_equiv e.symm _
      (fun x : ι => if x.1 = b then mvpolyPolyDef_1186 P b (R x * S x.1 x.2) else 0) (fun _ => rfl),
      Fintype.sum_sigma, Fintype.sum_eq_single b (fun b' hb' => by simp [hb'])]
    simp only [if_true]
    have h1 : ∑ q ∈ (c b).support, (c b q : P.K) * s b q = 1 := by
      have := congrArg (fun z : P.artin_galois_eq_lem_7100 b => (z : P.K)) (hc b)
      simpa [Finsupp.sum] using this
    calc ∑ q : (c b).support, mvpolyPolyDef_1186 P b (R ⟨b, q⟩ * S b q)
        = ∑ q : (c b).support, (E : P.K) * ((c b q : P.K) * s b q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have h_step_hyp_36754 : mvpolyPolyDef_1186 P b (R ⟨b, q⟩) = E * (c b q : P.K) := hR ⟨b, q⟩
          rw [matrix_linear_eq_of_mvpoly_poly_lem_84, h_step_hyp_36754, hS]
          ring
      _ = E := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort (c b).support (fun q => (c b q : P.K) * s b q), h1, mul_one]
  · intro t i
    exact matrix_linear_eq_lem_5150 _ _ _ (Finset.le_sup (f := fun x : ι => T x.1 x.2) (Finset.mem_univ (e.symm t))) i
  · intro t a l i
    exact hunit _ _ a l i

end Arithmetic2.V.WittSubspaceNs1084
