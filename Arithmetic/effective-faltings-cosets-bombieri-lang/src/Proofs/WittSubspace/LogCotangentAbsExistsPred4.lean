module
public import Proofs.AbelianHeights.LogCotangentDiscrLogAbs
public import Proofs.MatrixLinear.LogCotangentMatrixLinearMemPart3
public import Proofs.WittSubspace.LogCotangentFinPlaceIdeal
public import Proofs.MatrixLinear.CoreArithmeticNs62PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace WittSubspaceNs1076
open NumberField Height Module MvPolynomial Arithmetic2.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def IsAbsExistsPred4 (Φ : ω.SchemesCurvesNs168 o ξ) : List (Fin Φ.n) → K → List (Fin Φ.n × K)
  | [], _ => []
  | j :: w, g => (j, polynomialRingsDef_230 Φ w g) :: IsAbsExistsPred4 Φ w g

theorem witt_subspace_eq_lem_1270 (Φ : ω.SchemesCurvesNs168 o ξ) (w : List (Fin Φ.n)) (g : K) :
    (IsAbsExistsPred4 Φ w g).length = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [IsAbsExistsPred4, ih]

theorem log_ne_zero_lem_16 {F : Type} [Field F] (z : CoreArithmeticNs62 K F) {y : K} (h : z.val y ≠ 0) : y ∈ z.A := by
  by_contra hy
  exact h (by simp [CoreArithmeticNs62.val, hy])

theorem telescope (Φ : ω.SchemesCurvesNs168 o ξ) {F : Type} [Field F] (z : CoreArithmeticNs62 K F) (v : AbsoluteValue F ℝ)
    (w : List (Fin Φ.n)) (g : K)
    (hA : ∀ p ∈ IsAbsExistsPred4 Φ w g, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    (h0 : z.val (polynomialRingsDef_230 Φ w g) ≠ 0) :
    (∀ p ∈ IsAbsExistsPred4 Φ w g, Φ.D p.1 p.2 ≠ 0) ∧ z.val g ≠ 0 ∧
      -Real.log (v (z.val g)) = ((IsAbsExistsPred4 Φ w g).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum -
        Real.log (v (z.val (polynomialRingsDef_230 Φ w g))) := by
  induction w with
  | nil => exact ⟨by simp [IsAbsExistsPred4], h0, by simp [IsAbsExistsPred4]⟩
  | cons j w ih =>
    have hu := hA (j, polynomialRingsDef_230 Φ w g) List.mem_cons_self
    have h_step_hyp_36800 : z.val (Φ.D j (polynomialRingsDef_230 Φ w g)) ≠ 0 := h0
    have h_ne_zero_hyp_638 : Φ.D j (polynomialRingsDef_230 Φ w g) ≠ 0 := fun h => h_step_hyp_36800 (by rw [h, z.artin_galois_eq_zero_lem_6])
    have hu0 : polynomialRingsDef_230 Φ w g ≠ 0 := fun h => h_ne_zero_hyp_638 (by rw [h, map_zero])
    have hmul : z.val (Φ.D j (polynomialRingsDef_230 Φ w g) / polynomialRingsDef_230 Φ w g) * z.val (polynomialRingsDef_230 Φ w g) =
        z.val (Φ.D j (polynomialRingsDef_230 Φ w g)) := by
      rw [← z.artin_galois_mem_lem_24 hu.2.1 hu.1, div_mul_cancel₀ _ hu0]
    have hzu : z.val (polynomialRingsDef_230 Φ w g) ≠ 0 := fun h => h_step_hyp_36800 (by rw [← hmul, h, mul_zero])
    have hq : z.val (Φ.D j (polynomialRingsDef_230 Φ w g) / polynomialRingsDef_230 Φ w g) ≠ 0 := fun h => h_step_hyp_36800 (by rw [← hmul, h, zero_mul])
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun p hp => hA p (List.mem_cons_of_mem _ hp)) hzu
    refine ⟨fun p hp => ?_, ih2, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact h_ne_zero_hyp_638
      · exact ih1 p hp
    · rw [show IsAbsExistsPred4 Φ (j :: w) g = (j, polynomialRingsDef_230 Φ w g) :: IsAbsExistsPred4 Φ w g from rfl, List.map_cons, List.sum_cons, ih3,
        polynomial_rings_eq_lem_3002, ← hmul, map_mul, Real.log_mul (v.pos hq).ne' (v.pos hzu).ne']
      ring

theorem witt_subspace_eq_lem_3460 {α : Type} {p : α → Prop} (l : List α) (h : ∀ a ∈ l, p a) :
    ∃ L : List {a // p a}, L.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨L, hL⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨⟨a, h a List.mem_cons_self⟩ :: L, by simp [hL]⟩

theorem sum_mem_lem_1104 {α : Type} (L : List α) (f : α → ℝ) {N : ℕ} (hN : L.length ≤ N) :
    ∑ s ∈ Finset.range N, ((L[s]?).map f).getD 0 = (L.map f).sum := by
  induction L generalizing N with
  | nil => simp
  | cons a L ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.map_cons, List.sum_cons]
    rw [ih (by simpa using hN)]
    ring

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ} (hp : p.IsHomogeneous e) (c : K)
    (x : Fin (r + 1) → K) : aeval (fun l => c * x l) p = c ^ e * aeval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have IsPolyCoeffNatDegLePred6 := hp (mem_support_iff.mp hα)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at IsPolyCoeffNatDegLePred6
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem witt_subspace_eq_of_mvpoly_poly_lem_384 {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k) {e : ℕ} {i : ι'}
    (hσ : (σ i).IsHomogeneous e) {b : Fin (r + 1)} (hb : ξ b ≠ 0) :
    aeval ξ (σ i) = coreArithmeticDef_1896 ξ σ b i * ξ b ^ e := by
  have h : ξ = fun l => ξ b * (ξ l / ξ b) := funext fun l => by field_simp
  rw [coreArithmeticDef_1896, mul_comm]
  conv_lhs => rw [h]
  exact matrix_linear_eq_of_mvpoly_poly_lem_186 hσ _ _

theorem witt_subspace_prop_of_mvpoly_poly_lem_268 (Φ : ω.SchemesCurvesNs168 o ξ) {ι' : Type} [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e) {F : Type} [Field F] (z : CoreArithmeticNs62 K F) (v : AbsoluteValue F ℝ)
    (b : Fin (r + 1)) (hb : ∀ l, v (z.val (ξ l)) ≤ v (z.val (ξ b))) (polynomial_rings_eq_lem_496 : z.val (ξ b) ≠ 0)
    (y : ι' × List (Fin Φ.n)) (hcf : coreArithmeticDef_1896 ξ σ b y.1 ∈ z.A)
    (hA : ∀ p ∈ IsAbsExistsPred4 Φ y.2 (coreArithmeticDef_1896 ξ σ b y.1), p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    {κ : ℝ} (hy : 1 ≤ κ * v (z.val (polynomialRingsDef_230 Φ y.2 (coreArithmeticDef_1896 ξ σ b y.1)))) :
    Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ((IsAbsExistsPred4 Φ y.2 (coreArithmeticDef_1896 ξ σ b y.1)).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum +
        Real.log κ := by
  have h_mvpoly_poly_mem_hyp_4 : ξ b ∈ z.A := log_ne_zero_lem_16 z polynomial_rings_eq_lem_496
  have h_mem_hyp_2296 : ξ b ≠ 0 := fun h => polynomial_rings_eq_lem_496 (by rw [h, z.artin_galois_eq_zero_lem_6])
  have hw0 : z.val (polynomialRingsDef_230 Φ y.2 (coreArithmeticDef_1896 ξ σ b y.1)) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hy
    linarith
  obtain ⟨-, hg0, h_finrank_sum_mem_hyp⟩ := telescope Φ z v y.2 _ hA hw0
  have h_lt_hyp_888 := v.pos hw0
  have hκ : 0 < κ := by
    by_contra h
    push_neg at h
    nlinarith
  have h_log_le_hyp_642 : -Real.log (v (z.val (polynomialRingsDef_230 Φ y.2 (coreArithmeticDef_1896 ξ σ b y.1)))) ≤ Real.log κ := by
    have := Real.log_le_log (by norm_num) hy
    rw [Real.log_one, Real.log_mul hκ.ne' h_lt_hyp_888.ne'] at this
    linarith
  have h_norm_lt_hyp_42 : 0 < v (z.val (ξ b)) := v.pos polynomial_rings_eq_lem_496
  have hsup : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
    le_antisymm (ciSup_le hb) (le_ciSup (f := fun l => v (z.val (ξ l))) (Set.finite_range _).bddAbove b)
  have h_eq_hyp_322 : z.val (aeval ξ (σ y.1)) = z.val (coreArithmeticDef_1896 ξ σ b y.1) * z.val (ξ b) ^ e := by
    rw [witt_subspace_eq_of_mvpoly_poly_lem_384 σ (hσ y.1) h_mem_hyp_2296, z.artin_galois_mem_lem_24 hcf (pow_mem h_mvpoly_poly_mem_hyp_4 e), z.artin_galois_eq_zero_lem_8 h_mvpoly_poly_mem_hyp_4]
  have h_lt_hyp_1024 : 0 < v (z.val (coreArithmeticDef_1896 ξ σ b y.1)) := v.pos hg0
  have h_lt_hyp_114 : 0 < v (z.val (coreArithmeticDef_1896 ξ σ b y.1)) * v (z.val (ξ b)) ^ e := mul_pos h_lt_hyp_1024 (pow_pos h_norm_lt_hyp_42 e)
  have hle : v (z.val (coreArithmeticDef_1896 ξ σ b y.1)) * v (z.val (ξ b)) ^ e ≤ ⨆ i, v (z.val (aeval ξ (σ i))) := by
    rw [← map_pow, ← map_mul, ← h_eq_hyp_322]
    exact le_ciSup (f := fun i => v (z.val (aeval ξ (σ i)))) (Set.finite_range _).bddAbove y.1
  have hc0 := h_lt_hyp_1024.ne'
  have h_step_hyp_61424 := (pow_pos h_norm_lt_hyp_42 e).ne'
  rw [hsup]
  calc Real.log (v (z.val (ξ b)) ^ e / ⨆ i, v (z.val (aeval ξ (σ i))))
      ≤ Real.log (v (z.val (ξ b)) ^ e / (v (z.val (coreArithmeticDef_1896 ξ σ b y.1)) * v (z.val (ξ b)) ^ e)) :=
        Real.log_le_log (div_pos (pow_pos h_norm_lt_hyp_42 e) (lt_of_lt_of_le h_lt_hyp_114 hle))
          (div_le_div_of_nonneg_left (pow_pos h_norm_lt_hyp_42 e).le h_lt_hyp_114 hle)
    _ = -Real.log (v (z.val (coreArithmeticDef_1896 ξ σ b y.1))) := by
        rw [show v (z.val (ξ b)) ^ e / (v (z.val (coreArithmeticDef_1896 ξ σ b y.1)) * v (z.val (ξ b)) ^ e) =
          (v (z.val (coreArithmeticDef_1896 ξ σ b y.1)))⁻¹ by field_simp, Real.log_inv]
    _ ≤ _ := by rw [h_finrank_sum_mem_hyp]; linarith

end WittSubspaceNs1076

open NumberField Module MvPolynomial Arithmetic2.V

theorem witt_subspace_eq_lem_692 : WittSubspaceNs1076 := by
  intro h_le_hyp_1704 k _ _ r ι ρ hρ ω K _ _ o ξ Φ ι' _ σ e hσ hNO
  classical
  haveI : Fintype ι' := Fintype.ofFinite ι'
  have hrel := fun b (hb : ξ b ≠ 0) => WittSubspaceNs1076.mvpoly_poly_sum_exists_lem_16 Φ σ hNO b hb
  choose Y 𝒢 cs M hY using hrel
  let IsMvpolyPolyLePred38 : Fin (r + 1) → Finset (ι' × List (Fin Φ.n)) := fun b => if hb : ξ b ≠ 0 then Y b hb else ∅
  let h_step_hyp_21164 : Fin (r + 1) → Finset K := fun b => if hb : ξ b ≠ 0 then 𝒢 b hb else ∅
  let h_step_hyp_38360 : Fin (r + 1) → Finset k := fun b => if hb : ξ b ≠ 0 then cs b hb else ∅
  let MatrixLinearNs2340 : Fin (r + 1) → ℕ := fun b => if hb : ξ b ≠ 0 then M b hb else 0
  let h_step_hyp_11384 : Finset (Fin (r + 1) × (ι' × List (Fin Φ.n))) :=
    Finset.univ.biUnion fun b => (IsMvpolyPolyLePred38 b).image fun y => (b, y)
  let N : ℕ := ∑ p ∈ h_step_hyp_11384, p.2.2.length
  let h_step_hyp_42492 : Finset (Fin Φ.n × K) :=
    h_step_hyp_11384.biUnion fun p => (WittSubspaceNs1076.IsAbsExistsPred4 Φ p.2.2 (WittSubspaceNs1076.coreArithmeticDef_1896 ξ σ p.1 p.2.1)).toFinset
  let S' : Finset (Fin Φ.n × K) := h_step_hyp_42492.filter fun p => Φ.D p.1 p.2 ≠ 0
  let h_step_hyp_57302 : Finset k := insert 1 (Finset.univ.biUnion h_step_hyp_38360)
  obtain ⟨R, h_step_hyp_41816, hR, h_step_hyp_45830, hcons⟩ := WittSubspaceNs1076.inf_place_fin_place_exists_lem h_step_hyp_57302
  let h_step_hyp_62826 : ℕ := 1 + ∑ b, MatrixLinearNs2340 b
  let h_step_hyp_54960 : Finset K := Finset.univ.biUnion h_step_hyp_21164 ∪ Finset.univ.image ξ ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun l => ξ l / ξ b) ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun i => WittSubspaceNs1076.coreArithmeticDef_1896 ξ σ b i) ∪
    h_step_hyp_42492.biUnion fun p => {p.2, Φ.D p.1 p.2 / p.2, Φ.D p.1 p.2}
  have h_step_hyp_47216 := h_le_hyp_1704 k r ι ρ hρ ω K o ξ Φ {p // p ∈ S'} (fun β => β.1.2) (fun β => β.1.1)
    fun β => (Finset.mem_filter.1 β.2).2
  have hsum := PolynomialRingsNs1216.ConvexMeasurePermNs.core_arithmetic_prop_lem_8 (P := fun _ => _) (Finset.range N) fun _ _ => h_step_hyp_47216
  refine ⟨N, hsum.mono h_step_hyp_54960 0 fun d => ⟨d * (Real.log (h_step_hyp_62826 * h_step_hyp_41816) + Real.log R), ?_⟩⟩
  intro F _ _ hd z hz hk t ⟨T, ht⟩
  have h_step_hyp_56860 : ∀ b (hb : ξ b ≠ 0), ∀ g ∈ 𝒢 b hb, g ∈ z.A := fun b hb g hg =>
    hz g (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by rw [show h_step_hyp_21164 b = 𝒢 b hb from dif_pos hb]; exact hg⟩)))))
  have h_mem_hyp_1996 : ∀ b l, ξ l / ξ b ∈ z.A := fun b l =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Finset.mem_image_of_mem (fun l => ξ l / ξ b) (Finset.mem_univ l)⟩))))
  have h_mem_hyp_738 : ∀ b i, WittSubspaceNs1076.coreArithmeticDef_1896 ξ σ b i ∈ z.A := fun b i =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _,
      Finset.mem_image_of_mem (fun i => WittSubspaceNs1076.coreArithmeticDef_1896 ξ σ b i) (Finset.mem_univ i)⟩)))
  have h_mem_hyp_4108 : ∀ p ∈ h_step_hyp_42492, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A := fun p hp =>
    ⟨hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩))⟩
  have h_step_hyp_8140 : ∀ b (hb : ξ b ≠ 0), ∀ y ∈ Y b hb, (b, y) ∈ h_step_hyp_11384 := fun b hb y hy =>
    Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
      rw [show IsMvpolyPolyLePred38 b = Y b hb from dif_pos hb]; exact Finset.mem_image_of_mem _ hy⟩
  have h_mem_hyp_1000 : ∀ q ∈ h_step_hyp_11384, ∀ p ∈ WittSubspaceNs1076.IsAbsExistsPred4 Φ q.2.2 (WittSubspaceNs1076.coreArithmeticDef_1896 ξ σ q.1 q.2.1),
      p ∈ h_step_hyp_42492 := fun q hq p hp => Finset.mem_biUnion.2 ⟨q, hq, List.mem_toFinset.2 hp⟩
  let φ : k →+* F :=
    { toFun := fun c => z.val (algebraMap k K c)
      map_one' := by rw [map_one, z.tensor_liouville_eq_zero_lem_2]
      map_mul' := fun a b => by rw [map_mul, z.artin_galois_mem_lem_24 (hk a) (hk b)]
      map_zero' := by rw [map_zero, z.artin_galois_eq_zero_lem_6]
      map_add' := fun a b => by rw [map_add, z.artin_galois_mem_lem_22 (hk a) (hk b)] }
  have key : ∀ (f : F → ℝ) (v : AbsoluteValue F ℝ), (∀ x, f x = v x) → ∀ μ : ℝ, 1 ≤ μ →
      (∀ c ∈ h_step_hyp_57302, f (z.val (algebraMap k K c)) ≤ μ) →
      ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
        Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (h_step_hyp_62826 * μ) ∧
        (IsNonarchimedean v → Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log μ) := by
    intro f v hf μ hμ hc
    obtain rfl : f = ⇑v := funext hf
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have matrix_linear_le_lem_796 : v (z.val (ξ o)) = 1 := by rw [Φ.mvpolyPolyCardDef_18.2.1, z.tensor_liouville_eq_zero_lem_2, map_one]
    have polynomial_rings_eq_lem_496 : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [matrix_linear_le_lem_796, h, map_zero] at this
      linarith
    have h_mvpoly_poly_mem_hyp_4 := WittSubspaceNs1076.log_ne_zero_lem_16 z polynomial_rings_eq_lem_496
    have h_mem_hyp_2296 : ξ b ≠ 0 := fun h => polynomial_rings_eq_lem_496 (by rw [h, z.artin_galois_eq_zero_lem_6])
    have hX := v.pos polynomial_rings_eq_lem_496
    have h_eq_hyp_4880 : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
      have h := z.artin_galois_mem_lem_24 (h_mem_hyp_1996 b l) h_mvpoly_poly_mem_hyp_4
      rw [div_mul_cancel₀ _ h_mem_hyp_2296] at h
      have := hbmax l (Finset.mem_univ _)
      rw [h, map_mul] at this
      nlinarith
    have hcs : ∀ c ∈ cs b h_mem_hyp_2296, v (z.val (algebraMap k K c)) ≤ μ := fun c hc' =>
      hc c (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
        rw [show h_step_hyp_38360 b = cs b h_mem_hyp_2296 from dif_pos h_mem_hyp_2296]; exact hc'⟩))
    obtain ⟨y, h_eq_hyp_3080, hy1, hy2⟩ := hY b h_mem_hyp_2296 F z (h_step_hyp_56860 b h_mem_hyp_2296) hk v μ hμ hcs h_eq_hyp_4880
    have hq := h_step_hyp_8140 b h_mem_hyp_2296 y h_eq_hyp_3080
    have h_step_hyp_49166 := fun p hp => h_mem_hyp_4108 p (h_mem_hyp_1000 (b, y) hq p hp)
    have h_step_hyp_1484 : z.val (WittSubspaceNs1076.polynomialRingsDef_230 Φ y.2 (WittSubspaceNs1076.coreArithmeticDef_1896 ξ σ b y.1)) ≠ 0 := fun h => by
      rw [h, map_zero, mul_zero] at hy1
      linarith
    obtain ⟨hD, -, -⟩ := WittSubspaceNs1076.telescope Φ z v y.2 _ h_step_hyp_49166 h_step_hyp_1484
    have h_mem_hyp_3954 : ∀ p ∈ WittSubspaceNs1076.IsAbsExistsPred4 Φ y.2 (WittSubspaceNs1076.coreArithmeticDef_1896 ξ σ b y.1), p ∈ S' := fun p hp =>
      Finset.mem_filter.2 ⟨h_mem_hyp_1000 (b, y) hq p hp, hD p hp⟩
    obtain ⟨L, hL⟩ := WittSubspaceNs1076.witt_subspace_eq_lem_3460 _ h_mem_hyp_3954
    have h_eq_hyp_1612 : (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum =
        ((WittSubspaceNs1076.IsAbsExistsPred4 Φ y.2 (WittSubspaceNs1076.coreArithmeticDef_1896 ξ σ b y.1)).map
          fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum := by
      rw [← hL, List.map_map]
      rfl
    refine ⟨L, ?_, ?_, ?_⟩
    · rw [← List.length_map (f := Subtype.val), hL, WittSubspaceNs1076.witt_subspace_eq_lem_1270]
      exact Finset.single_le_sum (f := fun p : Fin (r + 1) × (ι' × List (Fin Φ.n)) => p.2.2.length)
        (fun _ _ => Nat.zero_le _) hq
    · rw [h_eq_hyp_1612]
      have h_step_hyp_39898 : (M b h_mem_hyp_2296 : ℝ) ≤ h_step_hyp_62826 := by
        have h1 := Finset.single_le_sum (f := MatrixLinearNs2340) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        rw [show MatrixLinearNs2340 b = M b h_mem_hyp_2296 from dif_pos h_mem_hyp_2296] at h1
        have : M b h_mem_hyp_2296 ≤ h_step_hyp_62826 := by show M b h_mem_hyp_2296 ≤ 1 + ∑ b, MatrixLinearNs2340 b; omega
        exact_mod_cast this
      have hpos : 0 < (M b h_mem_hyp_2296 : ℝ) * μ := by
        by_contra h
        push_neg at h
        nlinarith [v.pos h_step_hyp_1484]
      have := WittSubspaceNs1076.witt_subspace_prop_of_mvpoly_poly_lem_268 Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) polynomial_rings_eq_lem_496 y (h_mem_hyp_738 b y.1)
        h_step_hyp_49166 hy1
      have diff_on_diff_exists_lem_8 : Real.log ((M b h_mem_hyp_2296 : ℝ) * μ) ≤ Real.log ((h_step_hyp_62826 : ℝ) * μ) :=
        Real.log_le_log hpos (mul_le_mul_of_nonneg_right h_step_hyp_39898 (by linarith))
      linarith
    · intro hnon
      rw [h_eq_hyp_1612]
      exact WittSubspaceNs1076.witt_subspace_prop_of_mvpoly_poly_lem_268 Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) polynomial_rings_eq_lem_496 y (h_mem_hyp_738 b y.1)
        h_step_hyp_49166 (hy2 hnon)
  have hinf : ∀ v : InfinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (h_step_hyp_62826 * h_step_hyp_41816) := fun v =>
    let ⟨L, hL, h1, _⟩ := key v v.1 (fun _ => rfl) h_step_hyp_41816 h_step_hyp_45830 fun c hc => (hcons F φ).2 v c hc
    ⟨L, hL, h1⟩
  have hfin : ∀ w : FinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum - Real.log (w (R : F)) := by
    intro w
    have h_lt_hyp_346 : 0 < w (R : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
    have hR1 : w (R : F) ≤ 1 := by
      have := (hcons F φ).1 w 1 (Finset.mem_insert_self _ _)
      rwa [map_one, map_one, one_mul] at this
    obtain ⟨L, hL, -, h2⟩ := key w w.1 (fun _ => rfl) (1 / w (R : F)) (by rw [le_div_iff₀ h_lt_hyp_346]; linarith)
      (fun c hc => by rw [le_div_iff₀ h_lt_hyp_346]; exact (hcons F φ).1 w c hc)
    refine ⟨L, hL, ?_⟩
    have := h2 fun x y => w.add_le x y
    rwa [one_div, Real.log_inv, ← sub_eq_add_neg] at this
  choose MatrixLinearNs2444 h_le_hyp_5712 using hinf
  choose MatrixLinearNs380 h_ne_zero_hyp_1758 using hfin
  let combinatoricsGraphDef_306 : Option {p // p ∈ S'} → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.1 β.1.2 / β.1.2)
  let sumDef_606 : Option {p // p ∈ S'} → Unit → F := fun β _ => β.elim 1 fun β => z.val β.1.2
  let a : ℕ → InfinitePlace F → Option {p // p ∈ S'} := fun s v => (MatrixLinearNs2444 v)[s]?
  let matrix_det_ne_zero_of_lin_indep_lem_4 : ℕ → FinitePlace F → Option {p // p ∈ S'} := fun s w => if w ∈ T then (MatrixLinearNs380 w)[s]? else none
  let fs : ℕ → ℝ := fun s => Arithmetic2.V.infPlaceFinPlaceDef_4 combinatoricsGraphDef_306 sumDef_606 (a s) (matrix_det_ne_zero_of_lin_indep_lem_4 s)
  refine ⟨∑ s ∈ Finset.range N, fs s, ⟨fs, fun s _ => ⟨a s, matrix_det_ne_zero_of_lin_indep_lem_4 s, rfl⟩, le_rfl⟩, ?_⟩
  have hs : ∀ s, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((MatrixLinearNs2444 v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 +
      ∑ w ∈ T, ((((MatrixLinearNs380 w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
        (((MatrixLinearNs380 w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) ≤ fs s := by
    intro s
    simp only [fs, Arithmetic2.V.infPlaceFinPlaceDef_4]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) ?_
    · congr 1
      cases h : (MatrixLinearNs2444 v)[s]? <;> simp [a, combinatoricsGraphDef_306, h]
    · rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · refine Finset.sum_le_sum fun w hw => ?_
        have h_step_hyp_59480 := Real.log_natCast_nonneg (Ideal.absNorm w.maximalIdeal.asIdeal)
        cases h : (MatrixLinearNs380 w)[s]? with
        | none => simp [matrix_det_ne_zero_of_lin_indep_lem_4, hw, h, combinatoricsGraphDef_306, sumDef_606]
        | some β =>
          simp only [matrix_det_ne_zero_of_lin_indep_lem_4, if_pos hw, h, combinatoricsGraphDef_306, sumDef_606, Option.map_some, Option.getD_some, Option.elim_some]
          split_ifs <;> linarith
      · refine Function.support_subset_iff'.2 fun w hT => ?_
        simp only [matrix_det_ne_zero_of_lin_indep_lem_4, if_neg (show w ∉ T from hT)]
        simp only [combinatoricsGraphDef_306, sumDef_606, Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const,
          if_false, sub_zero]
  have e1 : ∑ s ∈ Finset.range N, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((MatrixLinearNs2444 v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 =
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((MatrixLinearNs2444 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, WittSubspaceNs1076.sum_mem_lem_1104 _ _ (h_le_hyp_5712 v).1]
  have e2 : ∑ s ∈ Finset.range N, ∑ w ∈ T,
        ((((MatrixLinearNs380 w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
          (((MatrixLinearNs380 w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) =
      ∑ w ∈ T, (((MatrixLinearNs380 w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (MatrixLinearNs380 w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_sub_distrib, WittSubspaceNs1076.sum_mem_lem_1104 _ _ (h_ne_zero_hyp_1758 w).1,
      WittSubspaceNs1076.sum_mem_lem_1104 _ _ (h_ne_zero_hyp_1758 w).1]
    simp
  have h_sum_hyp_214 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((MatrixLinearNs2444 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum +
      ∑ w ∈ T, (((MatrixLinearNs380 w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (MatrixLinearNs380 w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ ∑ s ∈ Finset.range N, fs s := by
    rw [← e1, ← e2, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => hs s
  have h_step_hyp_6248 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((MatrixLinearNs2444 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + d * Real.log (h_step_hyp_62826 * h_step_hyp_41816) := by
    rw [← h_step_hyp_6248, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h_le_hyp_5712 v).2 (Nat.cast_nonneg _)
  have hF : ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      ∑ w ∈ T, (((MatrixLinearNs380 w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (MatrixLinearNs380 w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) +
      ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := (h_ne_zero_hyp_1758 w).2
    have h2 : ((MatrixLinearNs380 w).length : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (h_ne_zero_hyp_1758 w).1) (Real.log_natCast_nonneg _)
    linarith
  have h_supp_coeff_le_hyp := WittSubspaceNs1076.finrank_log_le_of_fin_place_lem_4 hR T
  rw [hd] at h_supp_coeff_le_hyp
  have hc0 : 0 ≤ Real.log (h_step_hyp_62826 * h_step_hyp_41816) + Real.log R := by
    have h1 : (1 : ℝ) ≤ h_step_hyp_62826 := by exact_mod_cast (show 1 ≤ h_step_hyp_62826 by omega)
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 h_step_hyp_45830)
    linarith [Real.log_natCast_nonneg R]
  have val_fld_5668 := PolynomialRingsNs1216.discr_log_abs_le_lem_26 F
  have hlast : (d : ℝ) * (Real.log (h_step_hyp_62826 * h_step_hyp_41816) + Real.log R) ≤
      d * (Real.log (h_step_hyp_62826 * h_step_hyp_41816) + Real.log R) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg d) hc0) val_fld_5668
  rw [ht]
  nlinarith [hI, hF, h_sum_hyp_214, h_supp_coeff_le_hyp, hlast]

end Corollaries.LogCotangent
