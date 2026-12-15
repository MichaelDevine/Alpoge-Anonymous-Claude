module
public import Proofs.SchemesCurves.CompleteVarietiesLogStruct14
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.SchemesCurvesValuesNs2
open AlgebraicGeometry NumberField TopologicalSpace Arithmetic2.V.SchemeSetting Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

private theorem abs_eq_lem_1068 (x : V.X) : IsUnitAt x (1 : V.K) :=
  ⟨one_ne_zero, ⟨1, map_one _⟩, by rw [inv_one]; exact ⟨1, map_one _⟩⟩

private theorem abs_eq_lem_1180 {x : V.X} {u : V.K} (hu : IsUnitAt x u) : ∀ m : ℕ, IsUnitAt x (u ^ m)
  | 0 => by rw [pow_zero]; exact abs_eq_lem_1068 x
  | m + 1 => by rw [pow_succ]; exact (abs_eq_lem_1180 hu m).mul hu

private theorem prod_mem_of_abs_lem {x : V.X} {u : V.K} (hu : IsUnitAt x u) : ∀ m : ℤ, IsUnitAt x (u ^ m)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast]; exact abs_eq_lem_1180 hu m
  | .negSucc m => by rw [zpow_negSucc]; exact (abs_eq_lem_1180 hu (m + 1)).core_arithmetic_eq_lem_90

private theorem prod_mem_lem_262 {x : V.X} {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, IsUnitAt x (u a)) :
    IsUnitAt x (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact abs_eq_lem_1068 x
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

section Values
variable {F : Type} [Field F] [Algebra k F] (P : V.CoreArithmeticNs62 F)

private theorem schemes_curves_eq_lem_3934 : P.value_2 1 = 1 := by
  rw [← map_one (algebraMap k V.K), CoreArithmeticNs62.polynomial_rings_eq_zero_lem_12, map_one]

private theorem core_arithmetic_eq_lem_20810 {u : V.K} (hu : IsUnitAt P.pt u) :
    ∀ m : ℕ, P.value_2 (u ^ m) = P.value_2 u ^ m
  | 0 => by rw [pow_zero, pow_zero, schemes_curves_eq_lem_3934]
  | m + 1 => by
    rw [pow_succ, pow_succ, P.core_arithmetic_ne_zero_lem_250 (abs_eq_lem_1180 hu m).2.1 hu.2.1, core_arithmetic_eq_lem_20810 hu m]

private theorem prod_mem_of_abs_lem_2 {u : V.K} (hu : IsUnitAt P.pt u) :
    ∀ m : ℤ, P.value_2 (u ^ m) = P.value_2 u ^ m
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, core_arithmetic_eq_lem_20810 P hu]
  | .negSucc m => by
    rw [zpow_negSucc, zpow_negSucc, P.schemes_curves_mem_lem_108 (abs_eq_lem_1180 hu (m + 1)), core_arithmetic_eq_lem_20810 P hu]

private theorem prod_mem_lem_72 {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, IsUnitAt P.pt (u a)) :
    P.value_2 (∏ a ∈ s, u a) = ∏ a ∈ s, P.value_2 (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, schemes_curves_eq_lem_3934]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, IsUnitAt P.pt (u b) := fun b hb => hu b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.core_arithmetic_ne_zero_lem_250 (hu a (Finset.mem_insert_self a s)).2.1 (prod_mem_lem_262 s u hs).2.1, ih hs]

private theorem mvpoly_poly_supp_exists_lem_4 {σ : Type} (τ : σ → V.K) (hτ : ∀ j, PolynomialRingsNs314 P.pt (τ j))
    (H : MvPolynomial σ ℤ) :
    PolynomialRingsNs314 P.pt (MvPolynomial.aeval τ H) ∧
      P.value_2 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value_2 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C m =>
    have hm : MvPolynomial.aeval τ (MvPolynomial.C m) = algebraMap k V.K (m : k) := by simp
    rw [hm]
    refine ⟨schemes_curves_eq_lem_3922 _ _, ?_⟩
    rw [CoreArithmeticNs62.polynomial_rings_eq_zero_lem_12]
    simp
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨(localRing P.pt).add_mem hp.1 hq.1, by rw [P.schemes_curves_eq_lem_556 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨(localRing P.pt).mul_mem hp.1 (hτ j), by rw [P.core_arithmetic_ne_zero_lem_250 hp.1 (hτ j), hp.2]; rfl⟩

end Values

section Norms
variable (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

private theorem witt_subspace_le_lem_1100 {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (fun h => hx (((hL F).1 w x x).2.2.2.1.1 h.symm))

private theorem log_eq_lem_160 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w.norm (x * y)) = Real.log (w.norm x) + Real.log (w.norm y) := by
  rw [((hL F).1 w x y).1, Real.log_mul (witt_subspace_le_lem_1100 hL w hx).ne' (witt_subspace_le_lem_1100 hL w hy).ne']

private theorem log_eq_zero_lem_12 : Real.log (w.norm 1) = 0 := by
  have h := log_eq_lem_160 hL w (one_ne_zero (α := F)) one_ne_zero
  rw [mul_one] at h
  linarith

private theorem log_abs_eq_lem_10 {x : F} (hx : x ≠ 0) :
    ∀ m : ℕ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | 0 => by rw [pow_zero, log_eq_zero_lem_12 hL w]; simp
  | m + 1 => by
    rw [pow_succ, log_eq_lem_160 hL w (pow_ne_zero m hx) hx, log_abs_eq_lem_10 hx m]
    push_cast
    ring

private theorem log_prod_mem_of_abs_lem {x : F} (hx : x ≠ 0) :
    ∀ m : ℤ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, log_abs_eq_lem_10 hL w hx]; simp
  | .negSucc m => by
    rw [zpow_negSucc, ((hL F).1 w (x ^ (m + 1)) 1).2.1, Real.log_inv, log_abs_eq_lem_10 hL w hx,
      Int.cast_negSucc]
    push_cast
    ring

private theorem log_sum_prod_mem_lem_6 {ι : Type} (s : Finset ι) (x : ι → F) (hx : ∀ a ∈ s, x a ≠ 0) :
    Real.log (w.norm (∏ a ∈ s, x a)) = ∑ a ∈ s, Real.log (w.norm (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, log_eq_zero_lem_12 hL w]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, x b ≠ 0 := fun b hb => hx b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      log_eq_lem_160 hL w (hx a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 hs), ih hs]

private theorem log_le_lem_1180 (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hL F).2.1 w N 1).1

private theorem log_eq_lem_176 (N N' : ℕ+) :
    Real.log (w.bound (N * N')) = Real.log (w.bound N) + Real.log (w.bound N') := by
  have h1 := ((hL F).2.1 w N N').1
  have h2 := ((hL F).2.1 w N' N).1
  rw [((hL F).2.1 w N N').2.1, Real.log_mul (by linarith) (by linarith)]

private theorem log_eq_zero_lem_20 : Real.log (w.bound 1) = 0 := by
  have h := log_eq_lem_176 hL w 1 1
  rw [mul_one] at h
  linarith

private theorem log_eq_lem_230 (N : ℕ+) :
    ∀ m : ℕ, Real.log (w.bound (N ^ m)) = m * Real.log (w.bound N)
  | 0 => by rw [pow_zero, log_eq_zero_lem_20 hL w]; simp
  | m + 1 => by
    rw [pow_succ, log_eq_lem_176 hL w, log_eq_lem_230 N m]
    push_cast
    ring

private theorem log_sum_prod_mem_lem_2 {ι : Type} (s : Finset ι) (N : ι → ℕ+) :
    Real.log (w.bound (∏ a ∈ s, N a)) = ∑ a ∈ s, Real.log (w.bound (N a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, log_eq_zero_lem_20 hL w]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, log_eq_lem_176 hL w, ih]

end Norms

private theorem mvpoly_poly_abs_eq_lem_76 (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ := fun H m =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have hsupp : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ m ∈ H.support, ∀ i, m i ≤ e :=
    fun H hH m hm i => (MvPolynomial.monomial_le_degreeOf i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ m, (H.coeff m).natAbs ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hH.2
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      simp
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩ m _
    have h1 := hcoeff H hH (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have h2 : |φ H m| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1
    exact abs_le.1 h2
  · intro H hH H' h_lt_hyp_1960 h
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun h (fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simpa [φ] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H hH m h' i) (not_le.2 hi)),
        MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H' h_lt_hyp_1960 m h' i) (not_le.2 hi))]

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 [NumberField k] {n : ℕ} {τ : Fin n → V.K}
    (hτ : AlgebraicIndependent ℚ τ)
    {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : MvPolynomial.aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := hτ (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem core_arithmetic_exists_lem_534 [NumberField k] {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (hP : ∀ i, P.pt ∈ (𝒜.U i).1) (w : Place F) :
    ∃ i, 𝒜.IsCoprimeLePred18 P w i := by
  let M : Fin (q + 1) → ℝ := fun i => Finset.univ.fold max 1 fun j => w.norm (P.value_2 (𝒜.t i j))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ M Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB supp_coeff_le_of_mvpoly_poly_lem_80 j => ?_⟩
  have h1 : M i' ≤ B := (Finset.fold_max_le B).2 ⟨hB, fun j _ => supp_coeff_le_of_mvpoly_poly_lem_80 j⟩
  exact ((Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)).trans
    ((hi i' (Finset.mem_univ _)).trans h1)

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem prod_mem_lem_248 {ι : Type} [Fintype ι] (D : ι → V.SchemesCurvesNs8) (n : ι → ℤ)
    (f : V.K) (hreg : ∀ x, PolynomialRingsNs314 x (f * ∏ a, (D a).eqn x ^ n a)) (U : V.X.affineOpens)
    (h : ι → V.K)
    (hh : ∀ a, (D a).IsSchemesCurvesMemPred18 U (h a)) : ∀ x ∈ U.1, PolynomialRingsNs314 x (f * ∏ a, h a ^ n a) := by
  intro x hx
  have hsplit : f * ∏ a, h a ^ n a =
      (f * ∏ a, (D a).eqn x ^ n a) * ∏ a, (h a / (D a).eqn x) ^ n a := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← mul_zpow]
    congr 1
    field_simp [(D a).schemes_curves_ne_zero_lem_142 x]
  rw [hsplit]
  exact (localRing x).mul_mem (hreg x)
    (prod_mem_lem_262 _ _ fun a _ => prod_mem_of_abs_lem (hh a x hx) (n a)).2.1

private theorem polynomial_rings_ne_lem_18 [NumberField k] (hU : SchemesCurvesNs120) {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s)
    (coeff_ne_zero_of_val_lem : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (e : ℕ) {ι : Type} [Finite ι] (D : ι → V.SchemesCurvesNs8) (f : V.K)
    (hf : f ≠ 0) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, (∀ i, x ∈ (𝒜.U i).1) ∧ IsUnitAt x f ∧
      (∀ a, x ∉ (D a).supp_eventually_lem) ∧ ∀ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 → Bounded2 e H →
        IsUnitAt x (MvPolynomial.aeval 𝒜.τ H) := by
  obtain ⟨h1, h2, h3⟩ := hU k V
  let Φ : Set V.K := insert f ((fun H => MvPolynomial.aeval 𝒜.τ H) '' {H | H ≠ 0 ∧ Bounded2 e H})
  have hΦ : Φ.Finite := (((mvpoly_poly_abs_eq_lem_76 e (Fin V.dim)).subset fun H hH => hH.2).image _).insert f
  have h0 : (0 : V.K) ∉ Φ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hf h.symm
    · exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 𝒜.independent hH.1 h
  obtain ⟨Z₁, h_step_hyp_40950, h_step_hyp_1178⟩ := h1 Φ hΦ h0
  choose Z₂ h_step_hyp_23534 h_step_hyp_19674 using fun a => h2 (D a)
  let Z₃ : Closeds V.X := ⟨(⋂ i, ((𝒜.U i).1 : Set V.X))ᶜ,
    (isOpen_iInter_of_finite fun i => (𝒜.U i).1.isOpen).isClosed_compl⟩
  have h_ne_hyp_424 : Z₃ ≠ ⊤ := by
    intro h
    have hg : genericPoint V.X ∈ Z₃ := by rw [h]; exact trivial
    exact hg (Set.mem_iInter.2 fun i => schemes_curves_exists_lem_304 (coeff_ne_zero_of_val_lem i).choose_spec)
  obtain ⟨Z, IsConvexMeasureExistsPred82, hle⟩ := h3 (Option (Option ι)) (fun o => o.elim Z₁ fun o' => o'.elim Z₃ Z₂) (by
    rintro (_ | _ | a)
    exacts [h_step_hyp_40950, h_ne_hyp_424, h_step_hyp_23534 a])
  refine ⟨Z, IsConvexMeasureExistsPred82, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h_eq_hyp_4680 : x ∉ Z₃ := fun h => hx (hle (some none) h)
    exact Set.mem_iInter.1 (not_not.1 h_eq_hyp_4680)
  · exact h_step_hyp_1178 x (fun h => hx (hle none h)) f (Set.mem_insert f _)
  · exact fun a h => hx (hle (some (some a)) (h_step_hyp_19674 a h))
  · exact fun H hH hb => h_step_hyp_1178 x (fun h => hx (hle none h)) _
      (Set.mem_insert_of_mem f ⟨H, ⟨hH, hb⟩, rfl⟩)

end Arithmetic2.CompleteVarieties.SchemesCurvesValuesNs2

namespace Arithmetic2.CompleteVarieties
open NumberField Arithmetic2.V.SchemeSetting Arithmetic2.V.EffectiveForm SchemesCurvesPointsNs SchemesCurvesValuesNs2

theorem schemes_curves_eq_lem_2690 : SchemesCurvesValuesNs2 := by
  intro hL h_le_hyp_8720 h_step_hyp_15350 h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 G h_step_hyp_24266 k _ _ V ι _ D l n f hl hf hreg
  obtain ⟨q, s, 𝒜, coeff_ne_zero_of_val_lem, heq⟩ := h_le_hyp_8720 k V ι D
  choose h hh using heq
  obtain ⟨g, hg⟩ : ∃ g, 𝒜.PolynomialRingsNs10 g := by
    choose subsetLogPrice hgs using fun i j => (h_step_hyp_15350 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
    refine ⟨q + s + ∑ i, ∑ j, subsetLogPrice i j, Nat.le_add_right _ _, fun i j => artin_galois_prop_lem_3028 ?_ (hgs i j)⟩
    have h1 : subsetLogPrice i j ≤ ∑ j, subsetLogPrice i j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j, subsetLogPrice i j ≤ ∑ i, ∑ j, subsetLogPrice i j :=
      Finset.single_le_sum (f := fun i => ∑ j, subsetLogPrice i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hmem : ∀ i, f * ∏ a, h a i ^ n a ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    ((𝒜.mvpolyPolyDef_1202 i) _).1
      (prod_mem_lem_248 D n f hreg (𝒜.U i) (fun a => h a i) fun a => hh a i)
  choose N₁ hN₁ using fun i => h_step_hyp_8452 k V (Fin s) (𝒜.t i) _ (hmem i) (factorial_2 (G g))
  choose N₂ hN₂ using fun a i =>
    h_step_hyp_36902 k V (D a) (l a) (𝒜.U i) (h a i) s (𝒜.t i) (hl a) (hh a i) (𝒜.mvpolyPolyDef_1202 i)
      (factorial_2 (G g))
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_16092⟩ := polynomial_rings_ne_lem_18 h_step_hyp_30178 𝒜 coeff_ne_zero_of_val_lem (G g) D f hf
  refine ⟨Z, ∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs), IsConvexMeasureExistsPred82, ?_⟩
  intro F _ _ _ P w hP
  obtain ⟨h_eq_hyp_6392, hPf, hPs, h_step_hyp_35220⟩ := h_step_hyp_16092 P.pt hP
  have h_step_hyp_33672 : ∀ i j, PolynomialRingsNs314 P.pt (𝒜.t i j) := fun i j =>
    ((𝒜.mvpolyPolyDef_1202 i) (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (h_eq_hyp_6392 i)
  rcases h_step_hyp_24266 g k V q s 𝒜 hg F P h_eq_hyp_6392 with ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ | hb
  · exfalso
    have core_arithmetic_eq_lem_15176 := (mvpoly_poly_supp_exists_lem_4 P 𝒜.τ (fun j => h_step_hyp_33672 0 (𝒜.base j)) H).2
    rw [h_step_hyp_24646] at core_arithmetic_eq_lem_15176
    exact (P.schemes_curves_iff_lem_154.2 (h_step_hyp_35220 H h_ne_zero_hyp_280 h_step_hyp_60686)) core_arithmetic_eq_lem_15176
  obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_534 𝒜 P h_eq_hyp_6392 w
  have supp_coeff_le_of_mvpoly_poly_lem_80 := hb w i hi
  have h1 := (hN₁ i F P w (h_step_hyp_33672 i) supp_coeff_le_of_mvpoly_poly_lem_80).2
  have h2 : ∀ a, |l a F P w + Real.log (w.norm (P.value_2 (h a i)))| ≤ Real.log (w.bound (N₂ a i)) :=
    fun a => hN₂ a i F P w (h_eq_hyp_6392 i) (hPs a) supp_coeff_le_of_mvpoly_poly_lem_80
  have hu : ∀ a, IsUnitAt P.pt (h a i) := fun a => by
    have he : IsUnitAt P.pt ((D a).eqn P.pt) := not_not.1 (hPs a)
    have := (hh a i P.pt (h_eq_hyp_6392 i)).mul he
    rwa [div_mul_cancel₀ _ ((D a).schemes_curves_ne_zero_lem_142 P.pt)] at this
  have hne' : ∀ a, P.value_2 (h a i) ≠ 0 := fun a => P.schemes_curves_iff_lem_154.2 (hu a)
  have core_arithmetic_eq_zero_lem_46 : P.value_2 f ≠ 0 := P.schemes_curves_iff_lem_154.2 hPf
  have zmodDef_48 : P.value_2 (f * ∏ a, h a i ^ n a) = P.value_2 f * ∏ a, P.value_2 (h a i) ^ n a := by
    rw [P.core_arithmetic_ne_zero_lem_250 hPf.2.1 (prod_mem_lem_262 _ _ fun a _ => prod_mem_of_abs_lem (hu a) (n a)).2.1,
      prod_mem_lem_72 P _ _ fun a _ => prod_mem_of_abs_lem (hu a) (n a)]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => prod_mem_of_abs_lem_2 P (hu a) (n a))
  have diff_on_diff_exists_lem_8 : Real.log (w.norm (P.value_2 (f * ∏ a, h a i ^ n a))) =
      Real.log (w.norm (P.value_2 f)) + ∑ a, (n a : ℝ) * Real.log (w.norm (P.value_2 (h a i))) := by
    rw [zmodDef_48, log_eq_lem_160 hL w core_arithmetic_eq_zero_lem_46 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a)),
      log_sum_prod_mem_lem_6 hL w _ _ fun a _ => zpow_ne_zero _ (hne' a)]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => log_prod_mem_of_abs_lem hL w (hne' a) (n a))
  have hF : Real.log (w.norm (P.value_2 (f * ∏ a, h a i ^ n a))) ≤ Real.log (w.bound (N₁ i)) := by
    refine Real.log_le_log (witt_subspace_le_lem_1100 hL w ?_) h1
    rw [zmodDef_48]
    exact mul_ne_zero core_arithmetic_eq_zero_lem_46 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a))
  have h_abs_hyp_36 : ∀ a, -((n a : ℝ) * Real.log (w.norm (P.value_2 (h a i)))) ≤
      (n a : ℝ) * l a F P w + ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
    intro a
    have habs : -((n a : ℝ) * (l a F P w + Real.log (w.norm (P.value_2 (h a i))))) ≤
        ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (h2 a) (abs_nonneg _)
    linarith
  have hN : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) ≤
      Real.log (w.bound (∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs))) := by
    have hi' : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) =
        Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)) := by
      rw [log_eq_lem_176 hL w, log_sum_prod_mem_lem_2 hL w]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => (log_eq_lem_230 hL w _ _).symm)
    rw [hi', log_sum_prod_mem_lem_2 hL w]
    exact Finset.single_le_sum
      (f := fun i => Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)))
      (fun _ _ => log_le_lem_1180 hL w _) (Finset.mem_univ i)
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_abs_hyp_36 a
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  linarith

end Arithmetic2.CompleteVarieties
