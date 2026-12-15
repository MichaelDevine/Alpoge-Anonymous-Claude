import Proofs.SchemesCurves.PMatrixLinearMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.P
open MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}
variable {s : ℂˣ} {g : T.G} {Φ : LinearRecurrenceNs94 T}

theorem val_lt_lem_142 (G : ArtinGaloisNs636 m V p) : V.valuation p < 1 := let ⟨_, _, _, _, _, h⟩ := G; h.polynomial_rings_eq_zero_of_inj_lem_4.1
theorem matrix_linear_eq_lem_6188 (b : PolynomialRingsNs1260 s g Φ) (γ : T.G) (f : T.R) : T.ρ γ (Φ f) = Φ (T.ρ (g * γ * g⁻¹) f) := polynomial_rings_eq_of_mvpoly_poly_lem_898 fun y => by
  rw [artin_galois_eq_lem_146, b, b, artin_galois_eq_lem_146, T.polynomialRingsDef_124]; simp [mul_smul]
theorem core_arithmetic_eq_lem_25726 (b : PolynomialRingsNs1260 s g Φ) {f : T.R} (h : f ∈ T.polynomial_rings_exists_lem A) : Φ f ∈ T.polynomial_rings_exists_lem (val_lt_lem_128 g A) := fun γ r => (matrix_linear_eq_lem_6188 b γ f).trans (congrArg Φ (h _ r))
theorem core_arithmetic_eq_lem_19954 (b : PolynomialRingsNs1260 s g Φ) {j : ℕ} {f : T.R} (h : T.PolynomialRingsNs64 j f) : T.PolynomialRingsNs64 j (Φ f) := fun t y => by
  simp only [b _ f, T.polynomialRingsDef_124, smul_smul, mul_comm s t]; simpa only [smul_smul] using h t (s • g • y)
theorem core_arithmetic_le_lem_1346 (o : A ∈ T.Op) (g : T.G) : val_lt_lem_128 g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using r)
theorem artin_galois_mem_lem_1026 (x : T.X) (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) (h : ∀ f ∈ T.polynomial_rings_exists_lem A, T.ρ g f = f) : g ∈ A :=
  m.core_arithmetic_eq_lem_24706 (x := x) o le a fun f r => by rw [← T.matrix_linear_eq_lem_3452 g f x, h f r]
theorem card_le_lem_14 {H : Subgroup T.G} (le : H ≤ m.Γ) (o : A ∈ T.Op) : ∃ (ι : Type) (_ : Fintype ι) (γ : ι → T.G), (∀ i, γ i ∈ H) ∧
    (∃ i, γ i ∈ A) ∧ ∀ f ∈ T.polynomial_rings_exists_lem A, (∀ h ∈ H, ∃ i, T.ρ h f = T.ρ (γ i) f) ∧ ∑ i, T.ρ (γ i) f ∈ T.polynomial_rings_exists_lem H ∧
      ∏ i, T.ρ (γ i) f ∈ T.polynomial_rings_exists_lem H := by
  haveI : (A.subgroupOf H).FiniteIndex := ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) (m.op.2 A o)⟩
  haveI := Fintype.ofFinite (H ⧸ A.subgroupOf H)
  refine ⟨H ⧸ A.subgroupOf H, inferInstance, fun q => q.out, fun q => q.out.2, ⟨(1 : H), ?_⟩, fun f r => ?_⟩
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) 1
    simp only [e, one_mul]; exact t.2
  have k : ∀ h : H, T.ρ (h : H ⧸ A.subgroupOf H).out f = T.ρ h f := fun h => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) h
    rw [e]; exact (artin_galois_exists_lem_764 _ _ _).trans (congrArg _ (r _ t.2))
  have k' : ∀ (h : H) (q : H ⧸ A.subgroupOf H), T.ρ h (T.ρ q.out f) = T.ρ (MulAction.toPerm h q).out f := fun h q => by
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, k]; exact (artin_galois_exists_lem_764 _ _ f).symm
  exact ⟨fun h a => ⟨_, (k ⟨h, a⟩).symm⟩, fun h a => (map_sum _ _ _).trans (Fintype.sum_equiv _ _ _ (k' ⟨h, a⟩)),
    fun h a => (map_prod _ _ _).trans (Fintype.prod_equiv _ _ _ (k' ⟨h, a⟩))⟩
theorem polynomial_rings_eq_zero_lem_436 : IsArtinGaloisExistsPred36 := by
  rintro T m V p ⟨-, _, _, _, -, h⟩ w u A o y t
  obtain ⟨B, i, l⟩ := m.matrix_le_lem_144 o
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := card_le_lem_14 (m := m) le_rfl l.op
  obtain ⟨q, _, e⟩ := u.cen B
  choose R ArtinGaloisNs1956 ArtinGaloisNs2232 using fun j => ideal_prime_val_iff_lem_4 (A := B) (t.smul (inv_mem (a1 j))).1
  obtain ⟨j, -, r⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => ArtinGaloisNs1956 i) (I := q)).1 fun b hb => by
    have n := (e (∏ i, ⟨_, l.artin_galois_exists_of_submodule_lem V (a1 i) b.2⟩)).1 (q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((Subtype.ext ((m.val_exists_lem_148.1 b.2).1 _ a2) : ⟨_, l.artin_galois_exists_of_submodule_lem V (a1 i₀) b.2⟩ = b).symm ▸ hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    by_contra z
    refine (mvpoly_poly_nat_deg_le_lem_56 t.1 ((u ⟨_, h.core_arithmetic_eq_lem_90 (a3 _ (m.val_exists_lem_148.1 b.2).1).2.2 (m.val_exists_lem_148.1 (prod_mem fun i _ => l.artin_galois_exists_of_submodule_lem V (a1 i) b.2)).2⟩).2.1 n)).ne ?_
    rw [map_prod, map_prod]
    exact Finset.prod_eq_one fun i k => (mvpoly_poly_tot_deg_iff_lem_10 V (val_lt_lem_84 t.1 (l.artin_galois_exists_of_submodule_lem V (a1 i) b.2))).2 fun v =>
      z (Set.mem_biUnion k ((ArtinGaloisNs2232 i b).2 (artin_galois_eq_lem_146 (a i) y b.1 ▸ v)))
  exact ⟨_, inv_mem (a1 j), t.smul (inv_mem (a1 j)), fun f k b => (ArtinGaloisNs2232 j _).1 (r ((e ⟨f, val_iff_lem_46 i k⟩).2 b))⟩
def AbelianHeightsNs16 (m : T.MatrixLinearNs1644) (E : Set T.R) : Subgroup T.G where
  carrier := {γ | γ ∈ m.Γ ∧ ∀ e ∈ E, T.ρ γ e = e}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun e r => by rw [artin_galois_exists_lem_764, b.2 e r, a.2 e r]⟩
  one_mem' := ⟨one_mem _, fun e _ => by simp⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, fun e r => (T.ρ γ).injective (by rw [artin_galois_eq_lem_12, a.2 e r])⟩
theorem val_eq_lem_326 (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) :
    V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧ V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨d, -, u⟩ := c.2.1
  have l := fun a h => (V.valuation_le_one_iff _).2 (m.artin_galois_mem_lem_456 (K := ⊤) c.1.1 a h)
  rw [complexAnalyticDef_2, map_mul, map_mul] at u
  have a := eq_one_of_one_le_mul_right (l _ (m.matrix_linear_mem_lem_1684 V d)) (l _ (mul_mem (m.core_arithmetic_mem_lem_880 V _) (schemes_curves_mem_lem_16 G I))) u.ge
  exact ⟨a, eq_one_of_one_le_mul_left (l _ (m.core_arithmetic_mem_lem_880 V _)) (l _ (schemes_curves_mem_lem_16 G I)) (by rw [← map_mul, ← map_mul, a])⟩
variable (inj : AbsStruct34) (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ)
include inj G c
theorem core_arithmetic_eq_zero_lem_306 {a : T.R} (h : a ∈ m.A V ⊤) : PolynomialRingsNs1006 V (τ a) := ((inj T m V p G x).2 I τ c ⟨a, h⟩).1
theorem core_arithmetic_eq_zero_lem_600 {f : T.R} (h : τ f = 0) : f = 0 := by
  obtain ⟨w, u, k⟩ := matrix_linear_mem_lem_1216 inj T m V p G x I τ c
  obtain ⟨-, _, _, _, -, tac_step_4⟩ := G
  obtain ⟨a, e⟩ := tac_step_4.val u (T.ι f)
  obtain rfl | a0 := eq_or_ne a 0
  · exact (map_eq_zero_iff _ inj_eq_lem_352).1 (by simpa using e)
  have z : τ (algebraMap AlgebraicNumbers _ a⁻¹ * f) = 0 := by rw [map_mul, h, mul_zero]
  have := (k _ (by rw [z]; exact fun _ => zero_mem _)).2.2 (by rw [z]; exact fun _ => by simp)
  rw [map_mul, map_mul, e, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one, map_one] at this
  exact absurd this (lt_irrefl _)
theorem core_arithmetic_prop_lem_2398 (r : m.WittSubspaceNs42 AlgebraicNumbers x) {E : Set T.R} (fin : E.Finite) (hE : ∀ e ∈ E, PolynomialRingsNs1006 V (τ e)) {f : T.R} (h : f ∈ T.polynomial_rings_exists_lem (AbelianHeightsNs16 m E))
    (i : IsIntegral (m.A V ⊤) f) : PolynomialRingsNs1006 V (τ f) := by
  let S := (IsCoreArithmeticIffPred80 V _).comap (τ : T.R →+* PolynomialRingsNs8 T ℂ)
  have pS : ∀ n : ℕ, (p : T.R) ^ n ∈ S := fun n => pow_mem (natCast_mem S p) n
  have k : ∀ y ∈ Subring.closure (T.ι '' ((T.IsAbelianHeightsLePred24 ⊤ ⊤ : Set T.R) ∪ (.range m.z ∪ E))), ∃ (n : ℕ) (a : T.R), p ^ n * a ∈ S ∧ T.ι a = y :=
    fun y t => Subring.closure_induction (by
      rintro _ ⟨_, ⟨a, -, rfl⟩ | ⟨j, rfl⟩ | t, rfl⟩
      · obtain ⟨n, q⟩ := schemes_curves_mem_of_prime_val_lem V G.1 (val_lt_lem_142 G) (mem_algebraicClosure_iff.1 a.2)
        exact ⟨n, _, coeff_iff_lem_94.2 (core_arithmetic_eq_zero_lem_306 inj G c (by simpa using m.matrix_linear_mem_lem_932 (c := p ^ n * a) (by simpa using q))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (coeff_iff_lem_94.2 (core_arithmetic_eq_zero_lem_306 inj G c (m.core_arithmetic_mem_lem_880 V j))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (coeff_iff_lem_94.2 (hE _ t)), rfl⟩) ⟨0, 0, by simp, map_zero _⟩ ⟨0, 1, by simp, map_one _⟩ (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a + a', by convert add_mem (mul_mem (pS n') u) (mul_mem (pS n) u') using 1; ring, map_add _ _ _⟩) (by
      rintro _ - ⟨n, a, u, rfl⟩
      exact ⟨n, -a, by simpa using u, map_neg _ _⟩) (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a * a', by convert mul_mem u u' using 1; ring, map_mul _ _ _⟩) t
  obtain ⟨y, hy, y', hy', e⟩ := Subfield.mem_closure_iff.1 (matrix_linear_eq_lem_6310 T m E f fin fun γ a b => h γ ⟨a, b⟩)
  obtain ⟨n, a, u, rfl⟩ := k y hy
  obtain ⟨n', b, u', rfl⟩ := k y' hy'
  obtain rfl | matrix_linear_eq_lem_4104 := eq_or_ne b 0
  · rw [map_zero, div_zero] at e
    rw [(map_eq_zero_iff _ inj_eq_lem_352).1 e.symm, map_zero]; exact fun _ => zero_mem _
  obtain rfl : a = f * b := inj_eq_lem_352 (by rw [map_mul, ← e, div_mul_cancel₀ _ ((map_ne_zero_iff _ inj_eq_lem_352).2 matrix_linear_eq_lem_4104)])
  obtain ⟨Q, CoreArithmeticNs3418, CoreArithmeticNs1878, IsValProdExistsPred⟩ : ∃ Q, Q ≠ 0 ∧ Q ∈ S ∧ Q * f ∈ S := ⟨p ^ n * (p ^ n' * b), by simp [G.1.ne_zero, matrix_linear_eq_lem_4104], mul_mem (pS n) u',
    by convert mul_mem (pS n') u using 1; ring⟩
  obtain ⟨P, PolynomialRingsNs244, BinaryPolynomial⟩ := i
  refine coeff_exists_lem_26 V _ _ (τ (Q ^ P.natDegree)) (fun z => pow_ne_zero _ CoreArithmeticNs3418 (core_arithmetic_eq_zero_lem_600 inj G c z)) (fun a => ⟨coeff_mem_lem_46 G c r _ a, coeff_mem_lem_46 G c r _ a⟩)
    fun n => coeff_iff_lem_94.1 ?_
  rw [← map_pow, ← map_mul]
  change _ * _ ∈ S
  rw [← Polynomial.aeval_X_pow (R := m.A V ⊤) (x := f), ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) BinaryPolynomial,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ PolynomialRingsNs244)), Finset.mul_sum]
  refine sum_mem fun j t => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ (Finset.mem_range.1 t))
  rw [Algebra.smul_def, mul_left_comm, e, pow_add, mul_assoc, ← mul_pow]
  exact mul_mem (coeff_iff_lem_94.2 (core_arithmetic_eq_zero_lem_306 inj G c (Subtype.property _))) (mul_mem (pow_mem CoreArithmeticNs1878 _) (pow_mem IsValProdExistsPred _))
omit inj G c
def coeff_eq_of_submodule_lem (n : ℕ) : Fin (n + 1) → MvPowerSeries (Fin n) ℂ := Fin.cons 0 MvPowerSeries.X
theorem core_arithmetic_eq_zero_lem_168 (n : ℕ) : ∀ b, constantCoeff (coeff_eq_of_submodule_lem n b) = 0 := Fin.cases (map_zero _) fun _ => constantCoeff_X _
theorem core_arithmetic_eq_zero_lem_456 (n : ℕ) : ∀ b, coeff_eq_of_submodule_lem n b ∈ (map (injDef_42 V)).range := Fin.cases (zero_mem _) fun b => ⟨.X b, map_X _ _⟩
def artin_galois_le_lem_2234 {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[AlgebraicNumbers] MvPowerSeries σ ℂ) :
    T.R →ₐ[AlgebraicNumbers] MvPowerSeries σ' ℂ := ((substAlgHom (hasSubst_of_constantCoeff_zero z)).restrictScalars AlgebraicNumbers).comp τ
section
variable {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[AlgebraicNumbers] MvPowerSeries σ ℂ)
theorem matrix_linear_eq_lem_8044 (f : T.R) : artin_galois_le_lem_2234 z τ f = subst a (τ f) := substAlgHom_apply (hasSubst_of_constantCoeff_zero z) (τ f)
theorem core_arithmetic_eq_lem_7014 {f : T.R} {y : ℂ} {F} (h : τ f = C y + F) : artin_galois_le_lem_2234 z τ f = C y + subst a F := by
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero z)]
  exact (congrArg (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)) h).trans ((map_add _ _ _).trans (congrArg (· + _)
    ((substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)).commutes y)))
theorem core_arithmetic_eq_lem_1934 (f : T.R) : constantCoeff (artin_galois_le_lem_2234 z τ f) = constantCoeff (τ f) := by
  rw [core_arithmetic_eq_lem_7014 z τ (add_sub_cancel (C (constantCoeff (τ f))) _).symm, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero z) z (by simp), add_zero]
theorem core_arithmetic_eq_lem_9244 {f : T.R} {y : ℂ} {b} (h : τ f = C y + .X b) : artin_galois_le_lem_2234 z τ f = C y + a b := by
  rw [core_arithmetic_eq_lem_7014 z τ h, subst_X (hasSubst_of_constantCoeff_zero z)]
end
abbrev idealIdealDef (τ : WittSubspaceNs304 T) := artin_galois_le_lem_2234 (core_arithmetic_eq_zero_lem_168 T.n) τ
theorem core_arithmetic_mem_lem_900 (t : sumDef_210 m x I τ) : T.CoeffStruct6 x (m.z (I 0)) (fun b => m.z (I b.succ)) (idealIdealDef τ) :=
  ⟨fun f => (core_arithmetic_eq_lem_1934 _ _ f).trans (t.1 f), (core_arithmetic_eq_lem_9244 _ _ (t.2 0)).trans (add_zero _), fun b => core_arithmetic_eq_lem_9244 _ _ (t.2 b.succ)⟩
theorem coeff_mem_lem_188 (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) (r : m.WittSubspaceNs42 AlgebraicNumbers x) {f : T.R} (h : PolynomialRingsNs1006 V (τ f)) : idealIdealDef τ f ∈ (map (injDef_42 V)).range :=
  matrix_linear_eq_lem_8044 _ τ f ▸ core_arithmetic_mem_of_inj_lem inj_coeff_iff_lem (core_arithmetic_eq_zero_lem_168 _) (core_arithmetic_eq_zero_lem_456 _) (core_arithmetic_iff_lem_306.2 ⟨h, coeff_mem_lem_46 G c r f⟩)
theorem coeff_iff_lem_28 (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) (r : m.WittSubspaceNs42 AlgebraicNumbers x) (f : T.R) (a) : coeff a (idealIdealDef τ f) ∈ AlgebraicNumbers := by
  have k : ∀ {σ : Type} {F : MvPowerSeries σ ℂ}, F ∈ (map (algebraMap AlgebraicNumbers ℂ)).range ↔ ∀ a, coeff a F ∈ AlgebraicNumbers :=
    mvpoly_poly_eq_lem_1820.trans (forall_congr' fun _ => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)
  exact k.1 (matrix_linear_eq_lem_8044 _ τ f ▸ core_arithmetic_mem_of_inj_lem Subtype.val_injective (core_arithmetic_eq_zero_lem_168 _) (fun b => k.2 (core_arithmetic_iff_lem_306.1 (core_arithmetic_eq_zero_lem_456 (V := V) _ b)).2)
    (k.2 (coeff_mem_lem_46 G c r f))) a
theorem polynomial_rings_eq_lem_4470 (pu : IsPrimeCoeffValExistsPred) (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) (r : m.WittSubspaceNs42 AlgebraicNumbers x) (l : ConvexMeasureSitesNs m A) (h : ∀ f ∈ m.B V A, PolynomialRingsNs1006 V (idealIdealDef τ f)) :
    m.SchemesCurvesNs856 V A := let ⟨hp, K, π, s, d, tac_step_4⟩ := G
  pu T m V K π s p hp d tac_step_4 A l.1 l.2.1 l.2.2 (.inr ⟨x, I, idealIdealDef τ, c.1, r, (val_eq_lem_326 ⟨hp, K, π, s, d, tac_step_4⟩ c).1, core_arithmetic_mem_lem_900 c.2.2, h⟩)
theorem core_arithmetic_eq_lem_25112 (pu : IsPrimeCoeffValExistsPred) (inj : AbsStruct34) : IsArtinGaloisExistsPred132 := by
  intro T m V p G x I τ c r E h
  obtain ⟨A, l, k⟩ := m.polynomial_rings_lt_lem_186 fun e : E => e.1
  obtain ⟨ι, _, γ, -, -, q⟩ := card_le_lem_14 (m := m) le_rfl l.op
  let E' := {y | ∃ f ∈ E, ∃ g ∈ m.Γ, y = T.ρ g f}
  have L : ConvexMeasureSitesNs m (AbelianHeightsNs16 m E') := ⟨(T.up A l.op).1 _ fun a t => ⟨l.le t, by
      rintro _ ⟨f, u, g, v, rfl⟩; exact (m.val_exists_lem_148.1 (l.artin_galois_exists_of_submodule_lem ⊤ v (artin_galois_mem_lem_678 (k ⟨f, u⟩)))).1 a t⟩, fun _ a => a.1, ⟨fun a t b => ⟨(b * a * b⁻¹).2, by
      rintro _ ⟨f, u, g, v, rfl⟩
      change T.ρ (b.1 * a.1 * b.1⁻¹) _ = _
      rw [artin_galois_exists_lem_764, artin_galois_exists_lem_764, show T.ρ a.1 (T.ρ b.1⁻¹ (T.ρ g f)) = _ from t.2 _ ⟨f, u, _, mul_mem (inv_mem b.2) v, (artin_galois_exists_lem_764 _ _ _).symm⟩, artin_galois_eq_lem_12]⟩⟩⟩
  refine ⟨_, L, polynomial_rings_eq_lem_4470 pu G c r L fun f t => (core_arithmetic_iff_lem_306.1 (coeff_mem_lem_188 G c r (core_arithmetic_prop_lem_2398 inj G c r ((Set.finite_range fun i : ι × E =>
    T.ρ (γ i.1) i.2.1).subset ?_) ?_ (m.val_exists_lem_148.1 t).1 (m.val_exists_lem_148.1 t).2))).1, fun f u a t => t.2 f ⟨f, u, 1, one_mem _, by simp⟩⟩ <;>
    rintro _ ⟨f, u, g, v, rfl⟩
  exacts [let ⟨i, e⟩ := (q f (k ⟨f, u⟩)).1 g v; ⟨(i, ⟨f, u⟩), e.symm⟩, h f u g v]
theorem convex_measure_eq_lem_128 (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) (r : m.WittSubspaceNs42 AlgebraicNumbers x) (fx : ∀ f, T.ev x (Φ f) = T.ev x f) (h : ∀ i, PolynomialRingsNs1006 V (τ (Φ (m.z i)))) :
    ∃ (φ : Fin T.n → MvPowerSeries (Fin T.n) ℂ) (u u' : MvPowerSeries (Fin T.n) ℂ), (∀ b, constantCoeff (φ b) = 0 ∧ φ b ∈ (map (injDef_42 V)).range) ∧
      u ∈ (map (injDef_42 V)).range ∧ u' ∈ (map (injDef_42 V)).range ∧ u * u' = 1 ∧ constantCoeff u = 1 ∧
      (∀ j f, T.PolynomialRingsNs64 j f → idealIdealDef τ (Φ f) * u ^ j = subst φ (idealIdealDef τ f)) ∧ idealIdealDef τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) ∧
      ∀ b, idealIdealDef τ (Φ (m.z (I b.succ))) * u = C (T.ev x (m.z (I b.succ))) + φ b := by
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := core_arithmetic_mem_lem_900 c.2.2
  have h_mem_hyp_3274 : ∀ i, (C (T.ev x (m.z i)) : MvPowerSeries (Fin T.n) ℂ) ∈ (map (injDef_42 V)).range := fun i => ⟨C ⟨⟨_, r i⟩, c.1.1 i⟩, map_C _ _⟩
  obtain ⟨h', a1, a2⟩ := core_arithmetic_exists_of_val_lem (coeff_mem_lem_188 G c r (h (I 0))) (by rw [t1, fx, (val_eq_lem_326 G c).2])
  obtain ⟨u, norm_sum_le_lem_4⟩ : ∃ u, u = C (T.ev x (m.z (I 0))) * h' := ⟨_, rfl⟩
  have artinGaloisDef_1218 : u ∈ (map (injDef_42 V)).range := norm_sum_le_lem_4 ▸ mul_mem (h_mem_hyp_3274 _) a1
  have u1 : constantCoeff u = 1 := by rw [norm_sum_le_lem_4, map_mul, constantCoeff_C, ← fx, ← t1, ← map_mul, a2, map_one]
  obtain ⟨u', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_exists_of_val_lem artinGaloisDef_1218 (by rw [u1, map_one])
  let σ := (Polynomial.eval₂AlgHom ((idealIdealDef τ).comp (Φ : T.R →ₐ[AlgebraicNumbers] T.R)) u fun _ => Commute.all _ _).comp T.artinGaloisDef_1432
  have s1 : ∀ j f, T.PolynomialRingsNs64 j f → σ f = idealIdealDef τ (Φ f) * u ^ j := fun j f d =>
    (congrArg (Polynomial.eval₂ _ u) (artin_galois_eq_lem_9866 d)).trans (Polynomial.eval₂_monomial _ _)
  have s2 : ∀ f, constantCoeff (σ f) = T.ev x f := fun f => by
    rw [poly_coeff_nat_deg_mem_lem_2 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [s1 j _ (coeff_eq_lem_306 f j), map_mul, map_pow, u1, one_pow, mul_one, t1, fx]
  have z : ∀ b : Fin T.n, constantCoeff (σ (m.z (I b.succ)) - C (T.ev x (m.z (I b.succ)))) = 0 := fun b => by simp [s2]
  have e0 : idealIdealDef τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) := by rw [norm_sum_le_lem_4, mul_left_comm, a2, mul_one]
  obtain ⟨d, k, n⟩ := coeff_sum_exists_lem_2 c
  refine ⟨_, u, u', fun b => ⟨z b, sub_mem (s1 1 _ (m.matrix_linear_mem_lem_1776 _) ▸ mul_mem (coeff_mem_lem_188 G c r (h _)) (pow_mem artinGaloisDef_1218 1)) (h_mem_hyp_3274 _)⟩, artinGaloisDef_1218, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, u1,
    fun j f t => (s1 j f t).symm.trans ((schemes_curves_eq_lem_2204 G k n σ (artin_galois_le_lem_2234 z (idealIdealDef τ)) s2 (fun f => (core_arithmetic_eq_lem_1934 _ _ f).trans (t1 f)) (Fin.cases ?_ fun b => ?_) f).trans
      (matrix_linear_eq_lem_8044 _ _ f)), e0, fun b => by rw [add_sub_cancel, s1 1 _ (m.matrix_linear_mem_lem_1776 _), pow_one]⟩
  · rw [s1 1 _ (m.matrix_linear_mem_lem_1776 _), pow_one, e0, core_arithmetic_eq_lem_7014 z _ (t2.trans (add_zero _).symm), ← substAlgHom_apply (hasSubst_of_constantCoeff_zero z),
      map_zero, add_zero]
  · rw [core_arithmetic_eq_lem_9244 z _ (matrix_linear_le_lem_2088 b), add_sub_cancel]

end PureShimura.MatrixLinearNs832.P
