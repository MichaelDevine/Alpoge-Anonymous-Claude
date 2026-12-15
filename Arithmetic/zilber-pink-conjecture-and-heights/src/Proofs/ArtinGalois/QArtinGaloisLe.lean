import Proofs.MatrixLinear.QMatrixLinearEq
import Proofs.CoreArithmetic.PLtPrime2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.Q
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs
open PureShimura.MatrixLinearNs832.P hiding convex_measure_le_lem_54
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324 matrix_eq_lem_362)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_eq_lem_2750 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2 core_arithmetic_le_lem_6248)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 ContainsSpecialLinear coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 IsMultiplicativeSpectrumPoint)
variable {D : PolynomialRingsNs280} {p d M N j e : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {g g' : T.G}
  {γ γ' : matrixLinearDef_768 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {E : CoreArithmeticNs1920 D.n ℂ} {c y y' : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n}

theorem artin_galois_le_lem_990 (h : o.mat g = matrixMatrixDef_106 γ.1) (k : o.mat g' = matrixMatrixDef_106 γ'.1) : o.mat (g * g') = matrixMatrixDef_106 (γ * γ').1 := by rw [map_mul, h, k, ← matrix_eq_lem_1324]; rfl
theorem finrank_submodule_matrix_eq_lem (h : o.mat g = matrixMatrixDef_106 γ.1) : o.mat g⁻¹ = matrixMatrixDef_106 γ⁻¹.1 :=
  left_inv_eq_right_inv (a := matrixMatrixDef_106 γ.1) (by rw [← h, ← map_mul, inv_mul_cancel, map_one]) (matrix_linear_eq_lem_8980 (R := ℚ) γ).1
theorem abs_eq_lem_1190 (h : o.mat g = matrixMatrixDef_106 γ.1) (n : ℕ) : o.mat (g ^ n) = matrixMatrixDef_106 (γ ^ n).1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one]; exact matrix_eq_lem_350.symm
  | succ n i => rw [pow_succ, pow_succ]; exact artin_galois_le_lem_990 i h
theorem artin_galois_eq_lem_326 (h : o.mat g = matrixMatrixDef_106 γ.1) (x : T.X) : o.pr (g • x) = arithmeticAction γ (o.pr x) := by rw [o.eqv, h, core_arithmetic_eq_lem_4192]
theorem polynomial_rings_exists_lem_664 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem artin_galois_iff_lem_260 (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem artin_galois_iff_lem_124 (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, o.mat g = matrixMatrixDef_106 γ.1 := by simpa using is.core_arithmetic_eq_of_matrix_lem_476 g
theorem artin_galois_exists_lem_82 (is : Is o 1 C M m) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ∃ g ∈ m.Γ, o.mat g = matrixMatrixDef_106 γ.1 :=
  let ⟨g, e⟩ := (o.inj.2 _).2 (core_arithmetic_exists_lem_732 h); ⟨g, (artin_galois_iff_lem_124 is).2 ⟨γ, h, e⟩, e⟩
theorem complex_analytic_ne_zero_lem_18 (D : PolynomialRingsNs280) : ArtinGaloisNs3002 D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩
theorem tower (matrixDetMatrixDef_20 : IsMatrixExistsPred248) (C : D.LinearRecurrenceNs6) : ∃ (T : CombinatoricsGraphNs618) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := matrixDetMatrixDef_20 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨⟨1, complex_analytic_ne_zero_lem_18 D⟩, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem artin_galois_le_lem_368 {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 := by
  obtain ⟨c, k, n⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.deg_lt_fld_2.1.ne (by simpa using m.deg_lt_fld_2.2 _ k))
  exact Units.ext ((mul_eq_right₀ (n i r)).1 (by simpa using (m.matrix_linear_mem_lem_1776 i t x).symm.trans (h i)))
theorem prime_coprime_exists_lem {n : ℕ} (hp : p.Prime) (h : N ∈ IsSumEqZeroPred4 n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem artin_galois_lt_of_prime_coprime_lem (hp : p.Prime) (h : N.Coprime p) : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hp.one_lt.ne' (by simpa using h))
theorem witt_subspace_eq_lem_2848 (inj : AbsStruct34) (G : ArtinGaloisNs636 m V p) {I τ} (c : IsMvpolyPolyPropPred34 m V x I τ) (r : m.WittSubspaceNs42 AlgebraicNumbers x) : CoreArithmeticNs3758 m V (p ^ 0) 1 1 AlgEquiv.refl x I τ :=
  ⟨⟨c, r⟩, ⟨fun _ _ => by simp, by simp⟩, fun i => ⟨core_arithmetic_eq_zero_lem_306 inj G c (m.core_arithmetic_mem_lem_880 V i), fun j a => by simp [mul_comm]⟩⟩
def IsArtinGaloisExistsPred136 (C : D.LinearRecurrenceNs6) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) ∧
  ∀ y y' u, C.SchemesCurvesNs244 σ y y' u → ∃ Ψ, ConvexMeasureNs1594 C o m 3 σ u Ψ
theorem polynomial_rings_prop_of_mvpoly_poly_lem_336 (is : Is o 1 C 3 m) (r : m.WittSubspaceNs42 AlgebraicNumbers x) : ∃ K : CoreArithmeticNs2402, FiniteDimensional ℚ K ∧ m.WittSubspaceNs42 K x ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) →
    ∀ x', m.WittSubspaceNs42 K x' → IsArtinGaloisExistsPred136 C o m x' σ := by
  obtain ⟨ζ, a, h⟩ := is.core_arithmetic_eq_lem_2488
  refine ⟨.adjoin ℚ (Set.range fun i : Option m.κ => i.elim ζ fun i => T.ev x (m.z i)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 (Option.forall.2 ⟨a.isIntegral, fun i => (mem_algebraicClosure_iff.1 (r i)).isIntegral⟩)),
    fun i => IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩, fun σ f x' k => ⟨fun i => f _ (k i), fun y y' u n => ?_⟩⟩
  simpa only [ConvexMeasureNs1594, matrix_linear_ne_zero_lem_240, Matrix.one_mul, Matrix.mul_one] using
    h σ y y' u (f _ (IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩)) n (C.wf _ _ _ _ n).2.2.1
def MatrixLinearNs2044 (C : D.LinearRecurrenceNs6) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (v : CoreArithmeticNs226 p) : Prop := ∀ σ y y' u Ψ (N : ℕ) j A, C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 3 (u 3) 1 →
  ConvexMeasureNs1594 C o m 3 σ u Ψ → N.Coprime p → IsMatrixLinearIffPred94 v o (3 * N) j A → (∀ f, Ψ f ∈ T.polynomial_rings_exists_lem A ↔ f ∈ T.polynomial_rings_exists_lem A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.polynomial_rings_exists_lem A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → CoreArithmeticNs3388 v N j (matrixMatrixDef_106 (u (N * p ^ j)) * o.mat d) (o.mat d' * matrixMatrixDef_106 (u (N * p ^ j)))
section
variable (P : MatrixLinearNs342 D E) (i : CoreArithmeticNs4006 v E)
include P i
theorem artin_galois_mem_lem_1330 (l : IsMatrixLinearIffPred94 v o N j A) (g : T.G) : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (N * p ^ j), o.mat g = matrixMatrixDef_106 γ.1 → g ∈ A := fun γ h e =>
  (l g).2 ⟨γ, ⟨core_arithmetic_le_lem_6248 (Dvd.intro _ rfl) h, matrix_eq_lem_350 (n := D.n) ▸ (matrix_linear_eq_lem_7030 P i (core_arithmetic_mem_lem_1012 h)).2⟩, e⟩
theorem artin_galois_iff_of_prime_lem (hp : p.Prime) (MatrixLinearNs996 : 0 < N) (k : MatrixLinearNs806.CoreArithmeticNs3900 u) {α} :
    CoreArithmeticNs3388 v N j α (matrixMatrixDef_106 (u (N * p ^ j))) ↔ Eqv p N α (matrixMatrixDef_106 (u N)) ∧ MatrixLinearNs2764 v D j α (matrixMatrixDef_106 (u (p ^ j))) := by
  have z := Nat.mul_pos MatrixLinearNs996 (pow_pos hp.pos j)
  have a := coprime_eq_lem_22 (l := p) (k N _ z (Dvd.intro _ rfl))
  have b := (matrix_linear_eq_lem_7130 (v := v) (k (p ^ j) _ z (Dvd.intro_left _ rfl))).r i.1
  rw [CoreArithmeticNs3388, combinatorics_graph_iff_lem_384 P i, combinatorics_graph_iff_lem_384 P i]
  exact and_congr ⟨fun h => tensor_liouville_eq_lem_122 h (tensor_liouville_eq_lem_148 a), fun h => tensor_liouville_eq_lem_122 h a⟩
    ⟨fun h => (h.add b.mvpoly_poly_eq_lem_14).convexMeasureDef_16 (by noncomm_ring), fun h => (h.add b).convexMeasureDef_16 (by noncomm_ring)⟩
theorem artin_galois_prop_of_prime_coprime_lem (hp : p.Prime) (mk : MatrixLinearNs2044 C o m v) (f : IsArtinGaloisExistsPred136 C o m x σ) (n : C.SchemesCurvesNs244 σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : IsMatrixLinearIffPred94 v o (3 * N) j A) (le : A ≤ m.Γ) {Ψ} (a : ConvexMeasureNs1594 C o m 3 σ u Ψ) : CombinatoricsGraphNs800 m σ Ψ A x := by
  obtain ⟨s, h⟩ := a.2.2 _ A (Nat.mul_pos (Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem hp k)) (pow_pos hp.pos j)) (artin_galois_mem_lem_1330 P i l) x x u n artin_galois_eq_lem_6518
  obtain rfl := artin_galois_le_lem_368 (t := s) fun i => by rw [← f.1, ← h _ (submodule_matrix_exists_lem_4 le (m.core_arithmetic_mem_lem_118 i)), a.2.1]
  exact ⟨a.1, a.2.1, (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).1, by rwa [one_smul] at h⟩
theorem matrix_linear_exists_lem_382 (artin_galois_le_lem_1594 : IsMatrixLinearEqPred140) (is : Is o 1 C 3 m) (G : ArtinGaloisNs636 m v.V p) (cp : m.IsDiffMatrixExistsPred6 v.V) (mk : MatrixLinearNs2044 C o m v) {s Φ I τ}
    (B : CoreArithmeticNs3758 m v.V (p ^ e) s g Φ x I τ) (F : IsCoeffExistsPred14 v.V (p ^ e) σ) (f : IsArtinGaloisExistsPred136 C o m x σ) (n : C.SchemesCurvesNs244 σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : IsMatrixLinearIffPred94 v o (3 * N) j A) (L : ConvexMeasureSitesNs m A) (measurableDef_2 : m.SchemesCurvesNs856 v.V A) : CoreArithmeticNs3204 v 3 (primeDef_258 m m g).factorial N j (o.mat g) u := fun γ h => by
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  obtain ⟨g₀, r, q⟩ := artin_galois_exists_lem_82 is h
  obtain ⟨d, d1, d2, d3⟩ := artin_galois_le_lem_1594 T m v.V p G e s g Φ x I τ σ Ψ A B F (artin_galois_prop_of_prime_coprime_lem P i G.1 mk f n k l L.2.1 a) L measurableDef_2 cp g₀ r
  obtain ⟨b, -, mvpoly_poly_eq_lem_1986⟩ := (artin_galois_iff_lem_124 is).1 d1.1
  obtain ⟨b', -, polynomial_rings_eq_lem_4406⟩ := (artin_galois_iff_lem_124 is (g := g * d * g⁻¹)).1 d1.2
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := (l _).1 d2
  obtain rfl : b⁻¹ * γ ^ _ = w := Units.ext (matrix_eq_lem_362 ((artin_galois_le_lem_990 (finrank_submodule_matrix_eq_lem mvpoly_poly_eq_lem_1986) (abs_eq_lem_1190 q _)).symm.trans complexAnalyticDef_38))
  have := (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).2 d d1.1 _ d1.2 d3
  refine ⟨b, b', ⟨core_arithmetic_le_lem_6248 (Dvd.intro_left _ rfl) abelianHeightsDef_260.1, abelianHeightsDef_260.2⟩, show matrixMatrixDef_106 b'.1 * _ = _ * matrixMatrixDef_106 b.1 from ?_, ?_⟩
  · rw [← mvpoly_poly_eq_lem_1986, ← polynomial_rings_eq_lem_4406, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rwa [mvpoly_poly_eq_lem_1986, show o.mat ((MulAut.conj g).toMonoidHom d) = _ from polynomial_rings_eq_lem_4406] at this
end
theorem matrix_linear_prop_lem_2144 {ι : Type} (b : Module.Basis ι ℂ (IsPolynomialRingsEqPred490 D.n ℂ)) {h} (a : h ∈ core_arithmetic_le_lem 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    CoreArithmeticNs966 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem MatrixLinearStruct50 (G : ArtinGaloisNs636 m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), ConvexMeasureNs1340 r := by
  obtain ⟨-, _, _, _, -, h⟩ := G
  haveI := h.mvpoly_poly_ideal_eq_zero_lem_18
  refine ⟨FractionRing (m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤), inferInstance, (algebraMap (m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤) _).comp (Ideal.Quotient.mk _), fun a =>
    (map_eq_zero_iff _ (IsFractionRing.injective (m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := m.A V ⊤ ⧸ m.coreArithmeticDef_62 V ⊤) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem matrix_linear_eq_lem_10276 {h δ} (k : M ∣ N) (t : WittSubspaceNs24 v 𝔱 N h δ) : WittSubspaceNs24 v 𝔱 M h δ := ⟨t.1, t.2.1, combinatorics_graph_eq_lem_1198 k t.2.2.1, t.2.2.2⟩
theorem artin_galois_exists_lem_128 : PolynomialRingsNs402 fun p _ => p ≠ 3 := matrix_linear_eq_of_prime_lem_28 (prime_coprime_val_eq_lem three_pos) fun p _ _ h => by rintro rfl; simp at h
theorem coprime_exists_lem_12 (inj : AbsStruct34) (combinatoricsGraphDef_634 : PolynomialRingsNs1868) (core_arithmetic_eq_lem_17476 : IsArtinGaloisExistsPred280) (mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730) (tor : IsFinrankNcardAbsLePred8) (t1 : IsPrimeNePred12) (matrixLinearDef_900 : IsCoprimeExistsPred16) (one : One D 𝔱) (ρ : ArtinGaloisNs2632 D 𝔱)
    (is : Is o 1 C 3 m) : ∃ x, o.pr x = D.y₀ ∧ m.WittSubspaceNs42 AlgebraicNumbers x ∧ (PolynomialRingsNs402 fun p v => ArtinGaloisNs636 m v.V p ∧ m.IsDiffMatrixExistsPred6 v.V ∧ m.ArtinGaloisNs1088 v.V x) ∧ ComplexAnalyticNs6 fun p v =>
      ∃ δ, SchemesCurvesNs588 v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, IsMvpolyPolyPropPred34 m v.V (t • x) I τ → m.WittSubspaceNs42 AlgebraicNumbers (t • x) → ∃ s Φ, CoreArithmeticNs3758 m v.V p s δ Φ (t • x) I τ) ∧
        ∀ (N : ℕ) j A, N.Coprime p → IsMatrixLinearIffPred94 v o (3 * N) j A → ConvexMeasureSitesNs m A → m.SchemesCurvesNs856 v.V A := by
  obtain ⟨K, d, x, _, d0, polynomialRingsDef_452, r, h⟩ := combinatoricsGraphDef_634 D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is
  have r' : m.WittSubspaceNs42 AlgebraicNumbers x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, r i⟩ : K)).algHom K.val)
  refine ⟨x, polynomialRingsDef_452, r', matrix_linear_eq_of_prime_lem_28 (prime_eq_lem_202 h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (matrix_linear_eq_lem_5428 K)
    (tor D _ 𝔱 (3 * d) one.1 (by positivity))) (prime_eq_lem_160 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 (prime_eq_lem_202 h) artin_galois_exists_lem_128)
      ((matrixLinearDef_900 D C 3 T o m three_pos dvd_rfl is).2.2 _ 𝔱 one.1)))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, core_arithmetic_ne_zero_lem_70⟩, matrixLinearDef_900⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (matrix_linear_prop_lem_2144 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := MatrixLinearStruct50 G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := core_arithmetic_eq_lem_17476 T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ core_arithmetic_le_lem 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ WittSubspaceNs24 v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [sum_eq_zero_lem_176]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using complex_analytic_ne_zero_lem_18 D⟩, fun a _ => one_mulVec a, tensor_liouville_eq_lem_746, fun y k l sumDef_200 a b => ?_⟩
        rw [sum_eq_zero_lem_176, zero_mulVec, eq_comm, smul_eq_zero_iff_left sumDef_200, Int.cast_eq_zero] at a
        rw [matrix_mem_lem_142, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ sumDef_200 ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [matrix_linear_eq_lem_7480, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp core_arithmetic_ne_zero_lem_70
          (matrix_linear_prop_lem_2144 ρ.e (ρ.tor _) (w _)) (matrix_linear_prop_lem_2144 ρ.e k.1.1 k.1.2) (matrix_linear_eq_lem_10276 (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : SchemesCurvesNs588 v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • mvpoly_poly_eq_lem_10 D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.matrix_linear_eq_lem_1488.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.ArtinGaloisNs1088 v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact mvpoly_poly_tot_deg_exists_lem_18 T m v.V p G _ _ _ _ _ _ A B L (matrixLinearDef_900 N j A _ c l ty)
theorem artin_galois_eq_lem_670 (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) : IsArtinGaloisEqPred666 := by
  intro _ MatrixLinearSizeNs matrixDetMatrixDef_20 core_arithmetic_prop_of_prime_lem_8 _ inj roots combinatoricsGraphDef_634 core_arithmetic_eq_lem_17476 mvpoly_poly_tot_deg_exists_lem_18 artin_galois_le_lem_1594 tor artin_galois_eq_lem_148 _ _ t1 matrixLinearDef_900 matrix_linear_eq_lem_13798 core_arithmetic_exists_lem_318 D C 𝔱 one
  obtain ⟨ρ⟩ := roots D 𝔱 one
  obtain ⟨T, o, m, is⟩ := tower matrixDetMatrixDef_20 C
  obtain ⟨x, polynomialRingsDef_452, r, h1, h2⟩ := coprime_exists_lem_12 inj combinatoricsGraphDef_634 core_arithmetic_eq_lem_17476 mvpoly_poly_tot_deg_exists_lem_18 tor t1 matrixLinearDef_900 one ρ is
  obtain ⟨K, _, h_step_hyp_38882, fx⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_336 is r
  obtain ⟨E, P, h3⟩ := matrix_linear_iff_of_submodule_lem_24 tensor_liouville_eq_lem e2 MatrixLinearSizeNs D
  have h := matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 h1 h3) (matrix_linear_eq_lem_9710 (artin_galois_eq_lem_148.1 K ‹_›) artin_galois_exists_lem_128))
    (matrix_linear_eq_lem_9710 (matrixLinearDef_900 D C 3 T o m three_pos dvd_rfl is).2.1 (matrix_linear_eq_lem_13798 D C 3 T o m three_pos dvd_rfl is))
  choose N₀ MatrixLinearNs996 cm using fun g : T.G => core_arithmetic_exists_lem_318 D 3 _ three_pos dvd_rfl (primeDef_258 m m g).factorial_pos one.2.1
  rw [← polynomialRingsDef_452] at h2 ⊢
  refine ⟨matrix_linear_eq_of_prime_lem_28 (matrix_linear_eq_lem_9710 h (prime_eq_lem_202 (card_prod_zmod_mem_lem D.n (MatrixLinearNs996 1)))) ?_, core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (prime_eq_lem_160 h) (core_arithmetic_eq_lem_14050 h2 (matrix_linear_eq_lem_5428 K))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, core_arithmetic_ne_zero_lem_70⟩, matrixLinearDef_900, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u n).1
    obtain ⟨A, l, L, primeDef_258, -⟩ := matrixLinearDef_900 _ 0 (prime_coprime_exists_lem hp (card_sum_le_lem_134 a al))
    have := (cm 1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using complex_analytic_ne_zero_lem_18 D) (by rw [map_one]; exact tensor_liouville_eq_lem_746) core_arithmetic_ne_zero_lem_70 wf (MatrixLinearSizeNs D C σ _ _ u n)).1 M a.1
      (matrix_linear_exists_lem_382 P i artin_galois_le_lem_1594 is G cp mk (witt_subspace_eq_lem_2848 inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x h_step_hyp_38882) n (prime_coprime_exists_lem hp (card_sum_le_lem_134 a al)) l L
        (core_arithmetic_prop_of_prime_lem_8 T m v.V p G A L (primeDef_258 rfl (card_sum_le_lem_134 a al))))
    exact ⟨by simpa using this, matrix_eq_lem_350 (n := D.n) ▸ mvpoly_poly_tot_deg_ne_zero_lem_6 P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, core_arithmetic_ne_zero_lem_70⟩, matrixLinearDef_900, mk⟩, ⟨δ, ty, b, measurableDef_2⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, CoreArithmeticNs3758 m v.V (p ^ e) s g Φ x I τ → ArtinGaloisNs3002 D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, IsCoeffExistsPred14 v.V (p ^ e) σ → ∀ a ∈ K, σ a = a) → CoreArithmeticNs286 v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, polynomial_rings_not_lem_24⟩ := Nat.exists_eq_pow_mul_and_not_dvd (MatrixLinearNs996 g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → CoreArithmeticNs3204 v 3 (primeDef_258 m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := matrixLinearDef_900 N j c; matrix_linear_exists_lem_382 P i artin_galois_le_lem_1594 is G cp mk B F (fx σ (f σ F) x h_step_hyp_38882) n c l L (measurableDef_2 N j A c l L)
    have := cm g p v w N₁ k _ u u' hp polynomial_rings_not_lem_24 hk ev core_arithmetic_ne_zero_lem_70 wf (MatrixLinearSizeNs D C σ _ _ u n)
    exact (artin_galois_iff_of_prime_lem P i hp (artin_galois_lt_of_prime_coprime_lem hp a) (core_arithmetic_ne_zero_lem_468 n)).2 ⟨this.1 M (artin_galois_lt_of_prime_coprime_lem hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have linear_recurrence_eq_lem_476 := key 0 _ _ _ 0 (witt_subspace_eq_lem_2848 inj G t r) (by simpa using complex_analytic_ne_zero_lem_18 D) (by rw [map_one]; exact tensor_liouville_eq_lem_746) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using linear_recurrence_eq_lem_476, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (polynomialRingsDef_452 ▸ one.1 : ContainsSpecialLinear D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp core_arithmetic_ne_zero_lem_70 cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)

end PureShimura.MatrixLinearNs832.Q
