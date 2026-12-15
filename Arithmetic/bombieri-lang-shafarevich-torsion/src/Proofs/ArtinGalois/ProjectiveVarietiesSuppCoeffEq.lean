import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.ArtinGalois.MatrixLinearNs1486Den
set_option autoImplicit false

open MvPolynomial NumberField SmoothHypersurfaces

namespace ProjectiveVarieties
namespace ArtinGaloisNs1378
open SmoothHypersurfaces.MatrixLinearNs1486

theorem supp_coeff_eq_lem_2 {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : IsMatrixSumEqPred s N d → A) : map f (sumDef_518 x) = sumDef_518 fun α => f (x α) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)

attribute [local irreducible] IsMatrixSumEqPred sumDef_518 matrixSumMatrixDef_20

theorem mvpolyPolyDef_182 {L : Type} [Field L] {A B : ℝ} {t : L} (l : A ≤ B) (s : PolynomialRingsNs10 A t) : PolynomialRingsNs10 B t :=
  ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩

theorem IsTensorLiouvilleLtPred (artin_galois_le_lem_2234 : IsCoeffEqPred10) {s N n d a b : ℕ} {θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)} (𝒞 : WittSubspaceNs76 s N n d a b θ) {K : Type} [Field K] [CharZero K]
    (x : IsMatrixSumEqPred s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (polynomial_rings_exists_of_coeff_lem_6 : ¬ 𝒞.P K (sumDef_518 x)) :
    ∃ u : MvPolynomial (IsMatrixSumEqPred s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : IsMatrixSumEqPred s N d → F),
      (∀ P : MvPolynomial (IsMatrixSumEqPred s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ 𝒞.P F (sumDef_518 y) := by
  let f : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →+* K := (aeval x : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := 𝒞.generic (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K (sumDef_518 fun α => Ideal.Quotient.mk _ (X α))
    ((artin_galois_le_lem_2234 s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ submoduleDef_248 y h ne p => polynomial_rings_exists_of_coeff_lem_6 ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne submoduleDef_248 (by
    rw [supp_coeff_eq_lem_2]
    exact (congrArg (fun t => 𝒞.P F (sumDef_518 t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [supp_coeff_eq_lem_2] at r
  exact (congrArg (fun t => 𝒞.P K (sumDef_518 t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem elim (artin_galois_le_lem_2234 : IsCoeffEqPred10) (complexAnalyticDef_42 : IsPolynomialRingsEqPred1062) (s N c d : ℕ) : ∃ (q : ℕ) (ψ : Fin q → MvPolynomial (IsMatrixSumEqPred s N d) ℚ),
    ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : IsMatrixSumEqPred s N d → F),
      (ArtinGaloisNs3078 c d O (sumDef_518 y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := by
  obtain ⟨e⟩ := complexAnalyticDef_42 s N c d
  refine ⟨e.t, fun l => mvpolyPolyMatrixDef_16 (sumDef_518 (X : IsMatrixSumEqPred s N d → MvPolynomial (IsMatrixSumEqPred s N d) ℚ)) (e.φ l), fun F _ _ O y => ?_⟩
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (artin_galois_le_lem_2234 s N F 0).2.2.2.2.1 d y
  have c1 : (∀ α, (sumDef_518 y).coeff α ∈ O) ↔ ∀ i, y i ∈ O := by
    refine ⟨fun h α => ?_, fun h β => ?_⟩
    · rw [← log_sum_prod_exists_lem α]
      exact h _
    · by_cases m : β ∈ IsMatrixSumEqPred s N d
      · have e := log_sum_prod_exists_lem ⟨β, m⟩
        rw [show (sumDef_518 y).coeff β = y ⟨β, m⟩ from e]
        exact h _
      · rw [notMem_support_iff.1 fun z => m (m1 z)]
        exact O.zero_mem
  have ev : ∀ l, mvpolyPolyMatrixDef_16 (sumDef_518 y) (e.φ l) = aeval y (mvpolyPolyMatrixDef_16 (sumDef_518 (X : IsMatrixSumEqPred s N d → MvPolynomial (IsMatrixSumEqPred s N d) ℚ)) (e.φ l)) := fun l => by
    obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →+* F, ∀ P, aeval y P = f P :=
      ⟨(aeval y : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →ₐ[ℚ] F).toRingHom, fun _ => rfl⟩
    have h := ((artin_galois_le_lem_2234 s N _ (sumDef_518 (X : IsMatrixSumEqPred s N d → MvPolynomial (IsMatrixSumEqPred s N d) ℚ))).2.2.2.2.2.1 F f).2.2.2.1 (e.φ l)
    have e' : (fun α => f (X α)) = y := funext fun α => (hf _).symm.trans (aeval_X y α)
    rw [supp_coeff_eq_lem_2, e'] at h
    rw [h, hf]
  rw [e.good F O (sumDef_518 y) m1, c1]
  exact and_congr_right fun _ => exists_congr fun l => by rw [ev]

end ArtinGaloisNs1378
open ArtinGaloisNs1378 SmoothHypersurfaces.MatrixLinearNs1486

theorem polynomial_rings_eq_lem_5220 : CoreArithmeticStruct302 → IsPolynomialRingsEqPred1062 → PolynomialRingsNs368 → SmoothHypersurfaces.MvpolyPolyValStruct2 → SmoothHypersurfaces.LogHeightFinrankLogStruct → ArtinGaloisNs1770 → MvpolyPolyStruct78 → CoreArithmeticNs1034 := by
  intro coreArithmeticDef_352 complexAnalyticDef_42 fb sum_exists_lem_330 sh sp st s N n d a b c₀ θ 𝒞 polynomial_rings_mem_lem_312 r
  have artin_galois_le_lem_2234 := coreArithmeticDef_352.matrixSumMatrixDef_20
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, tac_step_4⟩ := elim artin_galois_le_lem_2234 complexAnalyticDef_42 s N (N - (n + 1)) d
  have absMeasurableDef : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => val_iff_lem_340.2 ⟨h, trivial, trivial⟩
  obtain ⟨c, hc⟩ := st (IsMatrixSumEqPred s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → 𝒞.P F (sumDef_518 y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → ArtinGaloisNs3078 (N - (n + 1)) d O (sumDef_518 y)) → MvpolyPolyPrimeSpectrumStruct14 c M (sumDef_518 y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨L, _, _, _, γ, l, z⟩ := h hr M M0 p go
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => mvpolyPolyDef_182 (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (z α)⟩) (by
    intro K _ _ x top
    by_cases polynomialRingsDef_452 : 𝒞.P K (sumDef_518 x)
    swap
    · obtain ⟨u, u0, h⟩ := IsTensorLiouvilleLtPred artin_galois_le_lem_2234 𝒞 x top polynomialRingsDef_452
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    by_cases z : ∃ l, aeval x (ψ l) ≠ 0
    swap
    · refine ⟨1, 0, by simp, fun F _ _ y h _ _ M M0 _ go => ?_⟩
      obtain ⟨l, u⟩ := ((tac_step_4 F ⊤ y).1 (go ⊤ (absMeasurableDef (Nat.cast_ne_zero.2 M0.ne')))).2
      exact (z ⟨l, mt (h _) (val_iff_lem_340.1 u).1⟩).elim
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, val_iff_lem_340]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, convex_measure_mem_lem_12 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, f, g, ind, linear_recurrence_eq_lem_96, al, fr⟩ := fb s N n d a b c₀ θ 𝒞 polynomial_rings_mem_lem_312 ℚ K (sumDef_518 x) _ polynomialRingsDef_452 ((Set.toFinite _).image _) fun T u O o v => ⟨sumDef_518 x, 1,
      (tac_step_4 K O x).2 ((tt O o).1 ⟨T, u, v⟩), (artin_galois_le_lem_2234 s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw, h1⟩ := sum_exists_lem_330 K _ q p m x ψ τ f top z ind linear_recurrence_eq_lem_96 fun O o => by
      simpa only [tt O o] using fr O o
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := sp s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨a', h1⟩ := h1 r
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, h_eq_hyp_7434, h3⟩ := abelian_heights_le_lem_14 a' one_pos b'
    refine ⟨u * u₀, c, by rw [map_mul]; exact mul_ne_zero u1 u0, fun F _ _ y h ne hr M M0 _ go => ?_⟩
    obtain ⟨H, H1, l1, sqrtNormIntegralDef⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y H hr H1 h ne fun j => mvpolyPolyDef_182 (l1 _ (h1 F y M hr M0 h
      (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (tac_step_4 F O y).1 (go O v)) j)) (sh F _).1
    exact ⟨L, _, ‹_›, _, g', rk.trans h_eq_hyp_7434, fun α => mvpolyPolyDef_182 sqrtNormIntegralDef (z' α)⟩)
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : IsMatrixSumEqPred s N d → K, sumDef_518 y = F := ⟨_, ((artin_galois_le_lem_2234 s N K F).2.2.2.1 d (𝒞.basic K F p).1).2.2.2⟩
  exact hc K y hr M M0 p go
end ProjectiveVarieties
