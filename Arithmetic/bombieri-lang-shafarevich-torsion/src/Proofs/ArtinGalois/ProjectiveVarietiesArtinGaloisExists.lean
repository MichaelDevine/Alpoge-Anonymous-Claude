import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.SmoothHypersurfacesArtinGaloisMatrix
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces Matrix

namespace ProjectiveVarieties
namespace ArtinGaloisNs1132
open SmoothHypersurfaces.ArtinGaloisNs96

def IsArtinGaloisExistsPred104 (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := ∀ (s N n d a b p : ℕ) (J : Type) [Finite J]
  (τ : Fin p → L) (F : PolynomialRingsNs1434 s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent k τ →
  ComplexAnalyticNs74 n d a b F → (∀ (D : Derivation k L L) Y, mvpolyPolySuppDef_76 D F = derivSumMatrixDef Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → mvpolyPolySuppDef_76 D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ i * convexMeasureDef_624 π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, ArtinGaloisNs3078 (N - (n + 1)) d O (matrixSumMatrixDef_20 (h j).val F) → ∃ (α : Fin p → ConvexMeasureNs106 s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((matrixSumMatrixDef_20 (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ i * convexMeasureDef_624 π (fun t => M' (I t)) ∈ O

theorem artin_galois_prop_lem_880 (ci : IsMatrixLinearExistsPred228) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (inst : Algebra ℚ L) :
    @IsArtinGaloisExistsPred104 ℚ L _ _ inst := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  intro s N n d a b p J _
  exact ci s N n d a b p L J

theorem artin_galois_prop_of_matrix_sum_lem_6 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L] {p m : ℕ}
    {O : ValuationSubring L} {Z : Set K} {τ : Fin p → K} {π : (Fin m → Fin p) → L} {ι : Type} [Fintype ι] (z : ι → K)
    (c : Fin p → ι → L) (M M' : Matrix (Fin p) (Fin p) L) (h1 : ∀ i, z i ≠ 0 ∧ z i ∈ Z) (h2 : ∀ b i, c b i ∈ O)
    (h3 : ∀ (D : Derivation k L L) (b : Fin p), ∑ a, M b a * D (algebraMap K L (τ a)) =
      ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) (h4 : M' * Mᵀ = 1)
    (h5 : ∀ i (I : Fin m → Fin p), algebraMap K L (mvpoly_poly_eq_lem τ i) * convexMeasureDef_624 π (fun t => M' (I t)) ∈ O) : IsMatrixLinearPropPred34 k O Z τ π :=
  ⟨Fintype.card ι, fun i => z ((Fintype.equivFin ι).symm i), fun b i => c b ((Fintype.equivFin ι).symm i), M, M',
    fun _ => h1 _, fun b _ => h2 b _, fun D b => (h3 D b).trans ((Fintype.equivFin ι).symm.sum_comp
      fun i => c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))).symm, h4, h5⟩

theorem ideal_exists_of_prime_lem (o : CoreArithmeticNs14) (nd : MatrixLinearStruct172) (k K : Type) [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (ci : IsArtinGaloisExistsPred104 k (AlgebraicClosure K)) (s' N n d a' b' : ℕ) (F : PolynomialRingsNs1434 s' N K) (𝒯 : Set (Set K)) (a0 : 0 < a') (matrix_linear_eq_lem_4104 : 0 < b')
    (polynomial_rings_eq_lem_4284 : ComplexAnalyticNs74 n d a' b' F) (fin : 𝒯.Finite)
    (mod : ∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → IsMvpolyPolyMvpolyExistsPred2 (N - (n + 1)) d O F) :
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent k τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((matrixSumMatrixDef_20 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O → IsMatrixLinearPropPred66 k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π := by
  have artin_galois_le_lem_2234 := o.matrixSumMatrixDef_20 s' N
  have sl := o.val_fld_286
  have contDef_4 := ((o.val_fld_1050 s' N n d a' b' K F).2 _ (algebraMap K (AlgebraicClosure K))).2 polynomial_rings_eq_lem_4284
  have contDef_50 := (o.val_fld_1050 s' N n d a' b' _ _).1 contDef_4
  obtain ⟨p, τ, g1, IsCoreArithmeticLePred400, ind, s1, hD⟩ := o.base s' N (N - (n + 1)) d k K F contDef_50.2.2
  obtain ⟨q, g, hs, hO⟩ := o.IsSumMemPred8 s' N (N - (n + 1)) d k K F 𝒯 polynomial_rings_eq_lem_4284.matrix_linear_eq_zero_lem_420 fin mod
  have h_eq_hyp_7916 := (contDef_50.1 g1).1
  clear contDef_50 contDef_4
  generalize map (algebraMap K (AlgebraicClosure K)) F = coreArithmeticDef_1042 at s1 hD hs hO h_eq_hyp_7916 ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((matrixSumMatrixDef_20 g1.val coreArithmeticDef_1042).coeff α) := fun α => ((o.val_fld_4424 k _).1 _ _).2 fun D h => by
    rw [← ((artin_galois_le_lem_2234 _ (matrixSumMatrixDef_20 g1.val coreArithmeticDef_1042)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, g1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), alg, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : mvpoly_poly_eq_lem τ i = 1 := Fin.cases (motive := fun i => mvpoly_poly_eq_lem τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold convexMeasureDef_624
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  have e : ∀ j, matrixSumMatrixDef_20 (g1⁻¹ * g j).val (matrixSumMatrixDef_20 g1.val coreArithmeticDef_1042) = matrixSumMatrixDef_20 (g j).val coreArithmeticDef_1042 := fun j => by
    rw [(artin_galois_le_lem_2234 _ coreArithmeticDef_1042).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, π, h_eq_hyp_8246, core⟩ := ci s' N n d a' b' p (Fin q) (fun a => algebraMap K _ (τ a)) (matrixSumMatrixDef_20 g1.val coreArithmeticDef_1042)
    (fun j => g1⁻¹ * g j) a0 matrix_linear_eq_lem_4104 p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective) h_eq_hyp_7916
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ coreArithmeticDef_1042 g1 IsCoreArithmeticLePred400 s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : IsMvpolyPolyPropPred k ⊤ (matrixSumMatrixDef_20 g1.val coreArithmeticDef_1042) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, artin_galois_eq_lem_3136] at core
  obtain ⟨r, f, linear_recurrence_eq_lem_96, hn⟩ := nd k K p m τ π h_eq_hyp_8246
  refine ⟨p, r, τ, f, g1, ind, linear_recurrence_eq_lem_96, alg, fun O matrix_linear_eventually_lem_124 => hn O _ ?_⟩
  rintro O' rfl
  have h_step_hyp_23588 : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact matrix_linear_eventually_lem_124 a
  obtain ⟨⟨y, M, M', v1, v2, v3⟩, c2⟩ := core O' h_step_hyp_23588
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' h_step_hyp_23588 hT
    obtain ⟨α, M₁, M₂, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := c2 j good
    choose c c1 matrix_linear_eq_lem_12938 using hc
    refine artin_galois_prop_of_matrix_sum_lem_6 z (fun b => c (α b)) M₁ M₂ (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (complexAnalyticDef_38 D b).trans (matrix_linear_eq_lem_12938 (α b) D)) abelianHeightsDef_260 complexAnalyticDef_128
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 matrix_linear_eq_lem_12938 using fun b => o.val_fld_2244 k K O' (y b) h_step_hyp_23588
    refine artin_galois_prop_of_matrix_sum_lem_6 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (matrix_linear_eq_lem_12938 b D)).trans (artin_galois_eq_of_sum_lem_26 c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

theorem artin_galois_prop_lem_2412 {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

end ArtinGaloisNs1132

theorem artin_galois_eq_lem_10176 : CoreArithmeticNs14 → IsMatrixLinearExistsPred228 → MatrixLinearStruct172 → IsMatrixLinearExistsPred146 := by
  intro o ci nd s N n d a b K _ _ F 𝒯 a0 matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_4284 fin mod
  obtain ⟨p, m, τ, π, g, h1, h2, h3, h4⟩ := ArtinGaloisNs1132.ideal_exists_of_prime_lem o nd ℚ K (ArtinGaloisNs1132.artin_galois_prop_lem_880 ci _ _) s N n d a b F 𝒯 a0 matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_4284 fin mod
  exact ⟨p, m, τ, π, g, h1, h2, fun α => ArtinGaloisNs1132.artin_galois_prop_lem_2412 _ _ _ _ (h3 α), h4⟩

end ProjectiveVarieties
