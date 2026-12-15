import Proofs.PolynomialRings.IntegralPointsArtinGaloisStruct12
import Proofs.WittSubspace.DDegreesWittSubspace56

noncomputable section
namespace Arithmetic2.IntegralPoints
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372 (IsPrimeEqPred54 witt_eq_lem_10 witt_subspace_mem_lem_462 matrix_linear_eq_lem_11036)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open D (wittPrimeDef_4 wittSubspaceDef_56 wittSubspaceDef_562 matrix_linear_mem_lem_974 witt_subspace_mem_lem_394 sum_prod_mem_lem_224 witt_subspace_mem_lem_522 card_prod_le_of_submodule_lem witt_subspace_eq_lem_2384 witt_subspace_mem_lem_290
  witt_prop_lem_18 witt_subspace_eq_lem_2590 witt_subspace_mem_lem_72 witt_subspace_eq_lem_2330)

namespace WittSubspaceNs80
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ} {R : Type} [CommRing R]

def wittMvpolyDef_38 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p wittPrimeDef_4 K) (MvPolynomial.map (σ i) (ρ q))

def wittMvpolyDef_34 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) :
    ArtinGaloisNs1088 p (Fin 2 × Fin d) (CoreArithmeticNs16 K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => threeSiteGhzOrWittVar p (wittSubspaceDef_56 d) K (l, q.2)) (ρ q.1)

theorem witt_subspace_eq_of_witt_mvpoly_lem_8 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    ArtinGaloisNs1088.map (wittSubspaceDef_562 K i : CoreArithmeticNs16 K wittPrimeDef_4 →+* CoreArithmeticNs16 K (wittSubspaceDef_56 d)) (wittMvpolyDef_38 σ ρ i) = fun j => wittMvpolyDef_34 σ ρ (j, i) := by
  funext j
  simp only [ArtinGaloisNs1088.map, wittMvpolyDef_38, wittMvpolyDef_34]
  rw [eval₂_comp_left, eval₂_map, witt_prop_lem_18]
  congr 1
  funext l
  exact witt_eq_lem_10 (φ := fun l : Fin 5 => (l, i)) (h_step_hyp_6540 := wittPrimeDef_4) (dep := wittSubspaceDef_56 d) (fun _ => rfl) l

theorem witt_subspace_le_of_witt_mvpoly_lem_2 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (submoduleAbsDef_20 p K 2 k (wittMvpolyDef_38 σ ρ i)).map (wittSubspaceDef_562 K i).toLinearMap ≤ submoduleAbsDef_20 p K 2 k' (wittMvpolyDef_34 σ ρ) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (IsPrimeEqPred54 (fun j : Fin 2 => (j, i)) (h_step_hyp_6540 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨witt_subspace_mem_lem_290 (ω := 1) _ _ hA'.1, witt_subspace_mem_lem_462 (ω := 1) _ (matrix_linear_mem_lem_974 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [witt_eq_lem_238, witt_subspace_eq_of_witt_mvpoly_lem_8]
  exact (DFunLike.congr_fun (witt_subspace_eq_lem_2384 (h_step_hyp_6540 := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (wittMvpolyDef_34 σ ρ)) A).symm

theorem submodule_mem_of_witt_mvpoly_lem_8 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R)
    (n k polynomialRingsDef_192 : ℕ) (hk : polynomialRingsDef_192 ≤ k) (i : Fin d) {P : CoreArithmeticNs16 K wittPrimeDef_4}
    (hP : P ∈ (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 polynomialRingsDef_192 (wittMvpolyDef_38 σ ρ i)) *
      IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 polynomialRingsDef_192) :
    wittSubspaceDef_562 K i P ∈ Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) K (X (0, i)) ^ (n + 1)} * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) K 1 polynomialRingsDef_192 ⊔
      submoduleAbsDef_20 p K 2 k (wittMvpolyDef_34 σ ρ) * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) K 1 polynomialRingsDef_192 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 polynomialRingsDef_192 (wittMvpolyDef_38 σ ρ i) ≤
      (Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) K (X (0, i)) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 k (wittMvpolyDef_34 σ ρ)).comap
        (wittSubspaceDef_562 K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, witt_subspace_eq_lem_2330]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (witt_subspace_le_of_witt_mvpoly_lem_2 σ ρ i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 K (X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p K 2 polynomialRingsDef_192 (wittMvpolyDef_38 σ ρ i)) *
      IsSubmoduleAbsLePred p wittPrimeDef_4 K 1 polynomialRingsDef_192 ≤ ((Submodule.span K {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) K (X (0, i)) ^ (n + 1)} ⊔
        submoduleAbsDef_20 p K 2 k (wittMvpolyDef_34 σ ρ)) * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) K 1 polynomialRingsDef_192).comap (wittSubspaceDef_562 K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (witt_subspace_mem_lem_72 (ω := 1) i core_arithmetic_eq_lem_15176)
  exact h2 hP

end WittSubspaceNs80
open WittSubspaceNs80

theorem artin_galois_exists_lem_132 {d k p n c : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (AlgClosureLoc6 p))) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (z : Fin 5 → R) (ω : Fin 5 → ℝ)
    {h_step_hyp_50668 : ℝ} (hτ : 0 ≤ h_step_hyp_50668) (primeZmodDef_58 : n + 1 ≤ c) (hk : 2 * d * c ≤ k)
    (hP : ∀ i, ∃ P : CoreArithmeticNs16 (AlgClosureLoc6 p) wittPrimeDef_4, P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (AlgClosureLoc6 p) 1 c ∧ P ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (AlgClosureLoc6 p) ω n ∧
      P ∈ (Submodule.span (AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p wittPrimeDef_4 (AlgClosureLoc6 p) (X 0) ^ (n + 1)} ⊔ submoduleAbsDef_20 p (AlgClosureLoc6 p) 2 c (wittMvpolyDef_38 σ ρ i)) *
        IsSubmoduleAbsLePred p wittPrimeDef_4 (AlgClosureLoc6 p) 1 c ∧
      ev (AlgClosureLoc6 p) wittPrimeDef_4 (fun l => σ i (z l)) P ≠ 0) :
    ∃ ArtinGaloisNs636 ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (AlgClosureLoc6 p) 2 k (wittMvpolyDef_34 σ ρ)
        (fun q => h_step_hyp_50668 * ω q.1) (fun _ => d * n * h_step_hyp_50668) (fun _ _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X ((0 : Fin 5), i))) ^ (n + 1)) 1,
      ev (AlgClosureLoc6 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) ArtinGaloisNs636 ≠ 0 := by
  classical
  choose P hP1 hP2 h_eq_hyp_1636 h_step_hyp_23492 using hP
  have h_le_hyp_4828 : (d : ℝ) * c ≤ k := by
    have : d * c ≤ k := (Nat.mul_le_mul_right c (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have h_le_hyp_12824 : (d : ℝ) * (2 * c) ≤ k := by
    have : d * (2 * c) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, wittSubspaceDef_562 (AlgClosureLoc6 p) i (P i), ?_, ?_⟩
  · have IsPolyCoeffNatDegLePred6 : ∏ i, wittSubspaceDef_562 (AlgClosureLoc6 p) i (P i) ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) 1 k := by
      refine matrix_linear_mem_lem_974 (sum_prod_mem_lem_224 _ _ (fun _ => (c : ℝ)) fun i _ => witt_subspace_mem_lem_72 (ω := 1) i (hP1 i)) ?_
      simpa using h_le_hyp_4828
    have hwt : ∏ i, wittSubspaceDef_562 (AlgClosureLoc6 p) i (P i) ∈
        IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) (fun q => h_step_hyp_50668 * ω q.1) (d * n * h_step_hyp_50668) := by
      refine matrix_linear_mem_lem_974 (sum_prod_mem_lem_224 _ _ (fun _ => h_step_hyp_50668 * (n : ℝ)) fun i _ =>
        witt_subspace_mem_lem_72 (ω := fun q => h_step_hyp_50668 * ω q.1) i (witt_subspace_mem_lem_522 hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have h_eq_hyp_1326 : ∏ i, wittSubspaceDef_562 (AlgClosureLoc6 p) i (P i) ∈
        (Submodule.span (AlgClosureLoc6 p) {(∏ i : Fin d, IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) (X (0, i))) ^ (n + 1)} ⊔
          submoduleAbsDef_20 p (AlgClosureLoc6 p) 2 k (wittMvpolyDef_34 σ ρ)) * IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) (X (0, i)) ^ (n + 1)} ≤
          IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) 1 ((n + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) (X (0, i)) ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) 1 ((1 : ℕ) : ℝ) :=
          WittSubspaceNs372.matrix_linear_mem_lem_370 (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using abs_mem_lem_232 hx (n + 1)
      have hy := fun i : Fin d => submodule_mem_of_witt_mvpoly_lem_8 σ ρ n k c
        ((Nat.le_mul_of_pos_left c (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_eq_hyp_1636 i)
      have hc : ∀ i : Fin d, wittSubspaceDef_562 (AlgClosureLoc6 p) i (P i) ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d) (AlgClosureLoc6 p) 1 (c : ℝ) :=
        fun i => witt_subspace_mem_lem_72 (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have h_le_hyp_2972 : ((n + 1 : ℕ) : ℝ) + c ≤ 2 * c := by
        have : ((n + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast primeZmodDef_58
        linarith
      have key := (card_prod_le_of_submodule_lem _ _ _ h_le_hyp_2972 (by linarith : (c : ℝ) ≤ 2 * c)
        (by linarith : (c : ℝ) ≤ 2 * c) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (witt_subspace_mem_lem_394 h_le_hyp_4828 core_arithmetic_eq_lem_15176))
        (Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (witt_subspace_mem_lem_394 h_le_hyp_12824 core_arithmetic_eq_lem_15176))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨IsPolyCoeffNatDegLePred6, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => h_eq_hyp_1326⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [witt_subspace_eq_lem_2590]; exact h_step_hyp_23492 i


theorem mvpoly_poly_eq_lem_232 : IsMvpolyPolyEqPred110 := by
  intro a N R S _ _ φ G m0 q
  have key : mvpolyPolyDef_1266 a N (G.map (Polynomial.mapRingHom φ)) = MvPolynomial.map φ (mvpolyPolyDef_1266 a N G) := by
    unfold mvpolyPolyDef_1266
    rw [Polynomial.sum_eq_of_subset (p := G.map (Polynomial.mapRingHom φ)) _ (fun _ => by simp)
      (Polynomial.support_map_subset _ _), Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.sum_eq_of_subset (p := (G.coeff i).map φ) _ (fun _ => by simp) (Polynomial.support_map_subset _ _),
      Polynomial.sum_def, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  fin_cases q
  · simp only [rho, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [key, map_rename]
  · simp [rho]

end Arithmetic2.IntegralPoints
