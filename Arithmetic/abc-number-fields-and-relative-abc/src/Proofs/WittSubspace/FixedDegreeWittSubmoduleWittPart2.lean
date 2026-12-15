import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2
import Proofs.WittSubspace.CoreArithmeticNs1322UniversalWittSubspaceMemPart2
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe
import Proofs.WittSubspace.CoreArithmeticNs1322Prime100Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V

section h_step_hyp_60312
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {κ S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
variable (p K) in
private def IsWittSubmoduleWittLePred (n : ℕ) (r : κ → WittVector p S) (w : ℝ) : Submodule K S :=
  (submoduleAbsDef_16 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

omit [CharP K p] in
private theorem witt_subspace_le_of_witt_lem_2 (n : ℕ) (r : κ → WittVector p S) (w w' : ℝ) :
    IsWittSubmoduleWittLePred p K n r w * IsWittSubmoduleWittLePred p K n r w' ≤ IsWittSubmoduleWittLePred p K n r (w + w') := by
  rw [Submodule.mul_le]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact ⟨P * Q, witt_subspace_mem_lem_150 hP hQ, by simp⟩

private theorem witt_subspace_mem_of_witt_lem_6 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S) :
    (1 : S) ∈ IsWittSubmoduleWittLePred p K n r 0 * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) 0 := by
  rw [← mul_one (1 : S)]
  refine Submodule.mul_mem_mul ⟨1, ?_, by simp⟩ (hL p K n Unit S fun _ => u).2.1
  rw [← MvPolynomial.C_1]
  exact Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_mem_lem_154 1 1

private theorem witt_subspace_mem_of_witt_lem_12 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w w' : ℝ} {s t : S} (hs : s ∈ IsWittSubmoduleWittLePred p K n r w * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) w)
    (ht : t ∈ IsWittSubmoduleWittLePred p K n r w' * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) w') :
    s * t ∈ IsWittSubmoduleWittLePred p K n r (w + w') * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) (w + w') := by
  have h := Submodule.mul_mem_mul hs ht
  rw [mul_mul_mul_comm] at h
  refine mul_le_mul' (witt_subspace_le_of_witt_lem_2 n r w w') ?_ h
  rw [Submodule.mul_le]
  intro y hy z hz
  exact (hL p K n Unit S fun _ => u).2.2.1 w w' y z hy hz

private theorem witt_subspace_mem_of_witt_lem_20 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w : ℝ} {s : S} (hs : s ∈ IsWittSubmoduleWittLePred p K n r w * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) w)
    (e : ℕ) :
    s ^ e ∈ IsWittSubmoduleWittLePred p K n r (e * w) * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) (e * w) := by
  induction e with
  | zero => simpa using witt_subspace_mem_of_witt_lem_6 hL n r u
  | succ e ih =>
    rw [pow_succ]
    have h := witt_subspace_mem_of_witt_lem_12 hL n r u ih hs
    rwa [show (e : ℝ) * w + w = ((e + 1 : ℕ) : ℝ) * w by push_cast; ring] at h

omit [CharP K p] in
private theorem witt_mvpoly_poly_eq_lem_28 (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {m j : ℕ}
    (hj : j ≤ m) :
    (r i * u).coeff j = MvPolynomial.eval₂Hom (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K (m + 1) Unit) i *
        WittVector.map MvPolynomial.C (threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) K ())).coeff j) := by
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K (m + 1) Unit) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.eval₂Hom_X' (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
          (⟨(i, k), hk'⟩ : ConvexMeasureNs106 fun _ : κ => m + 1)).symm
  have hU : ∀ k ≤ m, u.coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (WittVector.map MvPolynomial.C (threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) K ()))).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.eval₂Hom_C]
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.aeval_X (R := K) (fun v : ConvexMeasureNs106 (fun _ : Unit => m + 1) => u.coeff v.1.2)
      (⟨((), k), hk'⟩ : ConvexMeasureNs106 fun _ : Unit => m + 1)).symm
  rw [← WittVector.map_coeff, map_mul]
  refine WittJetPolynomials.witt_coeff_iff_lem_8.1 ?_ j hj
  rw [map_mul, map_mul, WittJetPolynomials.witt_coeff_iff_lem_8.2 hY, WittJetPolynomials.witt_coeff_iff_lem_8.2 hU]

omit [CharP K p] in
private theorem coeff_mem_lem_92 {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {j : ℕ}
    (hj : j < n) :
    (r i * u).coeff j ∈ IsWittSubmoduleWittLePred p K n r ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) *
      CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have IsConvexMeasureExistsPred82 : ∀ k < m + 1, (threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) K ()).coeff k ∈
      IsSubmoduleAbsLePred p _ K 1 (1 * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1))) := by
    intro k hk
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hk, ↓reduceDIte]
    refine supp_iff_lem_50.2 fun a ha => le_of_eq ?_
    rw [supp_iff_lem_32.1 (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.mvpoly_poly_supp_mem_lem_18 (p := p) (K := K) _) a ha]
    simp only [val_iff_lem_160]
    ring
  have h1 := (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_eq_lem_2854 (p := p) (K := K) (dep := fun _ : Unit => m + 1)
      (κ := κ) (m + 1) m 1
    (1 * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_mvpoly_eq_of_coeff_lem_2 m (ConvexMeasureNs106 fun _ : κ => m + 1) 1 1 _ IsConvexMeasureExistsPred82) j hj'
  have h2 := (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_eq_lem_3262 (p := p) (K := WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K (m + 1) Unit)
      (m + 1) m i).mul
    (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_prop_lem_48 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1))
      (threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) K ())) j hj'
  have e1 : 1 * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_iff_lem_52, e2] at h2
  have h_eq_hyp_8490 := Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.coeff_iff_of_mvpoly_poly_lem_2.1 h1
  rw [e1] at h_eq_hyp_8490
  rw [witt_mvpoly_poly_eq_lem_28 (K := K) r u i hj', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.mul_mem_mul_rev ⟨MvPolynomial.monomial a 1, supp_iff_lem_32.2 fun b hb => ?_, ?_⟩
      ⟨_, h_eq_hyp_8490 a, rfl⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact supp_iff_lem_32.1 h2 a ha
  · change MvPolynomial.aeval (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (MvPolynomial.monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem matrix_linear_mem_of_coeff_lem_12 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {n : ℕ} (r : κ → WittVector p S)
    (u : WittVector p S)
    (a : CombinatoricsGraphNs4 fun _ : κ => n) :
    ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial a 1) ∈
      IsWittSubmoduleWittLePred p K n r (deg_ne_lem p 1 a) * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) (deg_ne_lem p 1 a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simpa [deg_ne_lem] using witt_subspace_mem_of_witt_lem_6 hL n r u
  | single_add v e f _ _ ih =>
    rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have core_arithmetic_eq_lem_15176 : ev K (fun _ : κ => n) (fun i => r i * u)
        (MvPolynomial.monomial (Finsupp.single v e) 1) =
        (r v.1.1 * u).coeff v.1.2 ^ e := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      change MvPolynomial.aeval (fun v : ConvexMeasureNs106 (fun _ : κ => n) => (r v.1.1 * u).coeff v.1.2)
          (MvPolynomial.X v) ^ e = _
      rw [MvPolynomial.aeval_X]
    have h := witt_subspace_mem_of_witt_lem_12 hL n r u (witt_subspace_mem_of_witt_lem_20 hL n r u (coeff_mem_lem_92 r u v.1.1 v.2) e) ih
    rw [core_arithmetic_eq_lem_15176]
    have hd : deg_ne_lem p 1 (Finsupp.single v e + f) =
        e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) + deg_ne_lem p 1 f := by
      simp [deg_ne_lem, Finsupp.weight_single, val_iff_lem_160]
    rwa [hd]

end h_step_hyp_60312

theorem witt_subspace_le_lem_36 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η κ S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (r : κ → WittVector p S)
    (u : WittVector p S)
    {c : ℕ} (hu : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c u) (k : ℕ) :
    submodulePrimeDef_6 p K n k (fun i => r i * u) ≤
        submodulePrimeDef_6 p K n k r * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x ((c * k : ℕ) : ℝ) := by
  classical
  have hB : ∀ d : ℝ, d ≤ k →
      CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) d ≤ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x ((c * k : ℕ) : ℝ) := by
    intro d hd
    refine ((hL p K n Unit S fun _ => u).1 hd).trans ?_
    have h := (hL p K n η S x).2.2.2.2.2.2.2 Unit (fun _ => u) c k fun _ => hu
    simpa [Nat.cast_mul] using h
  have hA : ∀ d : ℝ, 1 ≤ d → d ≤ k → IsWittSubmoduleWittLePred p K n r d ≤ submodulePrimeDef_6 p K n k r := by
    intro d h1 h2
    refine Submodule.map_mono fun P hP => ⟨supp_iff_lem_72.2 fun a ha => ?_, supp_iff_lem_50.2 fun a ha => ?_⟩
    · rw [supp_iff_lem_32.1 hP a ha]; exact h1
    · rw [supp_iff_lem_32.1 hP a ha]; exact h2
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  have polynomial_rings_lt_lem_106 := supp_iff_lem_72.1 hP.1 a ha
  have matrix_linear_eq_lem_2406 := supp_iff_lem_50.1 hP.2 a ha
  exact Submodule.smul_mem _ _ (mul_le_mul' (hA _ polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406) (hB _ matrix_linear_eq_lem_2406) (matrix_linear_mem_of_coeff_lem_12 hL r u a))

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open Arithmetic2.V.WittSubspaceNs60 (specialize CoreArithmeticNs3336 WittSubspaceNs64 WittSubspaceStruct6)
open Arithmetic2.V.EffectiveForm (Bounded2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Fintype (card)
open Arithmetic2.AllDegreesForm
open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisHomogenizeNs (wittMvpolyPolyDef_44 artin_galois_eq_lem_1330 artin_galois_mem_lem_290 artin_galois_le_lem_1382
  witt_subspace_mem_lem_182 artin_galois_mem_lem_1048)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def injCoeffAbsDef_2 (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S :=
  w.coeff 0 ^ p ^ (n - 1)

private def injAbsDef_4 (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem inj_prop_lem_14 (j : μ) (f : φ) (b : Bool) :
    Function.Injective (injAbsDef_4 (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [injAbsDef_4]

private def IsMatrixEqPred40 (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → MatrixLinearNs166 (AlgClosureLoc6 p) n (Option ζ)) :
    MatrixLinearNs166 (AlgClosureLoc6 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ) :=
  ∑ f, wittMvpolyPolyDef_44 p (AlgClosureLoc6 p) n (.inl (.inr (j, .inl (f, c)))) * pull p (AlgClosureLoc6 p) n
      (injAbsDef_4 j f b) (R' f)

theorem witt_subspace_mem_of_prime_lem_40 (val_fld_5316 : WittSubspaceNs48.IsWittPrimeCoeffExistsPred2) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → MatrixLinearNs166 (AlgClosureLoc6 p) n ζ) (hR : ∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 k)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧
        τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : MatrixLinearNs166 (AlgClosureLoc6 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ),
      P ∈ IsSubmoduleAbsLePred p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ IsSubmoduleAbsLePred p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ IsSubmoduleAbsLePred p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CharP S p] (x : ArtinGaloisNs1088 p ((Option ι ⊕ μ ×
          (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
            x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (AlgClosureLoc6 p) _ x P = injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inr 1)))) * ∑ f,
            injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (Z f) (R f) ∧
        ev (AlgClosureLoc6 p) _ x Q = ∑ f, injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 3))))) *
            injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (Z f) (R f) +
          injCoeffAbsDef_2 p n (x (.inr (j, none))) * ∑ f, injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (Z f) (R f) := by
  have hpf : InjStruct36 p (AlgClosureLoc6 p) n := Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.prime_prop_lem_34 p (AlgClosureLoc6 p) n
  choose R' hR' using fun f => val_fld_5316 p (AlgClosureLoc6 p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_40426 : ∀ f b, pull p (AlgClosureLoc6 p) n (injAbsDef_4 (ι := ι) j f b) (R' f) ∈ IsSubmoduleAbsLePred p _ _ 1
      ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (inj_prop_lem_14 j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (hR' f).1)
  have h_step_hyp_44948 : ∀ c b, IsMatrixEqPred40 (ι := ι) p n j c b R' ∈ IsSubmoduleAbsLePred p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) :=
      fun c b =>
    Submodule.sum_mem _ fun f _ => witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_40426 f b)
  have h_step_hyp_9314 : ∀ f, pull p (AlgClosureLoc6 p) n (injAbsDef_4 (ι := ι) j f true) (R' f) ∈
      IsSubmoduleAbsLePred p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (inj_prop_lem_14 j f true)).1 τ _ _ (artin_galois_mem_lem_1048 (fun o => by
      cases o with
      | none => simpa [injAbsDef_4] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have zmodDef_48 : ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CharP S p]
      (x : ArtinGaloisNs1088 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (AlgClosureLoc6 p) _ x (pull p (AlgClosureLoc6 p) n (injAbsDef_4 j f b) (R' f)) =
        injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (inj_prop_lem_14 j f b)).2.2.1 S x]
    have he : x ∘ injAbsDef_4 j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [injAbsDef_4]
      | some i => simp only [Function.comp_apply, injAbsDef_4, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have h_step_hyp_31774 : ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CharP S p]
      (x : ArtinGaloisNs1088 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (AlgClosureLoc6 p) _ x (IsMatrixEqPred40 p n j c b R') = ∑ f,
          injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, c))))) *
        injCoeffAbsDef_2 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (AlgClosureLoc6 p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [IsMatrixEqPred40, map_sum, map_mul, artin_galois_eq_lem_1330 hn, zmodDef_48 S x Z hx, mul_assoc]
    rfl
  refine ⟨wittMvpolyPolyDef_44 p (AlgClosureLoc6 p) n (.inl (.inr (j, .inr 1))) * IsMatrixEqPred40 p n j 2 true R',
    IsMatrixEqPred40 p n j 3 false R' + wittMvpolyPolyDef_44 p (AlgClosureLoc6 p) n (.inr (j, none)) * IsMatrixEqPred40 p n j 2 true R', ?_,
        ?_, ?_, ?_⟩
  · refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_mem_lem_290 hn τ _) (Submodule.sum_mem _ fun f _ =>
      witt_subspace_mem_lem_190 (witt_subspace_mem_lem_182 (artin_galois_mem_lem_290 hn τ _) (hτ.2 f).2.1) (h_step_hyp_9314 f))) (le_of_eq ?_)
    ring
  · exact witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_44948 2 true)) (by push_cast; linarith)
  · exact add_mem (witt_subspace_mem_lem_182 (h_step_hyp_44948 3 false) (by push_cast; linarith))
      (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_44948 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := h_step_hyp_31774 S x Z hx 2 true
    have h0 := h_step_hyp_31774 S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, artin_galois_eq_lem_1330 hn, h1]
      rfl
    · rw [map_add, map_mul, artin_galois_eq_lem_1330 hn, h1, h0]
      rfl

end Arithmetic2.FixedDegree

end
