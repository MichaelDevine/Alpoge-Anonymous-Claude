import Proofs.WittSubspace.WittSubspaceNs1056MatrixLinear134
import Proofs.PolynomialRings.PolynomialRingsNs940MvpolyPolyExists

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (mvpoly_poly_eq_lem_1514)

namespace PolynomialRingsNs166

variable {K : Type} [Field K] {d r : ℕ}

theorem tot_deg_le_of_mvpoly_poly_lem_86 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem tot_deg_sum_le_of_mvpoly_poly_lem_14 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem mvpoly_poly_tot_deg_eq_zero_lem_2 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def mvpolyPolyDef_268 (r : ℕ) (i : Fin d) : Fin 2 → CoreArithmeticNs2806 r × Fin d :=
  ![(CoreArithmeticNs2806.mvpolyPolyDerivDef, i), (CoreArithmeticNs2806.coreArithmeticDef_472, i)]

def mvpolyPolyMvpolyDef_272 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  rename (Equiv.swap (0 : Fin 2) 1) h

theorem mvpoly_poly_ne_zero_lem_182 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvpolyPolyMvpolyDef_272 h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1000 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvpolyPolyMvpolyDef_272 h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem polynomial_rings_eq_of_mvpoly_poly_lem_40 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (mvpolyPolyDef_268 r i) (mvpolyPolyMvpolyDef_272 (h i)) = mvpolyPolyMvpolyDef_162 K d r h i := by
  have e : (rename (mvpolyPolyDef_268 r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (CoreArithmeticNs2806.coreArithmeticDef_472, i), X (CoreArithmeticNs2806.mvpolyPolyDerivDef, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [mvpolyPolyDef_268]
  exact DFunLike.congr_fun e (h i)

def mvpolyPolyDef_320 (r : ℕ) (i : Fin d) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  X (CoreArithmeticNs2806.wittSubspaceDef_140, i) * X (CoreArithmeticNs2806.coreArithmeticDef_472, i) + X (CoreArithmeticNs2806.wittSubspaceDef_288, i) * X (CoreArithmeticNs2806.mvpolyPolyDerivDef, i)

def mvpolyPolyDef_492 (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  X (CoreArithmeticNs2806.wittSubspaceDef_140, i) ^ k * X (CoreArithmeticNs2806.wittSubspaceDef_288, i) ^ (G - k) *
      (G.choose k : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K)

def mvpolyPolySumDef_40 (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  ∑ j ∈ Finset.range G, mvpolyPolyDef_320 r i ^ j * C c ^ (G - 1 - j)

theorem polynomial_rings_prop_lem_380 (i : Fin d) :
    (mvpolyPolyDef_320 (K := K) r i).totalDegree ≤ 2 := by
  unfold mvpolyPolyDef_320
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem polynomial_rings_prop_lem_1252 (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (mvpolyPolyDef_492 (K := K) r i G k).totalDegree ≤ G := by
  unfold mvpolyPolyDef_492
  have h1 := totalDegree_mul (X (CoreArithmeticNs2806.wittSubspaceDef_140, i) ^ k * X (CoreArithmeticNs2806.wittSubspaceDef_288, i) ^ (G - k) :
    MvPolynomial (CoreArithmeticNs2806 r × Fin d) K) (G.choose k : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K)
  have h2 := totalDegree_mul (X (CoreArithmeticNs2806.wittSubspaceDef_140, i) ^ k : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K)
    (X (CoreArithmeticNs2806.wittSubspaceDef_288, i) ^ (G - k))
  rw [mvpoly_poly_tot_deg_eq_zero_lem_2] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem tot_deg_le_lem_188 (i : Fin d) (c : K) (G : ℕ) :
    (mvpolyPolySumDef_40 r i c G).totalDegree ≤ 2 * G := by
  refine tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (mvpolyPolyDef_320 (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (mvpolyPolyDef_320 (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (polynomial_rings_prop_lem_380 (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem mvpoly_poly_tot_deg_le_lem_80 (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d)
    (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      mvpolyPolyMvpolyDef_162 K d r h i * Q₁ + X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ G * Q₂ =
        X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ δ * mvpolyPolyDef_320 r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = mvpolyPolyMvpolyDef_272 (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul
            (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := mvpoly_poly_eq_lem_1514 (mvpoly_poly_ne_zero_lem_182 h0) (polynomial_rings_prop_of_mvpoly_poly_lem_1000 hh) hF
          (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvpolyPolyDef_492 r i G k * rename (mvpolyPolyDef_268 r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvpolyPolyDef_492 r i G k * rename (mvpolyPolyDef_268 r i) (q₂ k), ?_, ?_, ?_⟩
  · refine tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (polynomial_rings_prop_lem_1252 i hk')
      ((totalDegree_rename_le _ _).trans (tot_deg_le_of_mvpoly_poly_lem_86 (h₁ k)))).trans
          (by omega))
  · refine tot_deg_sum_le_of_mvpoly_poly_lem_14 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (polynomial_rings_prop_lem_1252 i hk')
      ((totalDegree_rename_le _ _).trans (tot_deg_le_of_mvpoly_poly_lem_86 (h₂ k)))).trans
          (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvpolyPolyDef_320, add_pow,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have mvpolyPolyDef_862 := congrArg (rename (mvpolyPolyDef_268 r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have linear_recurrence_eq_lem_96 : mvpolyPolyDef_268 r i 0 = (CoreArithmeticNs2806.mvpolyPolyDerivDef, i) := rfl
    have f1 : mvpolyPolyDef_268 r i 1 = (CoreArithmeticNs2806.coreArithmeticDef_472, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, polynomial_rings_eq_of_mvpoly_poly_lem_40, linear_recurrence_eq_lem_96, f1] at mvpolyPolyDef_862
    unfold mvpolyPolyDef_492
    simp only [mul_pow]
    linear_combination (-(X (CoreArithmeticNs2806.wittSubspaceDef_140, i) ^ k * X (CoreArithmeticNs2806.wittSubspaceDef_288, i) ^ (G - k) *
      (G.choose k : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K))) * mvpolyPolyDef_862

end PolynomialRingsNs166

open PolynomialRingsNs166 in
theorem polynomial_rings_eq_lem_1534 : PolynomialRingsNs166 := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := mvpoly_poly_tot_deg_le_lem_80 (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ δ i * mvpolyPolySumDef_40 r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ δ i : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K)
      (mvpolyPolySumDef_40 r i c G)
    have := tot_deg_le_lem_188 (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : mvpolyPolySumDef_40 r i c G * (mvpolyPolyDef_320 r i - C c) = mvpolyPolyDef_320 r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : mvpolyPolyDef_144 K d r c i = mvpolyPolyDef_320 r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K) * hsum + X
        (CoreArithmeticNs2806.coreArithmeticDef_472, i) ^ δ i * hg

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace WittSubspaceNs294

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def primeDef_130 (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2724 (σ : ℤ) (t : Fin 3) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) (if t = 1 then 0 else σ) m
        (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < primeDef_54 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K t).coeff j = X w := by
    rw [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * primeDef_130 p m w := by
    by_cases ht : t = 1 <;> simp [primeDef_130, w, ht]
  rw [hc, hw]
  exact WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (fun v => σ * primeDef_130 p m v) w

private theorem witt_eq_lem_8 (σ : ℤ) (θ : WittVector p K) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) 0 m
        (WittVector.map (C : K →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _

private theorem witt_subspace_eq_of_witt_lem_60 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v) σ m (coreArithmeticDef_2142 p K m θ e i) := by
  have h0 := witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) σ 0
  have h1 := witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) σ 1
  have h2 := witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((witt_eq_lem_8 σ θ).mul h0).core_arithmetic_eq_lem_216 (zero_add σ)
  have hl := ((h1.pow e).mul h2).core_arithmetic_eq_lem_216 (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem sum_eq_of_witt_supp_lem {θ : WittVector p K} {e : ℕ} {a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} {c : K}
    {b : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))} (hb : b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (monomial a c)).support) :
    Finsupp.weight (primeDef_130 p m) b = ∑ i, (absDef_436 p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (primeDef_130 p m) b ≤ σ * ∑ i, (absDef_436 p a i : ℤ) := by
    intro σ
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev K _ (coreArithmeticDef_2142 p K m θ e) (monomial a c) ∈
        (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v).F (σ * ∑ i, (absDef_436 p a i : ℤ)) := by
      refine witt_subspace_mem_of_mono_supp_lem (K := K) (dep := primeDef_54 2 (m + 1)) (WittJetPolynomials.mvpolyPolyDef_300 K fun v => σ * primeDef_130 p m v)
          (WittJetPolynomials.mono_mem_lem_14 _)
        (fun c => ?_) (z := coreArithmeticDef_2142 p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c
      · exact witt_subspace_eq_of_witt_lem_60 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 matrix_linear_eq_of_mvpoly_poly_lem_12 b hb
    have hσ : Finsupp.weight (fun v => σ * primeDef_130 p m v) b = σ * Finsupp.weight (primeDef_130 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem sum_eq_lem_1044 (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a = ∑ i, absDef_436 p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [absDef_436]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [absDef_436]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [absDef_436, primeDef_202, Finsupp.weight_single]
    · intro i _ hi
      simp [absDef_436, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem supp_exists_of_witt_lem {θ : WittVector p K} {e : ℕ} {I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))}
    {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} {b : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))}
    (hb : b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a : ℤ) =
      Finsupp.weight (primeDef_130 p m) b + Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h_step_hyp_57022⟩ := supp_exists_lem_6 ha'
  refine ⟨a, ha, ?_⟩
  rw [sum_eq_of_witt_supp_lem hb', sum_eq_lem_1044, sum_eq_lem_1044, h_step_hyp_57022]
  simp [Finset.sum_add_distrib]

private theorem witt_subspace_mem_of_witt_supp_lem {θ : WittVector p K} {e : ℕ} {g : ℝ}
    {P P' : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ wittSubmoduleWittDef p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a ≠ N) :
    P ∈ wittSubmoduleWittDef p K m θ e g := by
  simp only [wittSubmoduleWittDef, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ (b (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ (b (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (coreArithmeticDef_2142 p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := supp_exists_of_witt_lem hb
    obtain ⟨a', ha', hd'⟩ := supp_exists_of_witt_lem hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end WittSubspaceNs294

open WittSubspaceNs294 in
theorem witt_subspace_eq_lem_2402 : WittSubspaceNs294 := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (primeDef_202 p (primeDef_54 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a = N ∧
      a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have h_prod_mem_hyp_4 : ∀ a ∈ (P - P₁).support, Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a ≠ N :=
      fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [IsWittSubmoduleWittLePred2, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨supp_iff_lem_50.2 fun a ha => supp_iff_lem_50.1 h.1 a (hsupp a ha).2, fun v e he matrix_linear_eq_lem_4016 => ?_⟩
  refine witt_subspace_mem_of_witt_supp_lem (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_prod_mem_hyp_4
  rw [add_sub_cancel]
  exact h.2 v e he matrix_linear_eq_lem_4016

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end
