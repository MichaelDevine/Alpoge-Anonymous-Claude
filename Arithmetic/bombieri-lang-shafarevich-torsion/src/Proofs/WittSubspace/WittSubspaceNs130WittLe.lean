import Proofs.WittSubspace.WittSubspaceNs130HelpersWittSubspaceMem
import Proofs.WittSubspace.WittSubspaceNs130WittSubspaceEqPart2
import Proofs.WittSubspace.CoreArithmeticNs1322MatrixLinearLe

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

private def IsWittLePred : WittVector p (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) := wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (threeSiteGhzOrWittVar p (fun _ : α => D.n) (AlgClosureLoc6 p)) D.den

private theorem matrix_linear_mem_lem_974 {Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α} {γ γ' : ℝ} (h : Q ∈ IsSubmoduleAbsLePred p (fun _ : α => D.n) (AlgClosureLoc6 p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p (fun _ : α => D.n) (AlgClosureLoc6 p) 1 γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hle

private theorem witt_subspace_eq_lem_202 : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.core_arithmetic_le_lem_538]

private theorem witt_subspace_ne_zero_lem_40 (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n = (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.witt_subspace_eq_lem_202, pow_succ, mul_div_mul_right _ _ hp]

private theorem coeff_mem_lem_186 {j : ℕ} (hj : j < D.n) :
    D.IsWittLePred.coeff j ∈ IsSubmoduleAbsLePred p (fun _ : α => D.n) (AlgClosureLoc6 p) 1 (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.mono_prop_lem_12 p (AlgClosureLoc6 p) D.n (ι := α) 1 hu
  have hK := Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_mem_lem_340 p (AlgClosureLoc6 p) D.n (ι := α) 1 (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, WittJetPolynomials.LinearRecurrenceNs54 (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.wittSubspaceDef_974 p (AlgClosureLoc6 p) D.n 1 (1 * p / (p : ℝ) ^ D.n)) 1 j
      (threeSiteGhzOrWittVar p (fun _ : α => D.n) (AlgClosureLoc6 p) a) :=
    fun a => Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_eq_lem_374 p (AlgClosureLoc6 p) D.n (fun _ => le_rfl) a hj
  have hD := Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_prop_of_mvpoly_lem p (AlgClosureLoc6 p) hm hK zero_le_one huni D.tot_deg_le_fld_6
  have h : D.IsWittLePred.coeff j ∈
      IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) := hD j le_rfl
  refine D.matrix_linear_mem_lem_974 h (le_of_eq ?_)
  push_cast
  ring

private theorem coeff_mem_lem_24 :
    D.IsWittLePred.coeff 0 ∈ IsSubmoduleAbsLePred p (fun _ : α => D.n) (AlgClosureLoc6 p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.matrix_linear_mem_lem_974 (D.coeff_mem_lem_186 D.core_arithmetic_le_lem_538) (le_of_eq ?_)
  rw [mul_div_assoc, D.witt_subspace_ne_zero_lem_40 0, pow_zero, mul_one_div]

private theorem witt_eq_lem_198 :
    wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 D.den = WittVector.map (algebraMap _ D.Field) D.IsWittLePred := by
  have mvpoly_poly_coeff_eq_lem_106 : (WittVector.map (algebraMap (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field)).comp
      (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (threeSiteGhzOrWittVar p (fun _ : α => D.n) (AlgClosureLoc6 p))) = wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 := by
    rw [wittMvpolyPolyDef_6, comp_eval₂Hom, wittMvpolyPolyDef_6]
    congr 1
  rw [← mvpoly_poly_coeff_eq_lem_106]
  rfl

private theorem witt_coeff_ne_zero_lem_2 : D.IsWittLePred.coeff 0 ≠ 0 := by
  intro h
  apply D.witt_prime_coeff_ne_zero_lem
  have matrix_linear_exists_lem_288 : (D.core_arithmetic_nonempty_lem ∘ Sum.inl : α → WittVector p D.Field) = D.wittDef_108 := rfl
  rw [matrix_linear_exists_lem_288, D.witt_eq_lem_198, WittVector.map_coeff, h, map_zero]

private theorem coeff_exists_lem_44 {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : α => D.n) (AlgClosureLoc6 p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.IsWittLePred.coeff 0 ^ (D.n * p ^ j)) * D.wittDef_94.coeff j = algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.IsWittLePred * D.wittDef_94 = 1 := by
    rw [← D.witt_eq_lem_198]
    exact D.witt_subspace_eq_lem_1422
  exact witt_subspace_prop_of_prime_lem p (AlgClosureLoc6 p) D.n D.N D.IsWittLePred D.core_arithmetic_le_lem_538 D.witt_coeff_ne_zero_lem_2 (fun j hj => D.coeff_mem_lem_186 hj)
    D.wittDef_94 hE j hj

private def MatrixLinearNs1182 (e : ℕ) : Submodule (AlgClosureLoc6 p) D.Field where
  carrier := {y | ∃ Q ∈ IsSubmoduleAbsLePred p (fun _ : α => D.n) (AlgClosureLoc6 p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
    algebraMap _ D.Field Q = algebraMap _ D.Field (D.IsWittLePred.coeff 0) ^ (D.n * e) * y}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y z ⟨Q, hQ, hy⟩ ⟨Q', hQ', hz⟩
    exact ⟨Q + Q', Submodule.add_mem _ hQ hQ', by rw [map_add, hy, hz, mul_add]⟩
  smul_mem' := by
    rintro c y ⟨Q, hQ, hy⟩
    refine ⟨c • Q, Submodule.smul_mem _ c hQ, ?_⟩
    simp only [Algebra.smul_def]
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply]
    ring

private theorem coeff_iff_lem_90 {e : ℕ} {y : D.Field} : y ∈ D.MatrixLinearNs1182 e ↔
    ∃ Q ∈ IsSubmoduleAbsLePred p (fun _ : α => D.n) (AlgClosureLoc6 p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.IsWittLePred.coeff 0) ^ (D.n * e) * y := Iff.rfl

private theorem witt_subspace_le_lem_706 {e e' : ℕ} (h : e ≤ e') : D.MatrixLinearNs1182 e ≤ D.MatrixLinearNs1182 e' := by
  intro y hy
  obtain ⟨Q, hQ, h_step_hyp_38968⟩ := D.coeff_iff_lem_90.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.coeff_iff_lem_90.2 ⟨Q * D.IsWittLePred.coeff 0 ^ (D.n * k),
    D.matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 hQ (abs_mem_lem_232 D.coeff_mem_lem_24 _)) ?_, ?_⟩
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) * (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, h_step_hyp_38968, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring

private theorem witt_subspace_mem_lem_348 {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.MatrixLinearNs1182 e) (hz : z ∈ D.MatrixLinearNs1182 e') : y * z ∈ D.MatrixLinearNs1182 (e + e') := by
  obtain ⟨Q, hQ, h_step_hyp_38968⟩ := D.coeff_iff_lem_90.1 hy
  obtain ⟨Q', hQ', hQz⟩ := D.coeff_iff_lem_90.1 hz
  refine D.coeff_iff_lem_90.2 ⟨Q * Q', D.matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 hQ hQ') (le_of_eq ?_), ?_⟩
  · push_cast
    ring
  · rw [map_mul, h_step_hyp_38968, hQz, mul_add, pow_add]
    ring

private theorem witt_subspace_mem_lem_40 : (1 : D.Field) ∈ D.MatrixLinearNs1182 0 := by
  have h := Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.prime_supp_coeff_mem_lem p (AlgClosureLoc6 p) (dep := fun _ : α => D.n) 1 (1 : AlgClosureLoc6 p)
  rw [C_1] at h
  exact D.coeff_iff_lem_90.2 ⟨1, D.matrix_linear_mem_lem_974 h (le_of_eq (by simp)), by simp⟩

private theorem coeff_abs_lt_lem {e : ℕ} {y : D.Field} (hy : y ∈ D.MatrixLinearNs1182 e) (k : ℕ) : y ^ k ∈ D.MatrixLinearNs1182 (k * e) := by
  induction k with
  | zero => simpa using D.witt_subspace_mem_lem_40
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.witt_subspace_mem_lem_348 ih hy

private theorem coeff_lt_lem_64 (a : α) {j : ℕ} (hj : j < D.n) : (D.wittDef_108 a).coeff j ∈ D.MatrixLinearNs1182 (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (threeSiteGhzOrWittVar p (fun _ : α => D.n) (AlgClosureLoc6 p) a).coeff j ∈
      IsSubmoduleAbsLePred p (fun _ : α => D.n) (AlgClosureLoc6 p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
    Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_eq_lem_374 p (AlgClosureLoc6 p) D.n (τ := 1) (t₀ := 1) (fun _ => le_rfl) a hj j le_rfl
  refine D.coeff_iff_lem_90.2 ⟨(threeSiteGhzOrWittVar p (fun _ : α => D.n) (AlgClosureLoc6 p) a).coeff j * D.IsWittLePred.coeff 0 ^ (D.n * p ^ j),
    D.matrix_linear_mem_lem_974 (witt_subspace_mem_lem_190 hX (abs_mem_lem_232 D.coeff_mem_lem_24 _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) = (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
      rw [← D.witt_subspace_ne_zero_lem_40 j]
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  · rw [map_mul, map_pow, mul_comm]
    rfl

private theorem coeff_mem_lem_4 {j : ℕ} (hj : j < D.n) : D.wittDef_94.coeff j ∈ D.MatrixLinearNs1182 (p ^ j) := by
  obtain ⟨B, hB, h_step_hyp_35208⟩ := D.coeff_exists_lem_44 hj
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.coeff_iff_lem_90.2 ⟨B, D.matrix_linear_mem_lem_974 hB ?_, by rw [← h_step_hyp_35208, map_pow]⟩
  rw [mul_div_assoc, D.witt_subspace_ne_zero_lem_40 j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j]

private theorem coeff_mem_lem_78 (v : ConvexMeasureNs106 fun _ : Option α => D.n) :
    ((fun o : Option α => o.elim D.wittDef_94 D.wittDef_108) v.1.1).coeff v.1.2 ∈ D.MatrixLinearNs1182 (p ^ v.1.2) := by
  obtain ⟨⟨o, j⟩, hj⟩ := v
  cases o with
  | none => exact D.coeff_mem_lem_4 hj
  | some a => exact D.coeff_lt_lem_64 a hj

private theorem witt_subspace_mem_lem_30 (m : CombinatoricsGraphNs4 fun _ : Option α => D.n) :
    ev (AlgClosureLoc6 p) _ (fun o : Option α => o.elim D.wittDef_94 D.wittDef_108) (monomial m (1 : AlgClosureLoc6 p)) ∈
      D.MatrixLinearNs1182 (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : Option α => D.n) => p ^ v.1.2) m) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · rw [monomial_zero', C_1, map_one, map_zero]
    exact D.witt_subspace_mem_lem_40
  · intro f g hf hg
    rw [← mul_one (1 : AlgClosureLoc6 p), ← monomial_mul_monomial, map_mul, map_add]
    exact D.witt_subspace_mem_lem_348 hf hg
  · intro v k
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    have h : ev (AlgClosureLoc6 p) _ (fun o : Option α => o.elim D.wittDef_94 D.wittDef_108) (X v) =
        ((fun o : Option α => o.elim D.wittDef_94 D.wittDef_108) v.1.1).coeff v.1.2 := by
      rw [ev, aeval_X]
    rw [h]
    exact D.coeff_abs_lt_lem (D.coeff_mem_lem_78 v) k

private theorem supp_sum_mem_lem_48 (m : CombinatoricsGraphNs4 fun _ : Option α => D.n) :
    deg_ne_lem p 1 m = (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) / (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [deg_ne_lem]
  · intro f g hf hg
    rw [deg_ne_lem, map_add, ← deg_ne_lem, ← deg_ne_lem, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [deg_ne_lem, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, val_iff_lem_160,
      Nat.cast_mul, Nat.cast_pow, D.witt_subspace_ne_zero_lem_40 v.1.2]
    ring

theorem mvpoly_poly_exists_of_coeff_lem {b : ℕ} {y : D.Field} (hy : y ∈ D.submodule_abs_le_of_matrix_lem b) :
    ∃ Q ∈ IsSubmoduleAbsLePred p (fun _ : α => D.n) (AlgClosureLoc6 p) 1 ((D.n * D.N + 1) * b : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_80 ^ (D.n * b) * y := by
  obtain ⟨F, hF, h_lt_hyp_644⟩ := Submodule.mem_map.1 hy
  rw [AlgHom.toLinearMap_apply] at h_lt_hyp_644
  subst h_lt_hyp_644
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hmem : ev (AlgClosureLoc6 p) _ (fun o : Option α => o.elim D.wittDef_94 D.wittDef_108) F ∈ D.MatrixLinearNs1182 (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m (1 : AlgClosureLoc6 p) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ (D.witt_subspace_le_lem_706 ?_ (D.witt_subspace_mem_lem_30 m))
    have h1 := supp_iff_lem_50.1 hF m hm
    rw [D.supp_sum_mem_lem_48 m, div_le_iff₀ hs] at h1
    exact_mod_cast h1
  obtain ⟨Q, hQ, h_step_hyp_38968⟩ := D.coeff_iff_lem_90.1 hmem
  refine ⟨Q, D.matrix_linear_mem_lem_974 hQ (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · rw [h_step_hyp_38968, show D.coeffDef_80 = D.IsWittLePred.coeff 0 ^ p ^ (D.n - 1) from rfl, map_pow, ← pow_mul]
    congr 2
    ring

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130
