import Proofs.WittSubspace.WittSubspaceNs130Data2Part2
import Proofs.WittSubspace.WittSubspaceNs130HelpersTotDegMem
import Proofs.WittSubspace.WittSubspaceNs130WittLePart2

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace MatrixLinearNs348
open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_mem_lem_518 {ι : Type} {n : ℕ} (hn : 0 < n) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (AlgClosureLoc6 p) (X l) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using tot_deg_mem_of_mvpoly_poly_lem (p := p) (K := AlgClosureLoc6 p) m
      (X l : MvPolynomial ι (AlgClosureLoc6 p)) 1 1 zero_le_one
    fun _ _ => le_rfl

theorem coeff_mem_of_mvpoly_poly_lem_12 {α : Type} {n N : ℕ} (hn : 0 < n) (den : MvPolynomial α (WittSubspaceNs46 p))
    (hN : den.totalDegree ≤ N) :
    (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (threeSiteGhzOrWittVar p (fun _ : α => n) (AlgClosureLoc6 p)) den).coeff 0 ^ p ^ (n - 1) ∈
      IsSubmoduleAbsLePred p (fun _ : α => n) (AlgClosureLoc6 p) 1 N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_eq_of_mvpoly_lem_24 (p := p) (K := AlgClosureLoc6 p) m (id : α → α) den
  rw [rename_id, coeff_eq_of_witt_lem_68] at h
  rw [Nat.add_sub_cancel, wittMvpolyPolyDef_6, MvPolynomial.algebraMap_eq, coe_eval₂Hom]
  simp only [id_eq, AlgHom.id_apply] at h
  rw [h]
  refine Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182
      (tot_deg_mem_of_mvpoly_poly_lem (p := p) (K := AlgClosureLoc6 p) m
    (map (wittCoeffDef_6 (AlgClosureLoc6 p) m) den) 1 1 zero_le_one fun _ _ => le_rfl) ?_
  rw [one_mul]
  exact_mod_cast (tot_deg_le_of_mvpoly_poly_lem_326 _ den).trans hN

theorem matrix_linear_mem_lem_956 {ι : Type} {n : ℕ} {ω : ι → ℝ} {t₀ c : ℝ} {A : MatrixLinearNs166 (AlgClosureLoc6 p) n ι} (h₀ : 0 ≤ t₀)
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c) : A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (t₀ * c) := by
  refine supp_iff_lem_50.2 fun a ha => (sum_le_lem_1482 hω a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h a ha) h₀)
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

end MatrixLinearNs348

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344 (matrix_linear_mem_of_submodule_lem_132 matrix_linear_mem_of_submodule_lem_104 witt_subspace_mem_lem_580)
open Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204 (witt_subspace_mem_lem_182 prod_mem_lem_110)

private theorem submodule_abs_prod_mem_lem {w : ℝ} : ∀ {L : ℕ} (x : Fin L → MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)),
    (∀ i, D.submoduleDef_28 (x i) ∈ D.submodule_abs_le_of_matrix_lem w) → D.submoduleDef_28 (∏ i, x i) ∈ D.submodule_abs_le_of_matrix_lem (L * w)
  | 0, _, _ => by simpa using D.witt_subspace_le_lem_1236
  | L + 1, x, hx => by
    rw [Fin.prod_univ_succ, map_mul]
    refine D.matrix_linear_le_lem_10 (le_of_eq (by push_cast; ring))
        (D.witt_submodule_le_lem _ _ (Submodule.mul_mem_mul (hx 0)
      (submodule_abs_prod_mem_lem (fun i => x i.succ) fun i => hx i.succ)))

private theorem matrix_linear_mem_of_submodule_lem_52 {M : Submodule (AlgClosureLoc6 p) D.Field} {a b : ℝ} {x y : D.Field}
    (hx : x ∈ M * D.submodule_abs_le_of_matrix_lem a)
    (hy : y ∈ D.submodule_abs_le_of_matrix_lem b) : x * y ∈ M * D.submodule_abs_le_of_matrix_lem (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact (mul_le_mul' le_rfl (D.witt_submodule_le_lem a b) : _ ≤ _) h

private theorem matrix_linear_mem_of_submodule_lem_58 {M : Submodule (AlgClosureLoc6 p) D.Field} {m : ℕ} {a b : ℝ}
    {x y : D.Field}
    (hx : x ∈ M * D.submodule_abs_le_of_matrix_lem a) (hy : y ∈ M ^ m * D.submodule_abs_le_of_matrix_lem b) : x * y ∈ M ^ (m + 1) * D.submodule_abs_le_of_matrix_lem (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm, ← pow_succ'] at h
  exact (mul_le_mul' le_rfl (D.witt_submodule_le_lem a b) : _ ≤ _) h

private theorem matrix_linear_prop_of_submodule_abs_lem_4 {M : Submodule (AlgClosureLoc6 p) D.Field} {c : ℝ} (h : M ≤ D.submodule_abs_le_of_matrix_lem c) :
    ∀ m : ℕ, M ^ m ≤ D.submodule_abs_le_of_matrix_lem (m * c)
  | 0 => by simpa using Submodule.one_le.2 D.witt_subspace_le_lem_1236
  | m + 1 => by
    rw [pow_succ]
    exact (mul_le_mul' (matrix_linear_prop_of_submodule_abs_lem_4 h m) h).trans ((D.witt_submodule_le_lem _ _).trans
      (D.matrix_linear_le_lem_10 (le_of_eq (by push_cast; ring))))

private theorem matrix_linear_exists_of_submodule_lem_36 (M : Submodule (AlgClosureLoc6 p) D.Field) {k w : ℝ} (u : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β))
    (hu : u ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 1) : ∀ (L : ℕ) (r v : Fin L → MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)),
    (∀ i, r i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k) → (∀ i, v i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (k + 1)) →
    (∀ i, D.submoduleDef_28 (u * r i + v i) ∈ D.submodule_abs_le_of_matrix_lem w) → (∀ i, D.submoduleDef_28 (u * r i) ∈ D.submodule_abs_le_of_matrix_lem w) →
    (∀ i, D.submoduleDef_28 (v i) ∈ M * D.submodule_abs_le_of_matrix_lem w) → ∀ e m : ℕ, e + m = L →
    ∃ W ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (L * (k + 1) - e),
      D.submoduleDef_28 (∏ i, (u * r i + v i) - u ^ e * W) ∈ M ^ m * D.submodule_abs_le_of_matrix_lem (L * w) := by
  intro L
  induction L with
  | zero =>
    intro r v _ _ _ _ _ e m h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ m = 0 := by omega
    exact ⟨1, witt_subspace_mem_lem_580 (by simp), by simp⟩
  | succ L ih =>
    intro r v hr core_arithmetic_eq_lem_15176 hx complex_analytic_ne_zero_lem_68 h_eq_hyp_2232 e m h
    have hx' : ∀ i, u * r i + v i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (k + 1) := fun i =>
      add_mem (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hu (hr i)) (by linarith)) (core_arithmetic_eq_lem_15176 i)
    rcases e with _ | e
    · refine ⟨∏ i, (u * r i + v i), ?_, by simp⟩
      have := prod_mem_lem_110 (fun i => u * r i + v i) hx'
      simpa using this
    rcases m with _ | m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero, pow_zero, one_mul]
      exact D.submodule_abs_prod_mem_lem _ hx
    obtain ⟨W₁, hW₁, h₁⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => core_arithmetic_eq_lem_15176 _)
      (fun i => hx _) (fun i => complex_analytic_ne_zero_lem_68 _) (fun i => h_eq_hyp_2232 _) e (m + 1) (by omega)
    obtain ⟨W₂, hW₂, h₂⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => core_arithmetic_eq_lem_15176 _)
      (fun i => hx _) (fun i => complex_analytic_ne_zero_lem_68 _) (fun i => h_eq_hyp_2232 _) (e + 1) m (by omega)
    refine ⟨r 0 * W₁ + v 0 * W₂, add_mem ?_ ?_, ?_⟩
    · exact witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (hr 0) hW₁) (by push_cast; linarith)
    · exact witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (core_arithmetic_eq_lem_15176 0) hW₂) (by push_cast; linarith)
    have e1 : ∏ i, (u * r i + v i) - u ^ (e + 1) * (r 0 * W₁ + v 0 * W₂) =
        (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ e * W₁) * (u * r 0) +
          v 0 * (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ (e + 1) * W₂) := by
      rw [Fin.prod_univ_succ]
      ring
    rw [e1, map_add]
    refine add_mem ?_ ?_
    · rw [map_mul D.submoduleDef_28 _ (u * r 0)]
      exact (mul_le_mul' le_rfl (D.matrix_linear_le_lem_10 (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.matrix_linear_mem_of_submodule_lem_52 h₁ (complex_analytic_ne_zero_lem_68 0))
    · rw [map_mul D.submoduleDef_28 (v 0)]
      exact (mul_le_mul' le_rfl (D.matrix_linear_le_lem_10 (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.matrix_linear_mem_of_submodule_lem_58 (h_eq_hyp_2232 0) h₂)

private theorem matrix_linear_le_lem_2140 {n N T c constantZero : ℕ} (hT : 1 ≤ T) (hB0 : constantZero ≤ T)
    (hc : 4 * (n + 1) * (n * N + 1) * T + n * N + N + 1 ≤ c) :
    1 ≤ (n * N + 1) * T ∧ 2 * ((n * N + 1) * T) ≤ c ∧ n * constantZero * N ≤ (n * N + 1) * T ∧
      n * T - n * constantZero + (n * constantZero + n * (2 * ((n * N + 1) * T) - 1)) ≤ c ∧
      2 * ((n * N + 1) * T) + n * N * (2 * ((n * N + 1) * T)) + (n * T - n * constantZero) * N ≤ 2 * c ^ 2 ∧
      c ^ 2 + n * (2 * ((n * N + 1) * T)) * N ≤ 2 * c ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = n * N + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = s * T := ⟨_, rfl⟩
  rw [← hs, mul_assoc (4 * (n + 1)), ← hX] at hc
  rw [← hs, ← hX]
  have hs1 : 1 ≤ s := by omega
  have h_le_hyp_286 : T ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ hs1
  have h_le_hyp_5052 : s ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ hT
  have h4 : 4 * (n + 1) * X = 4 * (n * X) + 4 * X := by ring
  have hnB : n * constantZero ≤ n * T := Nat.mul_le_mul_left _ hB0
  have h_le_hyp_8126 : n * T ≤ n * X := Nat.mul_le_mul_left _ h_le_hyp_286
  have hnN : n * N < s := by omega
  have hNX : n * N * X ≤ s * X := Nat.mul_le_mul_right _ hnN.le
  have h3 : n * constantZero * N ≤ X := by
    calc n * constantZero * N ≤ n * T * N := Nat.mul_le_mul_right _ hnB
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have hn2 : n * (2 * X - 1) ≤ 2 * (n * X) := by
    rw [Nat.mul_sub, mul_one]
    have : n * (2 * X) = 2 * (n * X) := by ring
    omega
  have hcc : 16 * (s * X) ≤ c * c := by
    have := Nat.mul_le_mul (show 4 * X ≤ c by omega) (show 4 * s ≤ c by omega)
    nlinarith
  have h_le_hyp_14980 : X ≤ s * X := Nat.le_mul_of_pos_left _ hs1
  have h_le_hyp_10528 : (n * T - n * constantZero) * N ≤ X := by
    calc (n * T - n * constantZero) * N ≤ n * T * N := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have e1 : n * N * (2 * X) = 2 * (n * N * X) := by ring
  have e2 : n * (2 * X) * N = 2 * (n * N * X) := by ring
  rw [sq]
  refine ⟨by rw [hX]; exact Nat.mul_le_mul hs1 hT, by omega, h3, by omega, by omega, by omega⟩

private theorem matrix_linear_mem_of_submodule_lem_134 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field)
    (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) {a : ℕ}
    (ha : a < D.len) (h_step_hyp_3924 : D.MatrixLinearNs1690 𝒞 a) {d : ℕ} (hd : d ≤ D.wittSubspaceDef_246)
    {A : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)}
    (hA : A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 d)
    (hy : D.submoduleDef_28 A ∈ (𝒞 a ⊔ D.primePrimeDef) ^ ((D.H + 2) ^ a) * D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 a)) :
    D.wittSubspaceDef_156 (D.T A) ∈ D.log_exp_le_of_norm_lem_12 (3 * a + 1) := by
  have hn := D.core_arithmetic_le_lem_538
  have analyticMatrixDef := D.prime_prop_lem_34 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨constantZero, hB0⟩ : ∃ constantZero, constantZero = (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.mvpolyPolyMvpolyDef_354 a := ⟨_, rfl⟩
  have h_le_hyp_11932 : constantZero ≤ D.wittSubspaceDef_246 := by rw [hB0]; have := D.polynomial_rings_le_lem_1636 ha.le; omega
  have htop : 1 ≤ D.wittSubspaceDef_246 := by
    have : 0 < D.wittSubspaceDef_246 := by unfold wittSubspaceDef_246 core_arithmetic_eq_lem_70; positivity
    omega
  have hc := D.polynomial_rings_le_lem_1676
  have hq : 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 + D.n * D.N + D.N + 1 ≤ D.c :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D.t + 1)) hc
  obtain ⟨hb1, hbc, heN, h_closed_hyp_24, hK1, hK2⟩ := matrix_linear_le_lem_2140 htop h_le_hyp_11932 hq
  obtain ⟨b, hb⟩ : ∃ b, b = (D.n * D.N + 1) * D.wittSubspaceDef_246 := ⟨_, rfl⟩
  rw [← hb] at hb1 hbc heN h_closed_hyp_24 hK1 hK2
  have h_le_hyp_666 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.prop_fld_1734
  have h_le_hyp_12414 : D.wittSubspaceDef_246 ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h_le_hyp_2064 : 𝒞 a ≤ D.submodule_abs_le_of_matrix_lem D.k := by
    rcases a with _ | a
    · rw [h𝒞.1]; exact bot_le
    · exact (h𝒞.2.1 a (by omega)).1
  have h_le_hyp_13218 : (D.k : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h_le_hyp_9864 : ((D.N * D.k : ℕ) : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h_le_hyp_10618 : 𝒞 a ⊔ D.primePrimeDef ≤ D.submodule_abs_le_of_matrix_lem ((D.N + 1) * D.k : ℕ) :=
    sup_le (h_le_hyp_2064.trans (D.matrix_linear_le_lem_10 h_le_hyp_13218)) (D.witt_subspace_le_lem_104.trans (D.matrix_linear_le_lem_10 h_le_hyp_9864))
  have h_mem_hyp_1420 : D.submoduleDef_28 A ∈ D.submodule_abs_le_of_matrix_lem constantZero := by
    have := (mul_le_mul' (D.matrix_linear_prop_of_submodule_abs_lem_4 h_le_hyp_10618 _) le_rfl : _ ≤ _) hy
    exact D.matrix_linear_le_lem_10 (le_of_eq (by rw [hB0]; push_cast; ring)) (D.witt_submodule_le_lem _ _ this)
  obtain ⟨CoreArithmeticNs3418, h_ne_zero_hyp_604, h_step_hyp_9944⟩ := D.mvpoly_poly_exists_of_coeff_lem h_mem_hyp_1420
  have h_le_hyp_11644 : D.n * constantZero ≤ D.artinGaloisDef_1110 := Nat.mul_le_mul_left _ h_le_hyp_11932
  have matrix_linear_mem_lem_1702 := D.transfer (b := b) (e := D.n * constantZero) hb1 (hbc.trans (by nlinarith [h_le_hyp_666])) heN
    (witt_subspace_mem_lem_182 hA (by exact_mod_cast hd.trans h_le_hyp_12414))
    (witt_subspace_mem_lem_182 h_ne_zero_hyp_604 (by rw [hb]; exact_mod_cast Nat.mul_le_mul_left _ h_le_hyp_11932)) h_step_hyp_9944.symm
  have hQ := h_step_hyp_3924 _ hy (CoreArithmeticNs3418 * D.coeffDef_80 ^ (D.artinGaloisDef_1110 - D.n * constantZero)) (by
    rw [map_mul, h_step_hyp_9944, map_pow]
    conv_rhs => rw [← Nat.add_sub_cancel' h_le_hyp_11644, pow_add]
    ring)
  have h_eq_hyp_5348 : D.mvpolyPolyDef_1170 D.coeffDef_80 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.N :=
    (D.prime_prop_lem_34 _ (Sum.inl_injective.comp Sum.inl_injective)).1 1 D.N _
      (by rw [Pi.one_comp]; exact MatrixLinearNs348.coeff_mem_of_mvpoly_poly_lem_12 hn D.den D.tot_deg_le_fld_6)
  have hE : D.mvpolyPolyDef_1170 D.coeffDef_80 ^ ((D.artinGaloisDef_1110 - D.n * constantZero) + (D.n * constantZero + D.n * (2 * b - 1))) *
      D.wittSubspaceDef_156 (D.T A) ∈ (D.log_exp_le_of_norm_lem_12 (3 * a) ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1
          ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    have e2 : D.mvpolyPolyDef_1170 D.coeffDef_80 ^ ((D.artinGaloisDef_1110 - D.n * constantZero) + (D.n * constantZero + D.n * (2 * b - 1))) *
        D.wittSubspaceDef_156 (D.T A) = (D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (D.n * constantZero + D.n * (2 * b - 1)) * D.wittSubspaceDef_156
            (D.T A) -
          D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (D.n * (2 * b)) * D.mvpolyPolyDef_1170 CoreArithmeticNs3418) * D.mvpolyPolyDef_1170
              D.coeffDef_80 ^ (D.artinGaloisDef_1110 - D.n * constantZero) +
        D.mvpolyPolyDef_1170 (CoreArithmeticNs3418 * D.coeffDef_80 ^ (D.artinGaloisDef_1110 - D.n * constantZero)) * D.mvpolyPolyDef_1170
            D.coeffDef_80 ^ (D.n * (2 * b)) := by
      rw [map_mul, map_pow]
      ring
    rw [e2]
    refine add_mem (matrix_linear_mem_of_submodule_lem_132 le_sup_right ?_
      (Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.matrix_linear_mem_of_submodule_lem_122 matrix_linear_mem_lem_1702 (abs_mem_lem_232 h_eq_hyp_5348 _)))
      (matrix_linear_mem_of_submodule_lem_132 le_rfl ?_ (Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.matrix_linear_mem_of_submodule_lem_122 hQ
          (abs_mem_lem_232 h_eq_hyp_5348 _)))
    · rw [artinGaloisDef_1110]; exact_mod_cast hK1
    · exact_mod_cast hK2
  have hdc : d + (D.n * D.N + D.N + 1) ≤ D.c := by
    have : D.wittSubspaceDef_246 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 :=
        Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hBc : D.wittSubspaceDef_156 (D.T A) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.c := by
    have h1 := D.nat_deg_le_lem_14 1 1 _ A zero_le_one (fun _ => by simp) hA
    refine witt_subspace_mem_lem_182 (analyticMatrixDef.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    rw [one_mul]; exact_mod_cast hdc
  have h_mem_hyp_868 : D.wittSubspaceDef_156 (D.T A) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) D.τ D.c := by
    have h0 := MatrixLinearNs348.matrix_linear_mem_lem_956 (ω := D.τ ∘ Sum.inl) (Nat.cast_nonneg D.t)
        (fun l => (D.prop_fld_636 _).2) hA
    have h1 := D.nat_deg_le_lem_14 (D.τ ∘ Sum.inl) D.t _ A (Nat.cast_nonneg _) (fun l => D.prop_fld_636 _) h0
    refine witt_subspace_mem_lem_182 (analyticMatrixDef.1 D.τ _ _ h1) ?_
    have h2 : D.t * (d + (D.n * D.N + D.N + 1)) ≤ D.c := by
      have : D.t * (d + (D.n * D.N + D.N + 1)) ≤
          (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 + D.n * D.N + D.N + 1) := by
        have : D.wittSubspaceDef_246 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 :=
            Nat.le_mul_of_pos_left _ (by positivity)
        exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
      omega
    have h3 : ((D.t * (d + (D.n * D.N + D.N + 1)) : ℕ) : ℝ) ≤ D.c := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  exact D.witt_subspace_mem_lem_278 (j := 3 * a) (by omega)
      (by rw [artinGaloisDef_1110]; exact h_closed_hyp_24) le_rfl hBc h_mem_hyp_868 hE

theorem prod_mem_of_submodule_lem_10 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) {a : ℕ}
    (ha : a < D.len)
    (h_step_hyp_3924 : D.MatrixLinearNs1690 𝒞 a) (P R : Fin ((D.H + 1) * (D.H + 2) ^ a) → MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β))
    (hP : ∀ i, P i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) (D.τ ∘ .inl) (D.γ a) ∧ P i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.k ∧
      R i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.k ∧
      D.submoduleDef_28 (P i - coeffDef_60 p (AlgClosureLoc6 p) D.n (D.u a) * R i) ∈ (𝒞 a ⊔ D.primePrimeDef) * D.submodule_abs_le_of_matrix_lem D.k) :
    D.wittSubspaceDef_156 (D.T (∏ i, P i)) ∈ D.log_exp_le_of_norm_lem_12 (3 * a + 2) := by
  have hn := D.core_arithmetic_le_lem_538
  have h31 : (3 * a + 1) % 3 = 1 := by omega
  have h3a : (3 * a + 1) / 3 = a := by omega
  have analyticMatrixDef := D.prime_prop_lem_34 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨L, hL⟩ : ∃ L, L = (D.H + 1) * (D.H + 2) ^ a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = D.H * (D.H + 2) ^ a := ⟨_, rfl⟩
  have hw : D.k + 1 ≤ D.core_arithmetic_eq_lem_70 ∧ (D.N + 1) * D.k ≤ D.core_arithmetic_eq_lem_70 ∧ (D.N + 1) * (D.k + 1) ≤ D.core_arithmetic_eq_lem_70 := by
    unfold core_arithmetic_eq_lem_70
    exact ⟨by nlinarith, Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _),
        Nat.mul_le_mul_right _ (Nat.le_succ _)⟩
  have h_le_hyp_10040 : L * D.core_arithmetic_eq_lem_70 ≤ D.mvpolyPolyMvpolyDef_354 a := by
    have h1 := D.polynomial_rings_le_lem_606 ha
    have h2 : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : L * D.core_arithmetic_eq_lem_70 ≤ D.core_arithmetic_eq_lem_70 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [hL, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    omega
  have h_eq_hyp_4600 := D.polynomial_rings_le_lem_1636 ha.le
  have h_step_hyp_21380 : L * (D.k + 1) ≤ D.wittSubspaceDef_246 := by
    have := Nat.mul_le_mul_left L hw.1
    omega
  have hq : D.wittSubspaceDef_246 + (D.n * D.N + D.N + 1) ≤ D.c := by
    have h1 := D.polynomial_rings_le_lem_1676
    have : D.wittSubspaceDef_246 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 :=
        Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.le_mul_of_pos_left (4 * (D.n + 1) *
        (D.n * D.N + 1) * D.wittSubspaceDef_246 + D.n * D.N + D.N + 1)
      (by omega : 0 < D.t + 1)
    omega
  have h_le_hyp_666 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.prop_fld_1734
  obtain ⟨ub, combinatoricsGraphDef_132⟩ : ∃ ub, ub = coeffDef_60 p (AlgClosureLoc6 p) D.n (β := β) (D.u a) := ⟨_, rfl⟩
  simp only [← combinatoricsGraphDef_132] at hP
  have h_mem_hyp_770 : ub ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 1 := by
    rw [combinatoricsGraphDef_132, Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_mvpoly_poly_le_lem_4]
    exact MatrixLinearNs348.witt_subspace_mem_lem_518 hn _
  have h_step_hyp_3504 : ∀ (j : ℕ) W, D.T (ub ^ j * W) = ub ^ j * D.T W := by
    intro j W
    rw [combinatoricsGraphDef_132, Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.artin_galois_prop_lem_2182, ← map_pow, D.matrix_le_lem_58]
  have h_step_hyp_6786 : D.wittSubspaceDef_156 ub = IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) (X (D.norm_iff_lem (3 * a + 1))) := by
    have matrix_linear_eq_lem_8968 : D.norm_iff_lem (3 * a + 1) = .inl (.inl (D.u a)) := by
      simp only [norm_iff_lem, h31, h3a, ↓reduceIte]
    rw [matrix_linear_eq_lem_8968, combinatoricsGraphDef_132, Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_mvpoly_poly_le_lem_4, wittSubspaceDef_156, analyticMatrixDef.2.2.2.1, rename_X]
  have h_le_hyp_5788 : D.submodule_abs_le_of_matrix_lem D.k ≤ D.submodule_abs_le_of_matrix_lem D.core_arithmetic_eq_lem_70 :=
      D.matrix_linear_le_lem_10 (by exact_mod_cast (Nat.le_succ _).trans hw.1)
  have hgen : ∀ {c : ℕ} {A : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)}, A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c → (D.N + 1) * c ≤
      D.core_arithmetic_eq_lem_70 →
      D.submoduleDef_28 A ∈ D.submodule_abs_le_of_matrix_lem D.core_arithmetic_eq_lem_70 := fun hA h_step_hyp_22396 =>
    D.matrix_linear_le_lem_10 (by exact_mod_cast h_step_hyp_22396) (D.witt_subspace_mem_lem_466 hA)
  have complex_analytic_ne_zero_lem_68 : ∀ i, ub * R i ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((D.k + 1 : ℕ) : ℝ) := fun i =>
    witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 h_mem_hyp_770 (hP i).2.2.1) (by push_cast; linarith)
  obtain ⟨W, hW, hdiff⟩ := D.matrix_linear_exists_of_submodule_lem_36 (𝒞 a ⊔ D.primePrimeDef) (k := D.k) (w := D.core_arithmetic_eq_lem_70) ub h_mem_hyp_770 _ R
    (fun i => P i - ub * R i) (fun i => (hP i).2.2.1)
    (fun i => sub_mem (witt_subspace_mem_lem_182 (hP i).2.1 (by linarith))
        (witt_subspace_mem_lem_182 (complex_analytic_ne_zero_lem_68 i) (by push_cast; linarith)))
    (fun i => by rw [show ub * R i + (P i - ub * R i) = P i by ring]; exact hgen (hP i).2.1 hw.2.1)
    (fun i => hgen (complex_analytic_ne_zero_lem_68 i) hw.2.2) (fun i => (mul_le_mul' le_rfl h_le_hyp_5788 : _ ≤ _) (hP i).2.2.2) e
        ((D.H + 2) ^ a)
    (by rw [he]; ring)
  rw [Finset.prod_congr rfl fun i _ => show ub * R i + (P i - ub * R i) = P i by ring] at hdiff
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ i, P i - ub ^ e * W := ⟨_, rfl⟩
  rw [← hA] at hdiff
  have hsplit : ∏ i, P i = ub ^ e * W + A := by rw [hA]; ring
  have h_le_hyp_10214 : ((L : ℕ) : ℝ) * D.k ≤ ((L * (D.k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h_mem_hyp_2284 : A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((L * (D.k + 1) : ℕ) : ℝ) := by
    rw [hA]
    refine sub_mem (witt_subspace_mem_lem_182 (prod_mem_lem_110 _ fun i => (hP i).2.1)
        (by rw [← hL]; exact h_le_hyp_10214))
      (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_770 e) hW) ?_)
    rw [← hL]; push_cast; linarith
  have hB := D.matrix_linear_mem_of_submodule_lem_134 𝒞 h𝒞 ha h_step_hyp_3924 h_step_hyp_21380 h_mem_hyp_2284
    ((mul_le_mul' le_rfl (D.matrix_linear_le_lem_10 (by rw [← hL]; exact_mod_cast h_le_hyp_10040)) : _ ≤ _) hdiff)
  have h_mem_hyp_1966 : ∀ x, x ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.k' → x ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) D.τ (D.bound (3 * a + 1)) →
      x ∈ (Submodule.span (AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p _ (AlgClosureLoc6 p) (X (D.norm_iff_lem (3 * a + 1))) ^ D.polynomialRingsDef_1234 (3 * a + 1)} ⊔
          D.submoduleDef_74 ⊔
        D.log_exp_le_of_norm_lem_12 (3 * a + 1)) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.k' → x ∈ D.log_exp_le_of_norm_lem_12 (3 * a + 2) := by
    intro x h1 h2 h3
    unfold log_exp_le_of_norm_lem_12 submoduleMvpolyPolyDef_8
    exact Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.witt_subspace_mem_of_submodule_lem_24 h1 h2 fun _ => h3
  have IsPolyCoeffNatDegLePred6 : ∀ {d : ℝ} {F : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)}, F ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 d → d ≤ D.wittSubspaceDef_246 →
      D.wittSubspaceDef_156 (D.T F) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D.k' := by
    intro d F hF hd
    have h1 := D.nat_deg_le_lem_14 1 1 _ F zero_le_one (fun _ => by simp) hF
    refine witt_subspace_mem_lem_182 (analyticMatrixDef.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    have : ((D.wittSubspaceDef_246 + (D.n * D.N + D.N + 1) : ℕ) : ℝ) ≤ D.k' := by exact_mod_cast hq.trans h_le_hyp_666
    push_cast at this ⊢
    linarith
  refine h_mem_hyp_1966 _ (IsPolyCoeffNatDegLePred6 (prod_mem_lem_110 _ fun i => (hP i).2.1) ?_) ?_ ?_
  · have : ((L * D.k : ℕ) : ℝ) ≤ D.wittSubspaceDef_246 := by
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h_step_hyp_21380
    rw [← hL]; push_cast at this ⊢; linarith
  · have h1 := D.nat_deg_le_lem_14 (D.τ ∘ Sum.inl) D.t _ _ (Nat.cast_nonneg _) (fun l => D.prop_fld_636 _)
      (prod_mem_lem_110 _ fun i => (hP i).1)
    refine witt_subspace_mem_lem_182 (analyticMatrixDef.1 D.τ _ _ h1) (le_of_eq ?_)
    simp only [bound, h31, h3a, ↓reduceIte]
    push_cast
    ring
  · rw [hsplit, map_add, h_step_hyp_3504, map_add, map_mul, map_pow, h_step_hyp_6786,
      show D.polynomialRingsDef_1234 (3 * a + 1) = e by simp only [polynomialRingsDef_1234, h31, h3a, ↓reduceIte, he]]
    refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (IsPolyCoeffNatDegLePred6 hW ?_)) (matrix_linear_mem_of_submodule_lem_104 (Nat.cast_nonneg _)
        (Submodule.mem_sup_right hB))
    have : ((L * (D.k + 1) : ℕ) : ℝ) ≤ D.wittSubspaceDef_246 := by exact_mod_cast h_step_hyp_21380
    rw [← hL]; push_cast at this ⊢; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130

end

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

private theorem matrix_linear_mem_lem_1204 {r w : D.Field} (hr : r ∈ D.primePrimeDef)
    (hw : w ∈ D.submodule_abs_le_of_matrix_lem D.wittSubspaceDef_246) :
    ∃ Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_80 ^ D.artinGaloisDef_1110 * (r * w) ∧
      D.mvpolyPolyDef_1170 Q ∈ (D.log_exp_le_of_norm_lem_12 0 ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.wittSubspaceDef_246 ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.wittSubspaceDef_246 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 := by
      calc (D.n * D.N + 1) * D.wittSubspaceDef_246 = 1 * ((D.n * D.N + 1) * D.wittSubspaceDef_246) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.wittSubspaceDef_246) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.wittSubspaceDef_246 + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.polynomial_rings_le_lem_1676)
  have h_le_hyp_916 : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.wittSubspaceDef_246 := by
      have hw : D.k ≤ D.core_arithmetic_eq_lem_70 := by
        unfold core_arithmetic_eq_lem_70
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold wittSubspaceDef_246
      calc D.k ≤ D.core_arithmetic_eq_lem_70 := hw
        _ ≤ 2 * D.core_arithmetic_eq_lem_70 := by omega
        _ ≤ 2 * D.core_arithmetic_eq_lem_70 * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.wittSubspaceDef_246 ≤ (D.n * D.N + 1) * D.wittSubspaceDef_246 := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.prop_fld_1734)))
  obtain ⟨Z, -, h_step_hyp_32580, IsConvexMeasureExistsPred82⟩ := D.mvpoly_poly_sum_exists_lem_16 hr h_le_hyp_916
  obtain ⟨O, hO, h_step_hyp_29090⟩ := D.mvpoly_poly_exists_of_coeff_lem hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, h_step_hyp_32580, h_step_hyp_29090, artinGaloisDef_1110]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right IsConvexMeasureExistsPred82) ?_
  have h_eq_hyp_4800 : D.mvpolyPolyDef_1170 O ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((D.n * D.N + 1) * D.wittSubspaceDef_246 : ℕ) :=
    ((D.prime_prop_lem_34 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182 h_eq_hyp_4800 ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem matrix_linear_le_of_submodule_lem_20 (𝒞 : ℕ → Submodule (AlgClosureLoc6 p) D.Field) (h𝒞 : D.IsSubmoduleSubmoduleExistsPred 𝒞) : D.MatrixLinearNs1690 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.submodule_abs_le_of_matrix_lem (D.mvpolyPolyMvpolyDef_354 0) ≤ D.submodule_abs_le_of_matrix_lem D.wittSubspaceDef_246 :=
    D.matrix_linear_le_lem_10 (by
      exact_mod_cast Nat.le_of_add_right_le (D.polynomial_rings_le_lem_1636 (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.coeffDef_80 ^ D.artinGaloisDef_1110 * y ∧
      D.mvpolyPolyDef_1170 Q' ∈ (D.log_exp_le_of_norm_lem_12 0 ⊔ D.submoduleDef_74) * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.matrix_linear_mem_lem_1204 hr (hle hw)) ?_
    rintro x z ⟨h_mvpoly_poly_eq_hyp_28, hx, hQx⟩ ⟨matrix_linear_eq_zero_lem_310, hz, hQz⟩
    exact ⟨h_mvpoly_poly_eq_hyp_28 + matrix_linear_eq_zero_lem_310, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130

end
