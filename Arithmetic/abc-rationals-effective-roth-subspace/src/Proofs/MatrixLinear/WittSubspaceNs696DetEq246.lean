import Proofs.CombinatoricsGraph.WittSubspaceNs696CombinatoricsGraphEq
import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFinPart3
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open Matrix Finset

theorem det_eq_lem_246 {R : Type} [CommRing R] {n s : ℕ} (v u : Fin s → Fin n → R) :
    finrankSubmoduleMatrixDef v ⬝ᵥ finrankSubmoduleMatrixDef u = (of fun a b => v a ⬝ᵥ u b).det := by
  have h : (of fun a b => v a ⬝ᵥ u b : Matrix (Fin s) (Fin s) R) =
      (of fun a i => v a i : Matrix (Fin s) (Fin n) R) * (of fun i b => u b i) := by
    ext a b
    simp [mul_apply, dotProduct]
  rw [h, det_prod_prop_of_matrix_lem_2, dotProduct]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [← det_transpose]
  rfl

theorem matrix_linear_eq_lem_11330 {K : Type} [Field K] {n : ℕ} (f : (Fin n → K) →ₗ[K] K)
    (z : Fin n → K) : f z = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ z := by
  rw [LinearMap.pi_apply_eq_sum_univ f z, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem matrix_linear_ne_zero_of_submodule_lem_12 {K : Type} [Field K] {n : ℕ} {T : Submodule K (Fin n → K)}
    {z : Fin n → K} (hz : z ∉ T) : ∃ y : Fin n → K, (∀ w ∈ T, y ⬝ᵥ w = 0) ∧ y ⬝ᵥ z ≠ 0 := by
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  refine ⟨fun i => f fun j => if i = j then 1 else 0, fun w hw => ?_, ?_⟩
  · rw [← matrix_linear_eq_lem_11330]
    have mvpoly_poly_coeff_eq_lem_106 : f w ∈ T.map f := Submodule.mem_map_of_mem hw
    rwa [hf, Submodule.mem_bot] at mvpoly_poly_coeff_eq_lem_106
  · rwa [← matrix_linear_eq_lem_11330]

theorem matrix_linear_eq_of_lin_indep_lem_46 {K : Type} [Field K] {n k : ℕ} {u : Fin k → Fin n → K}
    (hu : LinearIndependent K u) :
    ∃ F : Fin k → Fin n → K, ∀ a b, F a ⬝ᵥ u b = if a = b then 1 else 0 := by
  classical
  let φ : (Fin k → K) →ₗ[K] (Fin n → K) := (of fun i b => u b i).mulVecLin
  have hφ : ∀ b, φ (Pi.single b 1) = u b := by
    intro b
    ext i
    simp [φ, mulVec, dotProduct, Pi.single_apply]
  have det_exists_lem_30 : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    have h0 : ∑ b, g b • u b = 0 := by
      ext i
      have hi := congrFun hg i
      simp only [φ, mulVecLin_apply, mulVec, dotProduct, of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    funext b
    exact Fintype.linearIndependent_iff.mp hu g h0 b
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective det_exists_lem_30
  refine ⟨fun a i => ψ (fun j => if i = j then 1 else 0) a, fun a b => ?_⟩
  have h1 : ψ (u b) = Pi.single b 1 := by
    rw [← hφ b, ← LinearMap.comp_apply, hψ, LinearMap.id_apply]
  have h2 := matrix_linear_eq_lem_11330 ((LinearMap.proj a).comp ψ) (u b)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h2
  rw [← h2, h1, Pi.single_apply]

theorem matrix_linear_eq_lem_5588 {K : Type} [Field K] {n : ℕ} (y : Fin n → K) (c : K)
    (z : Fin n → K) (hz : y ⬝ᵥ z = 0) (r : Fin (n + 1)) :
    wittSubspaceDef_928 n r ⬝ᵥ (fun i => (c + y i) * z i) =
      (Fin.cons c (fun i => c + y i) : Fin (n + 1) → K) r * (wittSubspaceDef_928 n r ⬝ᵥ z) := by
  cases r using Fin.cases with
  | zero =>
    have hz' : ∑ i, y i * z i = 0 := hz
    simp only [wittSubspaceDef_928, dotProduct, true_or, ite_true, one_mul, Fin.cons_zero, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, hz', add_zero]
  | succ i =>
    simp [wittSubspaceDef_928, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]

theorem matrix_linear_prop_of_submodule_lem_14 {K : Type} [Field K] [NumberField K] {n : ℕ}
    {T : Submodule K (Fin n → K)} (hT : IsRigid (wittSubspaceDef_928 (K := K) n) T) :
    ∃ I : Finset (Fin n), I.Nonempty ∧ ∀ z ∈ T, ∑ i ∈ I, z i = 0 := by
  classical
  obtain ⟨_, h_step_hyp_34462, h_step_hyp_19934⟩ := hT
  set u := finrankSubmoduleSubmoduleDef T
  have h_submodule_mem_hyp_40 : ∀ b, u b ∈ T := fun b => (Module.finBasisOfFinrankEq K T rfl b).2
  have h_mem_hyp_2074 : Submodule.span K (Set.range u) = T := by
    have hr : Set.range u = T.subtype '' Set.range (Module.finBasisOfFinrankEq K T rfl) := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, Module.Basis.span_eq, Submodule.map_subtype_top]
  obtain ⟨z, -, hz⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr h_step_hyp_34462)
  obtain ⟨y, hyT, hyz⟩ := matrix_linear_ne_zero_of_submodule_lem_12 hz
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, y i₀ ≠ 0 :=
    Function.ne_iff.mp fun h => hyz (by simp [h, dotProduct])
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => -y i)
  set t : Fin n → K := fun i => c + y i
  have ht : ∀ i, t i ≠ 0 := by
    intro i h
    have h' : c + y i = 0 := h
    exact hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by linear_combination -h'⟩)
  set u' : Fin (Module.finrank K T) → Fin n → K := fun b i => t i * u b i with hu'
  have hmem : finrankSubmoduleMatrixDef u' ∈ submoduleDef_86 (wittSubspaceDef_928 (K := K) n) (finrankSubmoduleMatrixDef u) := by
    intro J matrix_eq_zero_lem_168
    rw [submoduleDef_114, det_eq_lem_246] at matrix_eq_zero_lem_168 ⊢
    have heq : (of fun a b => wittSubspaceDef_928 n (J a) ⬝ᵥ u' b) =
        of fun a b => (Fin.cons c t : Fin (n + 1) → K) (J a) * (wittSubspaceDef_928 n (J a) ⬝ᵥ u b) := by
      ext a b
      exact matrix_linear_eq_lem_5588 y c (u b) (hyT _ (h_submodule_mem_hyp_40 b)) (J a)
    have hcol := det_mul_column (fun a => (Fin.cons c t : Fin (n + 1) → K) (J a))
      (of fun a b => wittSubspaceDef_928 (K := K) n (J a) ⬝ᵥ u b)
    simp only [of_apply] at hcol
    rw [heq, hcol, matrix_eq_zero_lem_168, mul_zero]
  rw [h_step_hyp_19934, Submodule.mem_span_singleton] at hmem
  obtain ⟨γ, hγ⟩ := hmem
  have h_lin_indep_hyp_100 : LinearIndependent K u' := by
    have h_lin_indep_hyp_50 : LinearIndependent K u :=
      (Module.finBasisOfFinrankEq K T rfl).linearIndependent.map' T.subtype T.ker_subtype
    rw [Fintype.linearIndependent_iff] at h_lin_indep_hyp_50 ⊢
    intro g hg
    apply h_lin_indep_hyp_50 g
    ext i
    have hi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hu'] at hi ⊢
    have hi' : t i * ∑ b, g b * u b i = 0 := by
      rw [Finset.mul_sum, ← hi]
      exact Finset.sum_congr rfl fun b _ => by ring
    exact (mul_eq_zero.mp hi').resolve_left (ht i)
  obtain ⟨F, hF⟩ := matrix_linear_eq_of_lin_indep_lem_46 h_lin_indep_hyp_100
  have hinv : ∀ b, u' b ∈ T := by
    intro b
    by_contra hb
    obtain ⟨y', h_step_hyp_17418, h_eq_hyp_3392⟩ := matrix_linear_ne_zero_of_submodule_lem_12 hb
    set v := Function.update F b y' with core_arithmetic_eq_lem_15176
    have h1 : finrankSubmoduleMatrixDef v ⬝ᵥ finrankSubmoduleMatrixDef u' = y' ⬝ᵥ u' b := by
      rw [det_eq_lem_246]
      have h_eq_hyp_8270 : (of fun a d => v a ⬝ᵥ u' d) = updateRow 1 b (fun d => y' ⬝ᵥ u' d) := by
        ext a d
        by_cases h : a = b
        · subst h
          simp [core_arithmetic_eq_lem_15176]
        · simp [core_arithmetic_eq_lem_15176, h, hF, one_apply]
      rw [h_eq_hyp_8270, ← transpose_one, updateRow_transpose, det_transpose, ← cramer_apply, cramer_one,
        Module.End.one_apply]
    have h2 : finrankSubmoduleMatrixDef v ⬝ᵥ finrankSubmoduleMatrixDef u' = 0 := by
      rw [← hγ, dotProduct_smul, det_eq_lem_246, smul_eq_mul,
        det_eq_zero_of_row_eq_zero b (fun d => by simp [core_arithmetic_eq_lem_15176, h_step_hyp_17418 _ (h_submodule_mem_hyp_40 d)]), mul_zero]
    exact h_eq_hyp_3392 (h1.symm.trans h2)
  have h_step_hyp_53286 : ∀ w ∈ T, (fun i => t i * w i) ∈ T := by
    intro w hw
    rw [← h_mem_hyp_2074] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      exact hinv b
    | zero =>
      convert T.zero_mem using 1
      ext i
      simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      convert T.add_mem h₁ h₂ using 1
      ext i
      simp [mul_add]
    | smul a w _ h =>
      convert T.smul_mem a h using 1
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ S : Finset K, ∀ w ∈ T, (fun i => (∏ s ∈ S, (t i - s)) * w i) ∈ T := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro w hw
      simpa using hw
    | insert s S hs ih =>
      intro w hw
      have h1 := ih w hw
      convert T.sub_mem (h_step_hyp_53286 _ h1) (T.smul_mem s h1) using 1
      ext i
      simp only [Finset.prod_insert hs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  set S := (Finset.univ.image t).erase (t i₀)
  set P₀ := ∏ s ∈ S, (t i₀ - s)
  have h_ne_zero_hyp_1396 : P₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
  have hP : ∀ i, ∏ s ∈ S, (t i - s) = if t i = t i₀ then P₀ else 0 := by
    intro i
    split_ifs with h
    · rw [h]
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem t
        (Finset.mem_univ i)⟩) (sub_self _)
  refine ⟨Finset.univ.filter fun i => t i = t i₀, ⟨i₀, by simp⟩, fun w hw => ?_⟩
  have witt_subspace_eq_zero_lem_174 := hyT _ (mvpoly_poly_tot_deg_le_lem_206 S w hw)
  have matrix_linear_eq_lem_5150 : y ⬝ᵥ (fun i => (∏ s ∈ S, (t i - s)) * w i) =
      y i₀ * P₀ * ∑ i ∈ Finset.univ.filter fun i => t i = t i₀, w i := by
    rw [dotProduct, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP i]
    split_ifs with h
    · have hy : y i = y i₀ := add_left_cancel (show c + y i = c + y i₀ from h)
      rw [hy]
      ring
    · simp
  rw [witt_subspace_eq_zero_lem_174] at matrix_linear_eq_lem_5150
  exact (mul_eq_zero.mp matrix_linear_eq_lem_5150.symm).resolve_left (mul_ne_zero hi₀ h_ne_zero_hyp_1396)

theorem matrix_linear_eq_lem_454 : IsSubmoduleEqPred32 := by
  intro n K _ _ T hT x _ h_step_hyp_16180 h_eq_hyp_8556
  obtain ⟨I, hI, h_subset_hyp_46⟩ := matrix_linear_prop_of_submodule_lem_14 hT
  refine h_eq_hyp_8556 (I.map (Fin.succEmb n)) (hI.map) ?_ ?_
  · intro h
    have h0 : (0 : Fin (n + 1)) ∈ I.map (Fin.succEmb n) := h ▸ Finset.mem_univ 0
    simp only [Finset.mem_map, Fin.coe_succEmb] at h0
    obtain ⟨i, _, hi⟩ := h0
    exact Fin.succ_ne_zero i hi
  · rw [Finset.sum_map]
    simpa using h_subset_hyp_46 _ h_step_hyp_16180

end ExplicitBounds.WittSubspaceNs696
