import Proofs.WittSubspace.Subspace2InfiniteNormPart3
import Proofs.WittSubspace.Subspace2ExtensionWittSubspaceStruct230

section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def complex_analytic_mem_lem (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

end Arithmetic2.Roth.Subspace2

end

end

section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Matrix

def IsMatrixNormSumExistsPred2 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

end Arithmetic2.Roth.Subspace2

end

end

section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Matrix Filter Topology

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def IsFinrankAbsSubmoduleLePred (g : Submodule K (Fin n → K) → Fin n → K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | k + 1 => IsFinrankAbsSubmoduleLePred g k ⊔ K ∙ g (IsFinrankAbsSubmoduleLePred g k)

omit [NumberField K] in
theorem finrank_abs_le_of_submodule_lem (g : Submodule K (Fin n → K) → Fin n → K)
    (hg : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → g U ∉ U) :
    ∀ k ≤ n, Module.finrank K (IsFinrankAbsSubmoduleLePred g k) = k
  | 0, _ => finrank_bot K _
  | k + 1, hk => by
    have ih := finrank_abs_le_of_submodule_lem g hg k (by omega)
    have coeff_ne_zero_of_val_lem : IsFinrankAbsSubmoduleLePred g k ≠ ⊤ := by
      intro h
      rw [h, finrank_top, Module.finrank_fin_fun] at ih
      omega
    have hy := hg _ coeff_ne_zero_of_val_lem
    have hy0 : g (IsFinrankAbsSubmoduleLePred g k) ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
    have hinf : IsFinrankAbsSubmoduleLePred g k ⊓ K ∙ g (IsFinrankAbsSubmoduleLePred g k) = ⊥ :=
      disjoint_iff.mp ((Submodule.disjoint_span_singleton' hy0).mpr hy)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (IsFinrankAbsSubmoduleLePred g k) (K ∙ g (IsFinrankAbsSubmoduleLePred g k))
    rw [hinf, finrank_bot, add_zero, ih, finrank_span_singleton hy0] at h
    exact h

omit [NumberField K] in
theorem abs_le_of_submodule_lem_4 (g : Submodule K (Fin n → K) → Fin n → K) :
    ∀ k ≤ n, complex_analytic_mem_lem (fun i : Fin n => g (IsFinrankAbsSubmoduleLePred g i.val)) k = IsFinrankAbsSubmoduleLePred g k
  | 0, _ => by simp [complex_analytic_mem_lem, IsFinrankAbsSubmoduleLePred]
  | k + 1, hk => by
    have ih := abs_le_of_submodule_lem_4 g k (by omega)
    have hs : {j : Fin n | j.val < k + 1} = insert ⟨k, hk⟩ {j : Fin n | j.val < k} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      omega
    unfold complex_analytic_mem_lem at ih ⊢
    rw [hs, Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
    rfl

end Arithmetic2.Roth.Subspace2

end

end

section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField NumberField.mixedEmbedding Matrix Finset MeasureTheory
open scoped Classical Kronecker

section SchemesCurvesNs798

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

def wittSubspaceDef_798 : (Fin n → K) →+ (index K × Fin n → ℝ) where
  toFun z p := (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp

theorem witt_subspace_eq_lem_494 (z : Fin n → K) (p : index K × Fin n) :
    wittSubspaceDef_798 K n z p = (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1 := rfl

end SchemesCurvesNs798

section h_step_hyp_39242

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

end h_step_hyp_39242

end Arithmetic2.Roth.Subspace2

end

end

section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open Matrix MeasureTheory Finset

private theorem matrix_det_abs_eq_lem_10 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p) :
    volume (Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)) =
      ENNReal.ofReal (|G.det|⁻¹ * ∏ p, (2 * ρ p)) := by
  have diff_det_eq_of_matrix_lem_6 : LinearMap.det (Matrix.toLin' G) = G.det := LinearMap.det_toLin' G
  rw [Measure.addHaar_preimage_linearMap _ (by rwa [diff_det_eq_of_matrix_lem_6]), Real.volume_pi_Ioo, diff_det_eq_of_matrix_lem_6]
  have h2 : ∀ p, ρ p - -ρ p = 2 * ρ p := fun p => by ring
  simp only [h2]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ => by linarith [hρ p]),
    ← ENNReal.ofReal_mul (by positivity), abs_inv]

theorem det_abs_le_of_submodule_matrix_lem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p)
    (h : ∀ y ∈ L, (∀ p, |(G *ᵥ y) p| < ρ p) → y = 0) :
    ∏ p, ρ p ≤ |G.det| * ZLattice.covolume L := by
  classical
  by_contra hlt
  push_neg at hlt
  set s : Set (ι → ℝ) := Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  have core_arithmetic_prop_of_abs_lem_6 : 0 < |G.det| := abs_pos.mpr hG
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b volume
  have hF' : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) volume := hF
  have hcov := ZLattice.covolume_eq_measure_fundamentalDomain L volume hF
  have h_step_hyp_35148 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have h_step_hyp_38258 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume L) := by
    rw [hcov, measureReal_def, ENNReal.ofReal_toReal h_step_hyp_35148]
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      map_neg, Pi.neg_apply] at hx ⊢
    intro i
    have := hx i
    constructor <;> linarith [this.1, this.2]
  have hconv : Convex ℝ s :=
    (convex_pi (fun i _ => convex_Ioo (-ρ i) (ρ i))).linear_preimage (Matrix.toLin' G)
  have h_eq_hyp_9170 := ZLattice.covolume_pos L volume
  have h_eq_hyp_4868 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ Module.finrank ℝ (ι → ℝ) < volume s := by
    rw [hs, matrix_det_abs_eq_lem_10 G hG ρ hρ, h_step_hyp_38258, Module.finrank_fintype_fun_eq_card,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul h_eq_hyp_9170.le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.2 core_arithmetic_prop_of_abs_lem_6)
          (prod_pos fun p _ => by linarith [hρ p])),
      prod_mul_distrib, prod_const, card_univ]
    have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
    have h3 : ZLattice.covolume L < |G.det|⁻¹ * ∏ p, ρ p := by
      rw [lt_inv_mul_iff₀ core_arithmetic_prop_of_abs_lem_6]
      exact hlt
    calc ZLattice.covolume L * 2 ^ Fintype.card ι < (|G.det|⁻¹ * ∏ p, ρ p) * 2 ^ Fintype.card ι :=
          mul_lt_mul_of_pos_right h3 h2
      _ = |G.det|⁻¹ * (2 ^ Fintype.card ι * ∏ p, ρ p) := by ring
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF' hsymm hconv h_eq_hyp_4868
  apply hx0
  have prod_prop_lem : ∀ p, |(G *ᵥ (x : ι → ℝ)) p| < ρ p := by
    intro p
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Matrix.toLin'_apply] at hxs
    exact abs_lt.mpr (hxs p)
  exact Subtype.ext (h (x : ι → ℝ) x.2 prod_prop_lem)

end Arithmetic2.Roth.Subspace2

end

end

section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open Finset Matrix

theorem sum_eq_of_matrix_lem_134 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (t : Fin n → ℂ) (r : Fin n) :
    (M *ᵥ ∑ i, t i • x i) r = ∑ i, t i * (M *ᵥ x i) r := by
  simp [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply]

theorem card_norm_eq_zero_of_matrix_lem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ p ∈ S, ∀ t : Fin n → ℂ, (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤ ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
  classical
  have hjn : S.card - 1 < n := by
    have h1 := S.card_le_univ
    have h2 := hS.card_pos
    simp only [Fintype.card_fin] at h1
    omega
  let u : S → (Fin (S.card - 1) → ℂ) := fun r l => (M *ᵥ x (Fin.castLE hjn.le l)) r
  have h_lin_indep_not_hyp : ¬ LinearIndependent ℂ u := by
    intro hli
    have h := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at h
    have h2 := hS.card_pos
    omega
  obtain ⟨c, hc, r₀, hr₀⟩ := Fintype.not_linearIndependent_iff.mp h_lin_indep_not_hyp
  haveI : Nonempty S := hS.to_subtype
  obtain ⟨p, hp⟩ := Finite.exists_max (fun r : S => ‖c r‖)
  let c' : Fin n → ℂ := fun r => if h : r ∈ S then c ⟨r, h⟩ else 0
  have h_step_hyp_45724 : c' p = c p := by simp [c', p.2]
  have hcp : c p ≠ 0 := by
    intro h0
    have h := hp r₀
    rw [h0, norm_zero] at h
    exact hr₀ (norm_le_zero_iff.mp h)
  have hmax : ∀ r ∈ S, ‖c' r‖ ≤ ‖c' p‖ := by
    intro r hr
    have h := hp ⟨r, hr⟩
    simpa [c', hr, p.2] using h
  have hinner : ∀ i : Fin n, i.val < S.card - 1 → ∑ r ∈ S, c' r * (M *ᵥ x i) r = 0 := by
    intro i hi
    have h := congrFun hc ⟨i.val, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at h
    rw [← Finset.sum_coe_sort S]
    convert h using 2 with r
    simp [c', r.2]
  refine ⟨p, p.2, fun t ht => ?_⟩
  have hrel : ∑ r ∈ S, c' r * (M *ᵥ ∑ i, t i • x i) r = 0 := by
    simp_rw [sum_eq_of_matrix_lem_134, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < S.card - 1
    · calc ∑ r ∈ S, c' r * (t i * (M *ᵥ x i) r) = t i * ∑ r ∈ S, c' r * (M *ᵥ x i) r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hinner i hi, mul_zero]
    · simp [ht i (by omega)]
  have hsplit := Finset.add_sum_erase S (fun r => c' r * (M *ᵥ ∑ i, t i • x i) r) p.2
  rw [hrel] at hsplit
  have hneg : c' p * (M *ᵥ ∑ i, t i • x i) p =
      -∑ r ∈ S.erase p, c' r * (M *ᵥ ∑ i, t i • x i) r := by
    linear_combination hsplit
  have key : ‖c' p‖ * ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤
      ‖c' p‖ * ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    rw [← norm_mul, hneg, norm_neg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hmax r (Finset.mem_of_mem_erase hr)) (norm_nonneg _)
  exact le_of_mul_le_mul_left key (norm_pos_iff.mpr (by rwa [h_step_hyp_45724]))

theorem matrix_linear_lt_of_sum_lem_2 {n : ℕ} (A : Fin n → ℝ) (k : ℕ)
    (hA : ∀ j : Fin n, k ≤ j.val → A j ≤ ∑ i : Fin n, if i.val < j.val then A i else 0)
    (j : Fin n) (hkj : k ≤ j.val) :
    A j ≤ 2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
  have hB : ∀ m, k ≤ m → m ≤ n → (∑ i : Fin n, if i.val < m then A i else 0) ≤
      2 ^ (m - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
    intro m artin_galois_eq_lem_8704
    induction m, artin_galois_eq_lem_8704 using Nat.le_induction with
    | base => intro _; simp
    | succ m artin_galois_eq_lem_8704 ih =>
      intro hmn
      have hm : m < n := by omega
      have h_abs_hyp_36 : ∀ i : Fin n, (if i.val < m + 1 then A i else 0) =
          (if i.val < m then A i else 0) + (if i = ⟨m, hm⟩ then A i else 0) := by
        intro i
        by_cases h1 : i.val < m
        · have h2 : i ≠ ⟨m, hm⟩ := fun h => by subst h; simp at h1
          simp [h1, h2, show i.val < m + 1 by omega]
        · by_cases h3 : i.val = m
          · have h4 : i = ⟨m, hm⟩ := Fin.ext h3
            subst h4
            simp
          · have h2 : i ≠ ⟨m, hm⟩ := fun h => h3 (by rw [h])
            simp [h1, h2, show ¬ i.val < m + 1 by omega]
      have hsplit : (∑ i : Fin n, if i.val < m + 1 then A i else 0) =
          (∑ i : Fin n, if i.val < m then A i else 0) + A ⟨m, hm⟩ := by
        rw [Finset.sum_congr rfl (fun i _ => h_abs_hyp_36 i), Finset.sum_add_distrib]
        simp
      have h1 : A ⟨m, hm⟩ ≤ ∑ i : Fin n, if i.val < m then A i else 0 := hA ⟨m, hm⟩ artin_galois_eq_lem_8704
      have h2 := ih (by omega)
      rw [hsplit, show m + 1 - k = m - k + 1 by omega, pow_succ]
      nlinarith [h1, h2]
  exact (hA j hkj).trans (hB j.val hkj j.isLt.le)

theorem abs_eq_lem_998 : IsMatrixNormSumExistsPred2 := by
  intro n M x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Equiv.refl _, fun _ _ _ j => j.elim0⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  classical
  have core_arithmetic_exists_lem_630 := fun S hS => card_norm_eq_zero_of_matrix_lem M x S hS
  let f : Finset (Fin n) → Fin n := fun S => if hS : S.Nonempty then (core_arithmetic_exists_lem_630 S hS).choose else 0
  have hf : ∀ S : Finset (Fin n), S.Nonempty → f S ∈ S ∧ ∀ t : Fin n → ℂ,
      (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (f S)‖ ≤ ∑ r ∈ S.erase (f S), ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    intro S hS
    simp only [f, dif_pos hS]
    exact (core_arithmetic_exists_lem_630 S hS).choose_spec
  let g : ℕ → Finset (Fin n) := fun m =>
    Nat.rec (motive := fun _ => Finset (Fin n)) Finset.univ (fun _ T => T.erase (f T)) m
  have hgs : ∀ m, g (m + 1) = (g m).erase (f (g m)) := fun _ => rfl
  have h_step_hyp_59520 : ∀ m, (g m).card = n - m := by
    intro m
    induction m with
    | zero => simp [g]
    | succ m ih =>
      rw [hgs]
      by_cases coeff_ne_zero_of_val_lem : (g m).Nonempty
      · rw [Finset.card_erase_of_mem (hf _ coeff_ne_zero_of_val_lem).1, ih]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
        rw [coeff_ne_zero_of_val_lem] at ih ⊢
        simp only [Finset.erase_empty, Finset.card_empty] at ih ⊢
        omega
  have h_step_hyp_1074 : Antitone g := antitone_nat_of_succ_le fun m => by
    rw [hgs]; exact Finset.erase_subset _ _
  let π₀ : Fin n → Fin n := fun j => f (g (n - 1 - j.val))
  have coeff_ne_zero_of_val_lem : ∀ j : Fin n, (g (n - 1 - j.val)).Nonempty := by
    intro j; rw [← Finset.card_pos, h_step_hyp_59520]; omega
  have hmem : ∀ j : Fin n, π₀ j ∈ g (n - 1 - j.val) := fun j => (hf _ (coeff_ne_zero_of_val_lem j)).1
  have hnext : ∀ j : Fin n, g (n - j.val) = (g (n - 1 - j.val)).erase (π₀ j) := by
    intro j
    rw [show n - j.val = (n - 1 - j.val) + 1 by omega]
  have hlt : ∀ i j : Fin n, i.val < j.val → π₀ i ∈ g (n - j.val) := fun i j h =>
    h_step_hyp_1074 (show n - j.val ≤ n - 1 - i.val by omega) (hmem i)
  have hinj : Function.Injective π₀ := by
    intro i j hij
    by_contra hij'
    rcases Nat.lt_or_gt_of_ne (fun h => hij' (Fin.ext h)) with h | h
    · have h' := hlt i j h
      rw [hij, hnext j] at h'
      exact (Finset.mem_erase.mp h').1 rfl
    · have h' := hlt j i h
      rw [← hij, hnext i] at h'
      exact (Finset.mem_erase.mp h').1 rfl
  have himage : ∀ j : Fin n,
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).image π₀ = g (n - j.val) := by
    intro j
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact hlt i j (Finset.mem_filter.mp hi).2
    · rw [h_step_hyp_59520, Finset.card_image_of_injective _ hinj, Fin.card_filter_val_lt]
      omega
  have hsum : ∀ (a : Fin n → ℝ) (j : Fin n),
      ∑ r ∈ g (n - j.val), a r = ∑ i : Fin n, if i.val < j.val then a (π₀ i) else 0 := by
    intro a j
    rw [← himage j, Finset.sum_image hinj.injOn, Finset.sum_filter]
  have artin_galois_le_lem_3434 : ∀ (j : Fin n) (t : Fin n → ℂ), (∀ i : Fin n, j.val ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ i : Fin n, if i.val < j.val then ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖ else 0 := by
    intro j t ht
    have hc : (g (n - 1 - j.val)).card - 1 = j.val := by rw [h_step_hyp_59520]; omega
    have h : ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ r ∈ (g (n - 1 - j.val)).erase (π₀ j), ‖(M *ᵥ ∑ i, t i • x i) r‖ :=
      (hf _ (coeff_ne_zero_of_val_lem j)).2 t (by rw [hc]; exact ht)
    rw [← hnext j, hsum (fun r => ‖(M *ᵥ ∑ l, t l • x l) r‖) j] at h
    exact h
  refine ⟨Equiv.ofBijective π₀ (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro k t ht j hkj
  exact matrix_linear_lt_of_sum_lem_2 (fun i => ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖) k
    (fun j' hj' => artin_galois_le_lem_3434 j' t (fun i hi => ht i (by omega))) j hkj

end Arithmetic2.Roth.Subspace2

end

end
