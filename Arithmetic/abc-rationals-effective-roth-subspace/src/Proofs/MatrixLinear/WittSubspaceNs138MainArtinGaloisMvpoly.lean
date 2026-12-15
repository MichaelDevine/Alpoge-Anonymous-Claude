import Proofs.WittSubspace.WittSubspaceNs138AtPrimeWittSubspaceAt
import Proofs.WittSubspace.WittSubspaceDegreesNs8DegreesWittSubspaceMemPart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.EffectiveForm
  PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceDegreesNs8
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Main

private theorem artin_galois_prop_of_mvpoly_poly_lem_312 {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : CoreArithmeticModelNs g 𝓜 I) : CoreArithmeticModelNs
        g' 𝓜 I := by
  unfold CoreArithmeticModelNs WittSubspaceNs86.IsWittSubspacePropPred4 PolynomialRingsNs1488 Bounded2 at *
  obtain ⟨h1, h2, hb1, hb2, ⟨h_mem_hyp_4052, h_step_hyp_38566⟩, h_le_hyp_14844, h_step_hyp_34224⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨h_mem_hyp_4052.trans hg, fun k => ⟨(h_step_hyp_38566 k).1.trans hg, (h_step_hyp_38566 k).2.trans hp⟩⟩,
    fun f => ⟨(h_le_hyp_14844 f).1.trans hg, fun k => ⟨((h_le_hyp_14844 f).2 k).1.trans hg, ((h_le_hyp_14844 f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(h_step_hyp_34224 β).1.trans hg, (h_step_hyp_34224 β).2.trans hp⟩⟩

private theorem polynomial_rings_le_lem_1446 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold coreArithmeticDef_1626
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4

private theorem matrix_linear_le_lem_2250 {a : ℕ} {G G' : ℕ → ℕ} (core_arithmetic_exists_lem_630 : CoreArithmeticNs24 a G G') {g d E : ℕ}
    (matrix_linear_eq_lem_5466 : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := core_arithmetic_exists_lem_630.1
  have h_le_hyp_7894 : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (h_le_hyp_7894 x).trans (polynomial_rings_le_lem_1446 hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (polynomial_rings_le_lem_1446 hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (core_arithmetic_exists_lem_630.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have h_norm_le_hyp_32 : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have h_tendsto_hyp_40 := polynomial_rings_le_lem_1446 hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (matrix_linear_eq_lem_5466.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (matrix_linear_eq_lem_5466.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega

theorem matrix_linear_eq_lem_10036 : WittSubspaceDegreesNs8 := by
  intro a G G' core_arithmetic_exists_lem_630 hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : CoreArithmeticModelNs (2 * g) 𝓜 I := artin_galois_prop_of_mvpoly_poly_lem_312 (by omega) hV
  obtain ⟨hM, h_step_hyp_27300, hB⟩ := hV
  unfold WittSubspaceNs86.IsWittSubspacePropPred4 PolynomialRingsNs1488 Bounded2 at hB
  obtain ⟨E, hE, matrix_eq_zero_lem_168⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have matrix_linear_eq_lem_5466 : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨h_le_hyp_4398, hPb⟩ := matrix_linear_le_lem_2250 core_arithmetic_exists_lem_630 matrix_linear_eq_lem_5466 hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (WittSubspaceDegreesNs8.polyDef_94 hm1 i) : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : ι => m + 1) ∈ IsSubmoduleAbsLePred p _ _ 1 w :=
    fun i => by
      rw [hw, ← WittSubspaceDegreesNs8.witt_subspace_eq_lem_1442 (p := p) hm1 i]
      exact WittSubspaceDegreesNs8.supp_coeff_le_lem_12 _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := h_step_hyp_27300
  set h_step_hyp_21094 : CoreArithmeticNs16 (AlgClosureLoc6 p) (fun _ : Φ => m + 1) :=
    X (WittSubspaceDegreesNs8.polyDef_94 hm1 a₁) - X (WittSubspaceDegreesNs8.polyDef_94 hm1 a₂) with h_le_hyp_782
  have h_eq_hyp_7786 : h_step_hyp_21094 ∈ IsSubmoduleAbsLePred p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * h_step_hyp_21094 ^ (i : ℕ) ∈ IsSubmoduleAbsLePred p (fun _ : Φ => m + 1) (AlgClosureLoc6 p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine WittSubspaceDegreesNs8.witt_subspace_mem_lem_32 ?_ (witt_subspace_mem_lem_190 hP (abs_mem_lem_232 h_eq_hyp_7786 i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans matrix_linear_eq_lem_5466)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M h_log_hyp_324 h_exp_hyp_50 using fun i : Fin d => matrix_eq_zero_lem_168 p c hc (P * h_step_hyp_21094 ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at h_exp_hyp_50
  obtain ⟨CoreArithmeticNs3660, h_le_hyp_6800⟩ : ∃ CoreArithmeticNs3660 : Matrix (Fin d) (Fin d) (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = CoreArithmeticNs3660 i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [h_le_hyp_6800] at h_log_hyp_324 h_exp_hyp_50
  let pull : (CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => m + 1) →ₐ[AlgClosureLoc6 p] CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Φ => m + 1 :=
    aeval fun u => X (WittSubspaceDegreesNs8.IsWittSubspaceLtPred60 (𝓜.fr 𝓜.root) u)
  have h_step_hyp_18460 : ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S)
      (Θ : WittVector p S) (v : ArtinGaloisNs1088 p Φ S), ArtinGaloisNs1010 𝓜 p c T Θ v →
      (∀ Q, ev (AlgClosureLoc6 p) _ v (pull Q) = ev (AlgClosureLoc6 p) _ T Q) ∧ ev (AlgClosureLoc6 p) _ v h_step_hyp_21094 = Θ.coeff 0 := by
    intro S _ _ T Θ v matrix_linear_exists_lem_288
    have h_exists_hyp_278 : IsMvpolyPolyPropPred66 I fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g) :=
      WittSubspaceDegreesNs8.witt_subspace_eq_of_mvpoly_poly_lem_222 (WittVector.map (algebraMap (AlgClosureLoc6 p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v h_exists_hyp_278 matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1 matrix_linear_exists_lem_288.2.2
    have hK' := hK (WittVector p S) _ T Θ v h_exists_hyp_278 matrix_linear_exists_lem_288.1 matrix_linear_exists_lem_288.2.1 matrix_linear_exists_lem_288.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (AlgClosureLoc6 p) (fun _ : Φ => m + 1) v).comp pull = ev (AlgClosureLoc6 p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [ideal_eq_lem_354, ideal_eq_lem_354]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [h_le_hyp_782, map_sub, ideal_eq_lem_354, ideal_eq_lem_354, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := WittSubspaceDegreesNs8.IsWittSubspaceLtPred p (m + 1) hm1 c 𝓜.dl with hδ
  have h_step_hyp_6228 : ∀ (S : Type) [CommRing S] [Algebra (AlgClosureLoc6 p) S] (T : ArtinGaloisNs1088 p (Fin s) S) (Θ : WittVector p S)
      (v : ArtinGaloisNs1088 p Φ S), ArtinGaloisNs1010 𝓜 p c T Θ v → IsUnit (ev (AlgClosureLoc6 p) _ T δ) := fun S _ _ T Θ v matrix_linear_exists_lem_288 => by
    rw [hδ, WittSubspaceDegreesNs8.witt_coeff_eq_of_mvpoly_poly_lem_2]
    exact matrix_linear_exists_lem_288.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases prop_fld_1244 : δ = 0
  · refine ⟨1, WittSubspaceDegreesNs8.witt_subspace_mem_lem_32
      (by positivity) WittSubspaceDegreesNs8.witt_subspace_mem_lem_580, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v matrix_linear_exists_lem_288
    have hu := h_step_hyp_6228 S T Θ v matrix_linear_exists_lem_288
    rw [prop_fld_1244, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := CoreArithmeticNs3660.charpoly with hχ
  have h_step_hyp_23934 : ∀ k, χ.coeff k ∈ IsSubmoduleAbsLePred p _ _ 1 ((d : ℝ) * b) :=
    WittSubspaceDegreesNs8.coeff_mem_of_matrix_lem CoreArithmeticNs3660 (Nat.cast_nonneg _) fun i j => h_log_hyp_324 i j
  have h_step_hyp_18116 : δ ∈ IsSubmoduleAbsLePred p _ _ 1 ((g : ℝ) * w) := by
    have h_exp_hyp_160 : δ = eval₂ (Int.castRingHom _)
        (Sum.elim
            (fun g => C ((c g).coeff 0)) fun i => X (WittSubspaceDegreesNs8.polyDef_94 hm1 i)) 𝓜.dl := rfl
    have h := WittSubspaceDegreesNs8.tot_deg_mem_of_mvpoly_poly_lem_2 (p := p) 𝓜.dl
      (Sum.elim
          (fun g => C ((c g).coeff 0)) fun i => X (WittSubspaceDegreesNs8.polyDef_94 hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact WittSubspaceDegreesNs8.witt_subspace_mem_lem_32 hw0 (WittSubspaceDegreesNs8.supp_coeff_sum_mem_lem_50 _)
        | inr i => exact hX i
    rw [h_exp_hyp_160]
    exact WittSubspaceDegreesNs8.witt_subspace_mem_lem_32 (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : CoreArithmeticNs16 (AlgClosureLoc6 p) fun _ : Fin s => m + 1}, Q ∈ IsSubmoduleAbsLePred p _ _ 1 x →
      pull Q ∈ IsSubmoduleAbsLePred p (fun _ : Φ => m + 1) (AlgClosureLoc6 p) 1 x := fun hQ =>
    WittSubspaceDegreesNs8.witt_subspace_mem_of_mvpoly_poly_lem_32 _
        (fun u => by rw [← WittSubspaceDegreesNs8.witt_subspace_eq_lem_3074 (𝓜.fr 𝓜.root) u]; exact WittSubspaceDegreesNs8.supp_coeff_le_lem_12 _) hQ
  set PolynomialRingsNs280 := pull δ ^ (E * p ^ m) with h_step_hyp_24056
  have h_mem_hyp_736 : PolynomialRingsNs280 ∈ IsSubmoduleAbsLePred p _ _ 1 ((E : ℝ) * g) := by
    refine WittSubspaceDegreesNs8.witt_subspace_mem_lem_32 (le_of_eq ?_) (abs_mem_lem_232 (hpd h_step_hyp_18116) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(PolynomialRingsNs280 * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (PolynomialRingsNs280 * P) ^ k) with hP'
  have h_coeff_hyp_86 : P' ∈ IsSubmoduleAbsLePred p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (witt_subspace_mem_lem_190 h_mem_hyp_736 (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine WittSubspaceDegreesNs8.witt_subspace_mem_lem_32 ?_ (witt_subspace_mem_lem_190 (hpd (h_step_hyp_23934 (k + 1))) (abs_mem_lem_232 (witt_subspace_mem_lem_190 h_mem_hyp_736 hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, WittSubspaceDegreesNs8.witt_subspace_mem_lem_32 (by exact_mod_cast h_le_hyp_4398) (h_step_hyp_23934 0), P',
    WittSubspaceDegreesNs8.witt_subspace_mem_lem_32 (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) h_coeff_hyp_86, ?_, ?_⟩
  · have diff_det_eq_of_matrix_lem_6 : CoreArithmeticNs3660.det ≠ 0 := by
      obtain ⟨IsCoreArithmeticEqPred1610, h_witt_hyp_24, val_iff_lem_340, h_step_hyp_9004, h_step_hyp_98, h_step_hyp_36694⟩ := WittSubspaceDegreesNs8.witt_exists_of_mvpoly_poly_lem 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors prop_fld_1244)
      have hpu := h_step_hyp_18460 _ IsCoreArithmeticEqPred1610 h_witt_hyp_24 val_iff_lem_340 h_step_hyp_9004
      have artin_galois_le_lem_3434 : ∀ i : Fin d, ((mvpolyPolyDef_56 (fun g => WittVector.map
          (algebraMap (AlgClosureLoc6 p) (AdjoinRoot (WittSubspaceDegreesNs8.polyDef_98 𝓜 hm1 c))) (c g)) IsCoreArithmeticEqPred1610 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (AlgClosureLoc6 p) _ val_iff_lem_340 P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (CoreArithmeticNs3660 i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := h_exp_hyp_50 i _ IsCoreArithmeticEqPred1610 h_witt_hyp_24 val_iff_lem_340 h_step_hyp_9004
        rw [map_mul, map_pow, hpu.2, h_step_hyp_36694] at h
        simp only [h_step_hyp_98] at h
        rw [mul_assoc]
        exact h
      generalize h_step_hyp_306 : ((mvpolyPolyDef_56 (fun g => WittVector.map
          (algebraMap (AlgClosureLoc6 p) (AdjoinRoot (WittSubspaceDegreesNs8.polyDef_98 𝓜 hm1 c))) (c g)) IsCoreArithmeticEqPred1610 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (AlgClosureLoc6 p) _ val_iff_lem_340 P) = log_eventually_fld at artin_galois_le_lem_3434
      have h_step_hyp_18768 := WittSubspaceDegreesNs8.witt_mvpoly_poly_exists_lem_2 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' h_step_hyp_18768).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, WittSubspaceDegreesNs8.polyDef_98, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' h_step_hyp_18768).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have h_eq_hyp_8270 : Algebra.leftMulMatrix bs log_eventually_fld =
          (CoreArithmeticNs3660.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, artin_galois_le_lem_3434 j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (WittSubspaceDegreesNs8.polyDef_98 𝓜
            hm1 c))
              (algebraMap _ _ (CoreArithmeticNs3660 j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (CoreArithmeticNs3660 j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) log_eventually_fld = algebraMap _ (Localization.Away δ) CoreArithmeticNs3660.det := by
        rw [Algebra.norm_eq_matrix_det bs, h_eq_hyp_8270, Matrix.det_transpose, RingHom.map_det]
        rfl
      have coeff_ne_zero_of_val_lem := WittSubspaceDegreesNs8.witt_subspace_prop_of_inj_lem_4 𝓜 hm1 c prop_fld_1244 IsCoreArithmeticEqPred1610 h_step_hyp_98 log_eventually_fld fun Ω _ _ ψ hinj => by
        have mvpoly_poly_coeff_eq_lem_106 := WittSubspaceDegreesNs8.witt_subspace_eq_lem_2578 𝓜 (WittVector.map (ψ : _ →+* Ω)) h_step_hyp_9004
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (AlgClosureLoc6 p) (AdjoinRoot (WittSubspaceDegreesNs8.polyDef_98 𝓜 hm1 c))) (c
                g))) =
            fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at mvpoly_poly_coeff_eq_lem_106
        have hP0 := hgen Ω _ _ _ mvpoly_poly_coeff_eq_lem_106 hinj
        have h1 : ψ (ev (AlgClosureLoc6 p) _ IsCoreArithmeticEqPred1610 δ) =
            ev (AlgClosureLoc6 p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (IsCoreArithmeticEqPred1610 i)) δ :=
          witt_eq_lem_238 ψ IsCoreArithmeticEqPred1610 δ
        rw [hδ, WittSubspaceDegreesNs8.witt_coeff_eq_of_mvpoly_poly_lem_2, WittSubspaceDegreesNs8.witt_coeff_eq_of_mvpoly_poly_lem_2] at h1
        rw [← h_step_hyp_306, map_mul, map_pow, h1, witt_eq_lem_238]
        have hu := mvpoly_poly_coeff_eq_lem_106.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply coeff_ne_zero_of_val_lem
      rw [hnorm, h0, map_zero]
    intro h0
    apply diff_det_eq_of_matrix_lem_6
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v matrix_linear_exists_lem_288
    obtain ⟨analyticMatrixDef, h_step_hyp_13444⟩ := h_step_hyp_18460 S T Θ v matrix_linear_exists_lem_288
    have h_step_hyp_54178 : ev (AlgClosureLoc6 p) _ v PolynomialRingsNs280 =
        (mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [h_step_hyp_24056, map_pow, analyticMatrixDef, hδ, WittSubspaceDegreesNs8.witt_coeff_eq_of_mvpoly_poly_lem_2]
    have artin_galois_le_lem_3434 : ∀ i : Fin d, ∑ j, ev (AlgClosureLoc6 p) _ T (CoreArithmeticNs3660 i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (AlgClosureLoc6 p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← h_exp_hyp_50 i S T Θ v matrix_linear_exists_lem_288, map_mul, map_pow, h_step_hyp_13444]
      ring
    generalize (mvpolyPolyDef_56
        (fun g => WittVector.map (algebraMap (AlgClosureLoc6 p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at artin_galois_le_lem_3434 h_step_hyp_54178
    rcases Nat.eq_zero_or_pos d with core_arithmetic_exists_lem_828 | h_lt_hyp_842
    · have val_fld_3716 : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 core_arithmetic_exists_lem_828
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) matrix_linear_exists_lem_288.2.1
      simp only [val_fld_3716, mvpolyPolyDef_1012, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have abelianHeightsDef_556 : (CoreArithmeticNs3660.map (ev (AlgClosureLoc6 p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (AlgClosureLoc6 p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact artin_galois_le_lem_3434 i
    have h_le_hyp_9776 := WittSubspaceDegreesNs8.poly_eq_of_matrix_lem_2 _ w' _ abelianHeightsDef_556
      (CoreArithmeticNs3660.map (ev (AlgClosureLoc6 p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at h_le_hyp_9776
    have h0 := congrFun h_le_hyp_9776 ⟨0, h_lt_hyp_842⟩
    have hlt : (χ.map (ev (AlgClosureLoc6 p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (AlgClosureLoc6 p) _ T (χ.coeff (k + 1)) * (D * ev (AlgClosureLoc6 p) _ v P) ^ (k + 1) =
        (D * ev (AlgClosureLoc6 p) _ v P) *
          ∑ k ∈ Finset.range d, ev (AlgClosureLoc6 p) _ T (χ.coeff (k + 1)) * (D * ev (AlgClosureLoc6 p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, analyticMatrixDef, h_step_hyp_54178]
    linear_combination (-1 : S) * h0 - hs

end Main

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
