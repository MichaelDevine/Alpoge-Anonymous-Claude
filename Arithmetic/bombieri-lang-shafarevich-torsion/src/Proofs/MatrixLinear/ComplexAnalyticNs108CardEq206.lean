import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart4
import Proofs.MatrixLinear.ComplexAnalyticNs108LinIndepSubmodule
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsExists
import Proofs.MatrixLinear.ComplexAnalyticNs108DetEqMatrix
import Proofs.CombinatoricsGraph.ComplexAnalyticNs108CombinatoricsGraphLe
import Proofs.MatrixLinear.ComplexAnalyticNs108CardMatrix
import Proofs.MatrixLinear.GGenMatrixLinearEq
import Proofs.MatrixLinear.GSubmoduleMem328
import Proofs.MatrixLinear.GMatrixLinearMem
import Proofs.MatrixLinear.GMatrixLinearMemPart2
set_option autoImplicit false
noncomputable section
section
open Matrix
namespace MatrixLinearNs2372.ComplexAnalyticNs108
theorem card_eq_lem_206 : LinIndepSubmoduleCardStruct := by
  intro p _ R₀ hR hg₀
  refine ⟨2 * Fintype.card p ^ 2 + 4 * Fintype.card p + 1, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hg₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun B hB => ?_⟩
  set P := Fintype.card p with hP
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have h_le_hyp_15198 : (P : ℝ) + 1 ≤ B ^ P := by
    have h1 : ((P + 1 : ℕ) : ℝ) ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := P)
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hB P)
  have hfac : ∀ n ≤ P, (n.factorial : ℝ) ≤ B ^ (P * P) := fun n hn => by
    have h1 : (n.factorial : ℝ) ≤ (P : ℝ) ^ P := by
      exact_mod_cast (Nat.factorial_le hn).trans (Nat.factorial_le_pow P)
    calc (n.factorial : ℝ) ≤ (P : ℝ) ^ P := h1
      _ ≤ (B ^ P) ^ P := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) P
      _ = B ^ (P * P) := by rw [← pow_mul]
  have hb1 : (1 : ℝ) ≤ (P : ℝ) * B ^ 2 + 1 := by
    have : (0 : ℝ) ≤ (P : ℝ) * B ^ 2 := by positivity
    linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n ≤ P, ((P : ℝ) * B ^ 2 + 1) ^ n ≤ B ^ (P * (P + 2)) := fun n hn => by
    have val_fld_2436 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    have h1 : (P : ℝ) * B ^ 2 + 1 ≤ B ^ (P + 2) := by
      rw [pow_add]; nlinarith
    calc ((P : ℝ) * B ^ 2 + 1) ^ n ≤ ((P : ℝ) * B ^ 2 + 1) ^ P := pow_le_pow_right₀ hb1 hn
      _ ≤ (B ^ (P + 2)) ^ P := pow_le_pow_left₀ (by linarith) h1 P
      _ = B ^ (P * (P + 2)) := by rw [← pow_mul, mul_comm]
  constructor
  · intro n x hx hli t μ ht i
    have h_le_hyp_10786 : n ≤ P := by
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have hp : Nonempty p := by
      rw [← Fintype.card_pos_iff, ← hP]; have := i.2; omega
    obtain ⟨a⟩ := hp
    have hμ : 0 ≤ μ := (abs_nonneg _).trans (ht a)
    have h := card_abs_le_of_lin_indep_lem B hB1 x hx hli t μ ht i
    have hn' : (n : ℝ) ≤ B ^ P := by
      have : (n : ℝ) ≤ P := by exact_mod_cast h_le_hyp_10786
      linarith
    have hP' : (P : ℝ) ≤ B ^ P := by linarith
    refine h.trans ?_
    calc ((n : ℝ) * (n.factorial * ((P : ℝ) * B ^ 2 + 1) ^ n)) * ((P : ℝ) * B * μ)
        ≤ (B ^ P * (B ^ (P * P) * B ^ (P * (P + 2)))) * (B ^ P * B * μ) := by
          gcongr
          · exact hfac n h_le_hyp_10786
          · exact deriv_coeff_nat_deg_le_lem_6 n h_le_hyp_10786
      _ = B ^ (2 * P ^ 2 + 4 * P + 1) * μ := by
          rw [← pow_succ, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          ring
  · intro s hs
    obtain ⟨Δ, hΔ, h_step_hyp_30862, h_not_hyp_102⟩ := submodule_card_le_of_abs_lem B hB1 s hs
    refine ⟨Δ, hΔ, h_step_hyp_30862.trans ?_, h_not_hyp_102⟩
    calc (P.factorial : ℝ) * ((P : ℝ) * B ^ 2 + 1) ^ P ≤ B ^ (P * P) * B ^ (P * (P + 2)) :=
          mul_le_mul (hfac P le_rfl) (deriv_coeff_nat_deg_le_lem_6 P le_rfl) (by positivity) (by positivity)
      _ = B ^ (P * P + P * (P + 2)) := (pow_add _ _ _).symm
      _ ≤ B ^ (2 * P ^ 2 + 4 * P + 1) := pow_le_pow_right₀ hB1 (by nlinarith)
end MatrixLinearNs2372.ComplexAnalyticNs108
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
theorem matrix_linear_eq_lem_12738 : MatrixStruct18 → LinIndepSubmoduleCardStruct → IsPrimeExistsPred82 := by
  classical
  intro pos gram g R₀ hR hg₀
  let p := (artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g)
  have b₀ : Fintype.card p ≤ CoreArithmeticNs1418.E 1 R₀ := CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (CoreArithmeticNs1418.Le.card_exists_lem_14 (CoreArithmeticNs1418.Le.coreArithmeticDef_56 hg₀))
  obtain ⟨c₀, b₁, hc₀⟩ := gram p _ (hR.E 1) b₀
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at b₁
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 2) b₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 2) b₁)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  let u : PlacedSiteTensor g ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ PlacedSiteTensor g ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : IsMatrixLinearExistsPred384 fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (combinatorics_graph_le_lem_1966 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | CoreArithmeticNs1746 l (φ (y (γ * w j)))}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ a b
  let ψ : (p → ℤ) →+ ℤ := (AddMonoidHom.mk' (fun z : PlacedSiteTensor g ℤ => z a b) fun _ _ => rfl).comp
    (φ.comp ((AddMonoidHom.id _ + 4 • M).comp u'))
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) a b := fun ε => by
    rw [hM]
    rfl
  have h2 := hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _)
  have h3 : ∀ z ∈ Submodule.span ℤ ((fun j => u (y (w j))) '' s), (l : ℤ) ∣ ψ z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [hψ]
      exact (Set.mem_toFinset.1 (hsub hj)) a b
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
    | smul r _ _ h => rw [map_zsmul]; exact Dvd.dvd.mul_left h r
  have h4 := h3 _ h2
  rw [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  refine ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd h4).resolve_left fun h => hN ?_
  exact (Int.natCast_dvd_natCast.1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩))
end MatrixLinearNs2372.ComplexAnalyticNs108
end

section
set_option linter.deprecated false
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}
theorem matrix_linear_eq_lem_3784 : IsMatrixLinearEqPred1402 → IsMatrixLinearExistsPred168 := by
  intro sum_iff_lem_44 g R₀ hR hg₀
  obtain ⟨hmul, matrix_linear_le_lem_796, -⟩ := sum_iff_lem_44 g
  set N := Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) with hN
  refine ⟨Module.finrank ℝ (PlacedSiteTensor g ℝ) + 2 * (N + 2), (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hg₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    rw [Module.finrank_matrix, Module.finrank_self, hN]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : AbelianHeightsNs314 1 (1 : PlacedSiteTensor g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* IsMultiplicativeSpectrumPoint g, (∀ a ∈ A, AbelianHeightsNs314 B (τ a).1 ∧ AbelianHeightsNs314 B (τ a)⁻¹.1) → ∀ k γ, ConvexMeasureNs104 A k γ →
        AbelianHeightsNs314 (B ^ ((N + 2) * k)) (complexAnalyticDef_70 (τ γ)) ∧ AbelianHeightsNs314 (B ^ ((N + 2) * k)) (complexAnalyticDef_70 (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, h_step_hyp_36432, rfl⟩
      suffices h : AbelianHeightsNs314 (B ^ ((N + 2) * L.length)) (complexAnalyticDef_70 (τ L.prod)) ∧ AbelianHeightsNs314 (B ^ ((N + 2) * L.length)) (complexAnalyticDef_70 (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨matrix_linear_eq_of_matrix_lem_1150 h.1 this, matrix_linear_eq_of_matrix_lem_1150 h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [matrix_linear_le_lem_796] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_step_hyp_36432 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_step_hyp_36432 δ List.mem_cons_self)
        have core_arithmetic_eq_lem_23628 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem (finrank_submodule_exists_lem_8 h4 h5) h2) core_arithmetic_eq_lem_23628,
          matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem h3 (finrank_submodule_exists_lem_8 h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (PlacedSiteTensor g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem (card_prop_of_matrix_lem h2 hy) h4) ?_, matrix_linear_eq_of_matrix_lem_1150 h2 h5, matrix_linear_eq_of_matrix_lem_1150 h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (PlacedSiteTensor g ℝ) * (k + 1))])
  set o : G → PlacedSiteTensor g ℤ := fun γ => complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : PlacedSiteTensor g ℤ, submoduleDef_244 (a * b) = submoduleDef_244 a * submoduleDef_244 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (PlacedSiteTensor g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // ConvexMeasureNs104 A k γ} => submoduleDef_244 (o γ))
  have matrix_linear_mem_lem_2754 : ∀ k m γ, k ≤ m → ConvexMeasureNs104 A k γ → ConvexMeasureNs104 A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := finrank_exists_of_submodule_lem_12 U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, matrix_linear_mem_lem_2754 _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have core_arithmetic_exists_lem_630 : ∀ a γ, submoduleDef_244 (o (a * γ)) = submoduleDef_244 (complexAnalyticDef_70 (σ a)) * submoduleDef_244 (o γ) * submoduleDef_244 (complexAnalyticDef_70 (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have core_arithmetic_eq_lem_7230 : ∀ γ ∈ Submonoid.closure A, submoduleDef_244 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [core_arithmetic_exists_lem_630]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (submoduleDef_244 (complexAnalyticDef_70 (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (submoduleDef_244 (complexAnalyticDef_70 (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, core_arithmetic_exists_lem_630 _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // ConvexMeasureNs104 A k γ} => submoduleDef_244 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => matrix_linear_mem_lem_2754 _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (mvpoly_poly_submodule_exists_lem_6.symm.le (core_arithmetic_eq_lem_7230 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end MatrixLinearNs2372.ComplexAnalyticNs108
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem matrix_linear_eq_lem_8430 : coefficientNorm → ArtinGaloisNs1838 → ConvexMeasureNs386 → MatrixLinearNs992 → IsMatrixLinearEqPred1402 → IsMatrixLinearExistsPred240 → IsMatrixLinearExistsPred508 := fun l1 _ core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 _ t2 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) + 1, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hg₀)
    refine CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, polynomial_rings_exists_lem_148⟩ := core_arithmetic_le_lem_6338 g 𝔩 τ hn
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := polynomial_rings_exists_lem_148 N v hp
  change ∀ Y, matrix_linear_exists_lem_20 (submoduleDef_244 v) Y ∈ _ at mvpoly_poly_eq_lem_1986
  change ∀ Y ∈ _, matrix_linear_exists_lem_20 (submoduleDef_244 v) Y = _ at polynomial_rings_eq_lem_4406
  change ∀ Y Z, (matrix_linear_exists_lem_20 (submoduleDef_244 v) Y * Z).trace = (Y * matrix_linear_exists_lem_20 (submoduleDef_244 v) Z).trace at polynomial_rings_eq_lem_3516
  change ∀ Y, matrix_linear_exists_lem_20 (submoduleDef_244 v) _ = _ * matrix_linear_exists_lem_20 (submoduleDef_244 v) Y - matrix_linear_exists_lem_20 (submoduleDef_244 v) Y * _ at polynomial_rings_exists_lem_690
  change ∀ A B, polynomialRingsDef_562 A ⬝ᵥ H *ᵥ polynomialRingsDef_562 B = _ at matrix_linear_ne_zero_lem_334
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have core_arithmetic_eq_lem_15176 : submoduleDef_244 v * submoduleDef_244 v = (N : ℝ) • submoduleDef_244 v := matrix_eq_lem_816 fun Y => by rw [matrix_linear_eq_lem_12602, artin_galois_eq_lem_66, polynomial_rings_eq_lem_4406 _ (mvpoly_poly_eq_lem_1986 Y)]
  have matrix_eq_zero_lem_168 := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ matrixLinearDef_666 𝔩, ∀ B, polynomialRingsDef_562 Y ⬝ᵥ H *ᵥ polynomialRingsDef_562 B = (artinGaloisDef_132 τ * Y * artinGaloisDef_132 τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (submodule_abs_mem_lem_8 core_arithmetic_le_lem_2090 hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * artinGaloisDef_132 τ * B * artinGaloisDef_132 τ) = Y * artinGaloisDef_132 τ * B * artinGaloisDef_132 τ := by
      linear_combination (norm := noncomm_ring) -(matrix_eq_zero_lem_168 * Y * artinGaloisDef_132 τ * B * artinGaloisDef_132 τ)
    rw [matrix_linear_ne_zero_lem_334, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (submoduleDef_244 v)ᵀ * H * submoduleDef_244 v = (N : ℝ) • ((submoduleDef_244 v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (mvpoly_poly_eq_lem_1986 (subsetEqualIndicator x)) (subsetEqualIndicator y)
    have e2 := k _ (mvpoly_poly_eq_lem_1986 (subsetEqualIndicator x)) (matrix_linear_exists_lem_20 (submoduleDef_244 v) (subsetEqualIndicator y))
    rw [← polynomial_rings_eq_lem_3516, polynomial_rings_eq_lem_4406 _ (a1 _ (mvpoly_poly_eq_lem_1986 (subsetEqualIndicator x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (submoduleDef_244 v *ᵥ x) ⬝ᵥ H *ᵥ (submoduleDef_244 v *ᵥ y) = _ • ((submoduleDef_244 v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (submoduleDef_244 v)ᵀ * H = H * submoduleDef_244 v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, matrix_linear_eq_of_matrix_lem_1126 hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := card_le_of_matrix_lem_12 hH hN hs core_arithmetic_eq_lem_15176
  refine ⟨matrix_eq_lem_816 fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((core_arithmetic_le_lem_2090 g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α h_step_hyp_27536 hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [core_arithmetic_eq_lem_20202, matrix_linear_eq_lem_3422, matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_22550, abelian_heights_eq_zero_lem_122, polynomial_rings_exists_lem_690, sub_self]
  · rw [witt_subspace_eq_lem_336, witt_subspace_eq_lem_336]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (matrix_linear_lt_of_matrix_lem_10 hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine artin_galois_le_lem_50 (matrix_iff_lem_2.1 (f2 _ (core_arithmetic_exists_lem_182 B h).1 (core_arithmetic_exists_lem_182 B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => matrix_linear_exists_lem_20 z (toR A)) hx
    simp only [core_arithmetic_eq_lem_20202, matrix_linear_eq_lem_3422, matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_22550, abelian_heights_eq_zero_lem_122, polynomial_rings_eq_lem_4406 _ (submodule_mem_lem_302 hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((matrixLinearDef_666 𝔩).smul_mem_iff hN.ne').1 (e ▸ mvpoly_poly_eq_lem_1986 _)
  · obtain ⟨c1, c2⟩ := hp.2 (matrix_linear_exists_lem_20 (complexAnalyticDef_70 α⁻¹) A)
    have e : ∀ (β : IsMultiplicativeSpectrumPoint g) X, combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 (complexAnalyticDef_70 β) X) = complexAnalyticDef_136 ℚ β (combinatoricsGraphDef_32 X) := fun β X => by
      rw [core_arithmetic_eq_lem_23946, matrix_eq_lem_772, matrix_eq_lem_772]; rfl
    rw [matrix_linear_eq_lem_12602, matrix_linear_eq_lem_12602, e]
    refine ⟨(matrix_linear_iff_lem_1280 hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (complexAnalyticDef_136 ℚ α⁻¹ Y) ((matrix_linear_iff_lem_1280 hc _).2 (by rwa [core_arithmetic_eq_lem_15126]))
    rw [← matrix_linear_eq_lem_10534 α, core_arithmetic_eq_lem_13320, core_arithmetic_eq_lem_14810, core_arithmetic_eq_lem_15126, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← core_arithmetic_eq_lem_15126 α (combinatoricsGraphDef_32 A)]
    simp only [complexAnalyticDef_136, mul_smul_comm, smul_mul_assoc]
end MatrixLinearNs2372.ComplexAnalyticNs108.G
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem matrix_linear_eq_lem_7422 : LinIndepSubmoduleMatrixStruct4 → IsMatrixLinearExistsPred240 → IsMatrixLinearExistsPred254 → IsLinIndepExistsPred8 := fun polynomial_rings_prop_of_mvpoly_poly_lem_702 t2 matrix_linear_le_lem_2088 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g
  set P : ℕ := Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) with hP
  obtain ⟨c, e₁, hc⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 hg₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR ?_)
    rw [e₁, hP]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, witt_subspace_eq_lem_336, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := matrix_linear_le_lem_2088 𝔩 τ N v hn hp
  let φ : Module.End ℝ (PlacedSiteTensor g ℝ) := LinearMap.mulRight ℝ (submoduleDef_244 v) - LinearMap.mulLeft ℝ (submoduleDef_244 v)
  have hφ : ∀ y, φ y = y * submoduleDef_244 v - submoduleDef_244 v * y := fun _ => rfl
  have hφ' : ∀ y, φ (submoduleDef_244 y) = submoduleDef_244 (y * v - v * y) := fun y => by rw [core_arithmetic_eq_lem_23364, matrix_eq_lem_284, matrix_eq_lem_284, hφ]
  have cm : Commute (complexAnalyticDef_62 (artinGaloisDef_132 τ) (artinGaloisDef_132 τ)) φ := by
    ext1 y
    rw [core_arithmetic_eq_lem_20202] at d0
    simp only [Module.End.mul_apply, core_arithmetic_eq_lem_20202, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : submoduleDef_294 (Set.range x) = Submodule.span ℝ (Set.range fun i => submoduleDef_244 (x i)) := by
    rw [submoduleDef_294, ← Set.range_comp]; rfl
  let CombinatoricsGraphNs1094 : Matrix (Fin n) (Fin n) ℤ := of fun i j => matrixLinearDef_164 (x i) (x j)
  let h_matrix_hyp_2 : Matrix (Fin n) (Fin n) ℤ := of fun i j => matrixLinearDef_164 (x i * v - v * x i) (x j * v - v * x j)
  have := polynomial_rings_prop_of_mvpoly_poly_lem_702 _ (matrixLinearDef_486 (CoreArithmeticNs3752 g ℝ) (CoreArithmeticNs3752 g ℝ)) (matrixLinearDef_320 (artinGaloisDef_132 τ)) φ n (fun i => submoduleDef_244 (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094) ((Int.castRingHom ℝ).mapMatrix h_matrix_hyp_2)
    (fun u w => (witt_subspace_eq_lem_336 u w).trans ((matrix_linear_eq_of_matrix_lem_1168 (matrix_linear_eq_of_matrix_lem_1126 hH.inv.posSemidef) (matrix_linear_eq_of_matrix_lem_1126 hH.posSemidef) _ _).trans (witt_subspace_eq_lem_336 w u).symm))
    (fun u hu => (matrix_linear_lt_of_matrix_lem_10 hH.inv hH hu).trans_eq (witt_subspace_eq_lem_336 u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := submodule_mem_lem_328 (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [matrixLinearDef_320, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨matrix_linear_eq_lem_6242 _ _, by rw [hφ', hφ']; exact matrix_linear_eq_lem_6242 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact matrix_linear_mem_of_submodule_lem_68 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094).adjugate * (Int.castRingHom ℝ).mapMatrix h_matrix_hyp_2).trace =
      ((CombinatoricsGraphNs1094.adjugate * h_matrix_hyp_2).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(CombinatoricsGraphNs1094.adjugate * h_matrix_hyp_2).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094 i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := card_abs_le_of_matrix_lem_26 (norm_le_lem_362 (norm_le_lem_362 (norm_le_lem_362 (matrix_iff_lem_2.2 (hx i)) abelian_heights_eq_lem_200) (matrix_eq_lem_958 (matrix_iff_lem_2.2 (hx j)))) abelian_heights_eq_lem_200)
      refine ((congrArg abs (matrix_linear_eq_lem_6242 (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => matrix_eq_lem_2762 _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => matrix_eq_lem_998 (matrix_eq_lem_998 (matrix_eq_lem_998 (hl i) _) _) _ p p
end MatrixLinearNs2372.ComplexAnalyticNs108.G
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem matrix_linear_le_lem_272 (artin_galois_le_of_submodule_sum_lem : IsMatrixLinearExistsPred168) (cg : IsLinIndepExistsPred8) (g R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 4 R₀ ∧
    ∀ (G : Type) [Group G] (σ σ' : G →* IsMultiplicativeSpectrumPoint g) (A : Set G)
    (y : PlacedSiteTensor g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → AbelianHeightsNs314 B y → PolynomialRingsNs1658 σ A B → PolynomialRingsNs1658 σ' A B → ArtinGaloisNs1668 𝔥 τ → MatrixLinearNs80 𝔥 N v →
    (N : ℝ) ≤ B → Stab (complexAnalyticDef_62 (artinGaloisDef_132 τ) (artinGaloisDef_132 τ)) (IsMatrixLinearMemPred30 σ σ' A y) → (∀ z ∈ submoduleDef_294 (IsMatrixLinearMemPred30 σ σ' A y), z * submoduleDef_244 v = submoduleDef_244 v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ IsMatrixLinearMemPred30 σ σ' A y, CoreArithmeticNs1746 l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, b₁, artin_galois_le_of_submodule_sum_lem⟩ := artin_galois_le_of_submodule_sum_lem g R₀ hR hg₀
  obtain ⟨c₂, b₂, cg⟩ := cg g R₀ hR hg₀
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 3) b₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 3) b₂)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := artin_galois_le_of_submodule_sum_lem G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => complexAnalyticDef_70 (σ (w i)) * y * complexAnalyticDef_70 (σ' (w i))⁻¹) ⊆ IsMatrixLinearMemPred30 σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : submoduleDef_294 (Set.range fun i => complexAnalyticDef_70 (σ (w i)) * y * complexAnalyticDef_70 (σ' (w i))⁻¹) = submoduleDef_294 (IsMatrixLinearMemPred30 σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (matrix_linear_mem_of_submodule_lem_68 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (matrix_linear_exists_lem_1464 hB _)) (hN.trans (matrix_linear_exists_lem_1464 hB _))
    (fun i => artin_galois_le_lem_50 (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem matrix_linear_eq_lem_8962 : coefficientNorm → IsMatrixLinearEqPred1402 → IsMatrixLinearExistsPred168 → IsMatrixLinearExistsPred254 → IsLinIndepExistsPred8 → IsMatrixLinearExistsPred582 := fun l1 _ artin_galois_le_of_submodule_sum_lem matrix_linear_le_lem_2088 cg g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := matrix_linear_le_lem_272 artin_galois_le_of_submodule_sum_lem cg g R₀ hR hg₀
  obtain ⟨_, -, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := IsMatrixLinearMemPred30 (ρ false) (ρ false) A (complexAnalyticDef_68 ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (submoduleDef_294 Λ).comap (matrixDef_478 ℝ), complexAnalyticDef_136 ℝ (ρ false γ) x ∈ (submoduleDef_294 Λ).comap (matrixDef_478 ℝ) := fun γ x hx => by
    change complexAnalyticDef_68 (_ : AbelianHeightsNs14 g ℝ) ∈ submoduleDef_294 Λ
    rw [matrix_linear_eq_lem_10162]; exact matrix_linear_mem_lem_2478 (matrix_linear_mem_lem_1312 (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (matrix_linear_mem_of_submodule_lem_68 _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, matrix_linear_eq_lem_2922 h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ => ⟨m, m1, log_sum_prod_exists_lem, fun l hl => abelian_heights_eq_lem_2914 l ?_⟩
  · obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := F.split false
    have m := submodule_mem_lem_328 hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [matrix_linear_eq_lem_9978, core_arithmetic_eq_lem_24410, matrix_linear_eq_lem_72] at m ⊢
    have := matrix_linear_ne_zero_lem_38 _ hU s hs _ m
    have e := matrix_linear_mem_lem_1776 (γ * T * γ⁻¹)
    have e' := core_arithmetic_eq_lem_11396 (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [core_arithmetic_eq_lem_20202, ← core_arithmetic_eq_lem_5070]
    change complexAnalyticDef_68 (_ : AbelianHeightsNs14 g ℝ) ∈ submoduleDef_294 Λ at this
    convert this using 2
    unfold complexAnalyticDef_136 at e
    generalize complexAnalyticDef_30 ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize complexAnalyticDef_30 ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (matrix_linear_le_lem_2088 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change complexAnalyticDef_68 (_ : AbelianHeightsNs14 g ℝ) ∈ submoduleDef_294 Λ
    rw [← core_arithmetic_eq_lem_24410]; exact submodule_mem_lem_328 matrix_linear_le_lem_1484
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := matrix_linear_eq_lem_2922 h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := matrix_linear_lt_of_matrix_lem_10 a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * matrixMatrixDef_250 (s false) * xᵀᵀ * 1 = 0 := by
        unfold PolynomialRingsNs660 at k
        rw [transpose_transpose, matrixMatrixDef_250]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * artinGaloisDef_132 (s false) * h2'
          - k * artinGaloisDef_132 (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [matrix_linear_eq_lem_9978] using hl γ
theorem matrix_linear_eq_lem_7704 : coefficientNorm → IsMatrixLinearEqPred1402 → IsMatrixLinearExistsPred168 → IsMatrixLinearExistsPred254 → IsLinIndepExistsPred8 → IsAbsMemPred32 → IsMatrixLinearExistsPred70 := fun l1 _ artin_galois_le_of_submodule_sum_lem matrix_linear_le_lem_2088 cg linear_recurrence_eq_zero_of_submodule_matrix_lem_4 g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := matrix_linear_le_lem_272 artin_galois_le_of_submodule_sum_lem cg g R₀ hR hg₀
  obtain ⟨_, -, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := matrix_linear_mem_lem_2184 (ρ := ρ) gen
  have artin_galois_le_lem_2234 : Stab (complexAnalyticDef_62 (artinGaloisDef_132 b) (artinGaloisDef_132 b)) (IsMatrixLinearMemPred80 ρ A) := matrix_linear_mem_of_submodule_lem_68 _ _ (matrix_linear_mem_lem_544
    (by rw [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((linear_recurrence_eq_zero_of_submodule_matrix_lem_4 g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have matrixLinearDef_1370 : Stab (complexAnalyticDef_62 (artinGaloisDef_132 (s false)) (artinGaloisDef_132 (s false))) (IsMatrixLinearMemPred80 ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (artin_galois_le_lem_2234 y hy)
    rwa [core_arithmetic_eq_zero_lem_842, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : PolynomialRingsNs1658 (MonoidHom.fst (IsMultiplicativeSpectrumPoint g) (IsMultiplicativeSpectrumPoint g)) (IsAbsExistsPred358 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : PolynomialRingsNs1658 (MonoidHom.snd (IsMultiplicativeSpectrumPoint g) (IsMultiplicativeSpectrumPoint g)) (IsAbsExistsPred358 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (artin_galois_le_lem_50 matrix_lt_lem_32 (by linarith)) s1 s2 hn hp hN matrixLinearDef_1370).imp
    (fun h => ⟨artinGaloisDef_132 (s true) - artinGaloisDef_132 (s false), core_arithmetic_eq_lem_6976 ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (matrix_linear_eq_lem_4674 l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ => ⟨m, m1, log_sum_prod_exists_lem, fun l v' hl => abelian_heights_eq_lem_2914 l (matrix_linear_mem_lem_1950 hl)⟩
  · refine (matrix_linear_le_lem_2088 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [matrix_linear_eq_lem_10162]
    refine matrix_linear_mem_lem_2478 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (submodule_mem_lem_328 matrix_linear_le_lem_1484)
    rwa [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, ← core_arithmetic_eq_lem_17614, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e
end MatrixLinearNs2372.ComplexAnalyticNs108.G
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem matrix_linear_prop_lem_256 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3436 : MatrixLinearNs2856) (val_fld_3346 : PolynomialRingsNs1912) (val_fld_5530 : ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (polyIdealPrimeDef : IsSubmoduleAbsExistsPred40) :
    IsCoeffLePred14 := fun g R₀ hR hg₀ => by
  obtain ⟨c, b₁, polyIdealPrimeDef⟩ := polyIdealPrimeDef g R₀ hR hg₀
  refine ⟨c, CoreArithmeticNs1418.up b₁, fun G _ ρ 𝒯 𝔥 h_step_hyp_41076 N F s hs τ hτ ha ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, matrix_linear_prop_lem_2132⟩ := matrix_linear_prop_of_matrix_lem l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 complex_analytic_eq_lem_634 F 𝔥.normalizer hs (submodule_iff_lem_134 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := (val_fld_3346 g 𝔫 _).1 (matrix_linear_prop_lem_2132 s hs)
  have pf := ((val_fld_3346 g 𝔨 _).2 linear_recurrence_eq_lem_500).2.1
  have matrix_eq_zero_lem_168 := ((l1 g).1 _ hn.1).1
  have matrix_linear_eq_lem_6810 : ∀ Y, Y ∈ norm_sum_le_lem (s false) ↔ artinGaloisDef_132 (s false) * Y + Y * artinGaloisDef_132 (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ submoduleDef_14 (s false) := linear_recurrence_eq_lem_500.2 _ fun Y ⟨core_arithmetic_le_lem_1694, y2⟩ => by
    have h_val_hyp_172 := ((mem Y).1 (submodule_iff_lem_134 linear_recurrence_eq_lem_486 core_arithmetic_le_lem_1694)).2 1
    rw [map_one, core_arithmetic_eq_lem_23376] at h_val_hyp_172
    have IsWittSubspaceLtPred50 := matrix_linear_mem_lem_1346 (((core_arithmetic_le_lem_2090 g).2.2.1 𝔥 Y).1 h_val_hyp_172) _ ha.1.2.2
    have h_eventually_hyp_96 := matrix_linear_mem_lem_1346 (x := artinGaloisDef_132 (s false)) (U := matrixLinearDef_666 (submoduleDef_14 (s false))) (fun A hA => by
      have := matrix_linear_mem_lem_1346 (x := toR A) (U := matrixLinearDef_666 (submoduleDef_14 (s false))) (fun B hB => by
        have := submodule_mem_lem_302 (ha.2 A hA B hB)
        rwa [matrix_eq_lem_1460, matrix_eq_lem_766, matrix_eq_lem_766] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ IsWittSubspaceLtPred50
    have h_eq_hyp_5448 := (matrix_linear_eq_lem_6810 Y).1 y2
    refine ((matrixLinearDef_666 (submoduleDef_14 (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert h_eventually_hyp_96 using 1
    linear_combination (norm := noncomm_ring) matrix_eq_zero_lem_168 * Y + 3 * Y * matrix_eq_zero_lem_168 - 2 * h_eq_hyp_5448 * artinGaloisDef_132 (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (val_fld_5530 g _).2.1 h_step_hyp_41076 ha'.1
  have log_sum_prod_exists_lem : 𝔨 ≤ h_step_hyp_41076 := m1.trans (((core_arithmetic_le_lem_2090 g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have abelian_heights_eq_lem_2914 : submoduleDef_14 (τ false) ≤ 𝔫.normalizer :=
    ((core_arithmetic_le_lem_2090 g).2.2.2.2 _ ha'.1.1).2 _ (((core_arithmetic_le_lem_2090 g).2.2.1 𝔫 _).2 (matrix_linear_prop_lem_2132 τ hτ).2.2)
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := polyIdealPrimeDef h_step_hyp_41076 𝔨 _ N hn linear_recurrence_eq_lem_500.1 log_sum_prod_exists_lem (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (matrix_linear_eq_lem_128 pf (fun a h => linear_recurrence_eq_lem_844 (matrix_linear_eq_lem_128 pf (fun a h => abelian_heights_eq_lem_2914 (ha'.2 y hy a (log_sum_prod_exists_lem h))) linear_recurrence_eq_lem_486 a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => core_arithmetic_le_lem_5916 ?_, linear_recurrence_eq_lem_500, m1, polynomial_rings_not_lem_24, by exact_mod_cast n1⟩
  have := (((val_fld_3436 g 𝔫 _ (matrix_linear_prop_lem_2132 s hs)).2.2.2.1 𝔨 linear_recurrence_eq_lem_500.1).1.1 linear_recurrence_eq_lem_320.symm.subset)
    ⟨matrix_linear_mem_lem_1346 (matrix_linear_prop_lem_2132 s hs).2.2 x ((mem x).2 ⟨x1, core_arithmetic_le_lem_5742⟩), (matrix_linear_eq_lem_6810 _).2 (by linear_combination (norm := noncomm_ring) matrix_eq_zero_lem_168 * x - x * matrix_eq_zero_lem_168)⟩
  have z := matrix_linear_mem_of_submodule_lem_44 (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm
end MatrixLinearNs2372.ComplexAnalyticNs108.G
end
