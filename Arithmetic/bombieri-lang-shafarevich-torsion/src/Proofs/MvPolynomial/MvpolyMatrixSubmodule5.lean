import Proofs.Matrix.MatrixDetComplexEq21
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleNeZero
import Proofs.Matrix.MatrixDetSubmodule15
import Proofs.Matrix.MatrixDetSubmodule7
import Proofs.Matrix.MatrixComplexFilterLe
import Proofs.MvPolynomial.MvpolyMatrixRingHomEqZero

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.N
open aux_sym_9078.aux_sym_956 aux_sym_5167.aux_sym_6953 Matrix Complex MvPolynomial

theorem aux_lem_9667 : AuxNs6654.auxDef_7165 fun g => 1 / (aux_sym_27 g : ℝ) := fun g =>
  ⟨by have := aux_lt_lem_743 g; positivity, fun τ hτ => by
    obtain ⟨γ, h⟩ := aux_exists_lem_373 τ hτ
    obtain ⟨hs, r1, r2, aux_sym_1252, aux_sym_8663⟩ := aux_lem_11488 h
    exact ⟨γ.1, γ.2, r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hs.1.apply i j] at this), aux_sym_1252, aux_sym_8663⟩⟩

theorem aux_lt_lem_677 (g : ℕ) : 0 < aux_sym_4895 g := Nat.succ_pos _

theorem aux_lem_1959 : AuxNs6654.matrixComplexDef_57 aux_sym_4895 := by
  have h := aux_lem_16428 _ _ aux_lem_33507 aux_lem_9667
    (aux_lem_17453 _ aux_lem_9875 aux_lem_28445 aux_lem_14359 aux_lem_11874)
    aux_lem_733
  intro g a b ha hb
  have hr : (aux_sym_27 g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (aux_lt_lem_743 g).ne'
  have hle : max (⌈2 * (((g : ℝ) + 3 * ((g : ℝ) + 1)) / (1 / (aux_sym_27 g : ℝ)) ^ 2)⌉₊ + 1) 1 ≤ aux_sym_4895 g :=
    max_le (Nat.succ_le_succ (Nat.ceil_le.2 (le_of_eq (by push_cast; field_simp; ring)))) (aux_lt_lem_677 g)
  exact h g a b (hle.trans ha) (hle.trans hb)

theorem matrix_complex_lem_46 (g n : ℕ) (hn : n = aux_sym_4895 g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ k : ℕ,
    ∀ F, matrixComplexDerivDef_6 ((k + 1) * (2 * n) ^ 2) τ F → aux_sym_96 (2 * n) (k + 1) τ F := by
  have h := aux_lem_1959 g
  rw [← hn] at h
  obtain ⟨N₀, rfl⟩ : ∃ N₀, n = N₀ + 1 := ⟨_, hn⟩
  intro τ hτ
  have hle : N₀ + 1 ≤ (2 * (N₀ + 1)) ^ 2 := by nlinarith
  have h1 : ∀ F, matrixComplexDerivDef_6 ((2 * (N₀ + 1)) ^ 2) τ F → aux_sym_96 (2 * (N₀ + 1)) 1 τ F := fun F hF =>
    of_matrix_submodule_lem (by rintro _ ⟨u, rfl⟩; exact aux_sym_5132 (by omega) hτ u)
      (aux_lem_28445 g _ τ (by positivity) hτ F hF)
  intro k
  induction k with
  | zero => intro F hF; rw [zero_add, one_mul] at hF; exact h1 F hF
  | succ k ih =>
    intro F hF
    rw [add_mul (k + 1), one_mul] at hF
    refine of_matrix_submodule_lem ?_ (h _ _ (hle.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) hle τ hτ F hF)
    rintro _ ⟨f, f', hf, hf', rfl⟩
    obtain ⟨P, hP, e⟩ := ih f hf
    obtain ⟨Q, hQ, e'⟩ := h1 f' hf'
    exact ⟨P * Q, hP.mul hQ, fun w => by simp [e, e']⟩

theorem matrix_complex_lem_33 (g n : ℕ) (en : n = aux_sym_4895 g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    AuxNs394.AuxStruct302 (matrixComplexDef_77 (2 * n) τ) := by
  have h := matrix_complex_lem_46 g n en
  have hn : 0 < n := en ▸ aux_lt_lem_677 g
  intro τ hτ
  have hN : 0 < 2 * n := by omega
  have hN' : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hd := fun c => aux_lem_8825 g (2 * n) τ c hτ
  refine ⟨?_, fun z s v aux_sym_6589 => ?_, fun w a b => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := aux_lem_2214 g (2 * n) τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : auxDef_8359 g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, matrixComplexSumDef_16, matrixComplexDef_77] using this
  · have hl := Fintype.linearIndependent_iff.1 (aux_sym_5167.aux_sym_6953.AuxNs6580.aux_lem_19622 g (2 * n) τ z hN ⟨n, rfl⟩ hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← aux_sym_6589]
        congr 1
        ext c
        have e1 : fderiv ℂ (matrixComplexDef_77 (2 * n) τ) z v c =
            fderiv ℂ (fun w => aux_sym_3667 (2 * n) τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => aux_sym_3667 (2 * n) τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] aux_sym_10374 g (2 * n) → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩
  · obtain ⟨P, hP, e⟩ := h τ hτ 7
      (fun x => aux_sym_3667 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x - w) a *
        aux_sym_3667 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x + w) b)
      ⟨((hd a).comp (by fun_prop)).mul ((hd b).comp (by fun_prop)), fun m x => ⟨by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, complex_eq_of_matrix_lem_50 hN hτ.1], by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, complex_exp_of_matrix_lem_21 hN hτ.1]
        rw [mul_mul_mul_comm, ← exp_add]
        congr 2
        simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        push_cast; ring⟩⟩
    refine ⟨fun x => eval x P, ⟨P, hP, fun _ => rfl⟩, fun z => ?_⟩
    have := e (((2 * n : ℕ) : ℂ)⁻¹ • z)
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hN', mul_one, one_smul] at this
    exact this

theorem mvpoly_matrix_ne_zero_lem_6 (g N n : ℕ) (hN : 0 < N) (hn : n = ((g + 1) * N ^ 2) ^ g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ W : (aux_sym_10374 g N → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ,
      ∃ F : MvPolynomial (Option (Option (Fin g))) ℂ, F ≠ 0 ∧ F.IsHomogeneous ((g + 1) * n) ∧
        ∀ z, eval (W (matrixComplexDef_77 N τ z)) F = 0 := by
  classical
  have aux_sym_1930 : 0 < n := by rw [hn]; positivity
  intro τ hτ W
  let d : (Option (Fin g) → Fin (n + 1)) → Option (Option (Fin g)) →₀ ℕ := fun e =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim ((g + 1) * n - ∑ j, (e j : ℕ)) fun j => e j
  have hdi : Function.Injective d := fun e e' h => funext fun j => Fin.ext (by
    simpa [d] using DFunLike.congr_fun h (some j))
  have aux_sym_8921 : ∀ e, (monomial (d e) (1 : ℂ)).IsHomogeneous ((g + 1) * n) := by
    intro e
    refine isHomogeneous_monomial _ ?_
    have hle : ∑ j, (e j : ℕ) ≤ (g + 1) * n := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => (e j : ℕ)) n fun j _ => Nat.lt_succ_iff.1 (e j).2
      simpa using this
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel hle
  have hb := aux_lem_11827 g N ((g + 1) * n) τ hN (by positivity) hτ
  generalize matrixComplexDef_77 N τ = φ at hb ⊢
  clear_value d
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ | ∃ G : MvPolynomial (aux_sym_10374 g N) ℂ,
    G.IsHomogeneous ((g + 1) * n) ∧ f = fun z => eval (φ z) G} with hV
  let Λ : MvPolynomial (aux_sym_10374 g N) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ :=
    { toFun := fun G z => eval (φ z) G
      map_add' := fun G H => funext fun z => by simp
      map_smul' := fun c G => funext fun z => by simp [smul_eval] }
  have hfin : FiniteDimensional ℂ V := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := (restrictTotalDegree (aux_sym_10374 g N) ℂ ((g + 1) * n)).map Λ) (Submodule.span_le.2 ?_)
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_restrictTotalDegree _ _ _).2 hG.totalDegree_le, rfl⟩
  have hmem : ∀ e, (fun z => eval (W (φ z)) (monomial (d e) (1 : ℂ))) ∈ V := by
    intro e
    obtain ⟨P, hP, aux_sym_2418⟩ := AuxNs394.eval_of_mvpoly_linear_map_lem (aux_sym_8921 e) W
    refine Submodule.subset_span ⟨P, hP, ?_⟩
    funext z
    exact aux_sym_2418 (φ z)
  obtain ⟨f, hf⟩ : ∃ f : (Option (Fin g) → Fin (n + 1)) → V,
      ∀ e z, (f e).1 z = eval (W (φ z)) (monomial (d e) (1 : ℂ)) := ⟨fun e => ⟨_, hmem e⟩, fun _ _ => rfl⟩
  have hnl : ¬ LinearIndependent ℂ f := by
    intro hl
    have h1 := hl.fintype_card_le_finrank.trans hb
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option] at h1
    have h2 : ((g + 1) * n * N ^ 2) ^ g = n ^ (g + 1) := by
      rw [mul_right_comm, mul_pow, ← hn, pow_succ']
    rw [h2] at h1
    exact absurd h1 (not_le.2 (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (Nat.succ_ne_zero g)))
  obtain ⟨c, hc, e₀, he₀⟩ := Fintype.not_linearIndependent_iff.1 hnl
  refine ⟨∑ e, C (c e) * monomial (d e) 1, fun h0 => he₀ ?_,
    IsHomogeneous.sum _ _ _ fun e _ => (aux_sym_8921 e).C_mul _, fun z => ?_⟩
  · have := congrArg (fun P : MvPolynomial (Option (Option (Fin g))) ℂ => P.coeff (d e₀)) h0
    simpa [coeff_sum, coeff_monomial, hdi.eq_iff] using this
  · have := congrFun (congrArg Subtype.val hc) z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf,
      Submodule.coe_zero, Pi.zero_apply] at this
    simp only [map_sum, map_mul, eval_C]
    exact this

theorem matrix_complex_lt_lem_3 (g N K : ℕ) (hN : 0 < N) (h2 : 2 ∣ N) : ∀ M : ℕ, 0 < M → N * K.factorial ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → AuxNs394.AuxNs235 (matrixComplexDef_77 N τ) (aux_sym_6437 τ M) K := by
  let m : ℕ → ℕ := fun k => N * (k + 1).factorial
  have hm : ∀ k, 0 < m k := fun k => Nat.mul_pos hN (Nat.factorial_pos _)
  have h := fun k => AuxNs6580.eval_eq_zero_of_mvpoly_matrix_lem_2 g N (k + 1) hN h2
  intro M hM hd τ hτ k hk G hG aux_sym_6589 z
  cases k with
  | zero =>
    have h1 := hG.eq_of_complex_lem_794 0 (matrixComplexDef_77 N τ z)
    have h2 := hG.eq_of_complex_lem_794 0 (matrixComplexDef_77 N τ (aux_sym_6437 τ M 0))
    rw [zero_smul, pow_zero, one_mul] at h1 h2
    rw [← h1, h2, aux_sym_6589]
  | succ k =>
    obtain ⟨P, hP, e⟩ := hG
    obtain ⟨l, hl⟩ : m k ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial hk)).trans hd
    rw [e]
    refine h k τ P hτ hP (fun p q => ?_) z
    have h_step_17229 : (l : ℂ) ≠ 0 := by
      rintro h0
      rw [Nat.cast_eq_zero.1 h0] at hl
      omega
    have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hm k).ne'
    have : aux_sym_6437 τ M (l • (p, q)) = aux_sym_728 τ (m k) p q := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
      show (l : ℂ) • (M : ℂ)⁻¹ • aux_sym_8733 τ p q = (m k : ℂ)⁻¹ • aux_sym_8733 τ p q
      rw [smul_smul, hl]
      congr 1
      push_cast; field_simp
    show eval (matrixComplexDef_77 N τ (aux_sym_728 τ (m k) p q)) P = 0
    rw [← this, ← e]
    exact aux_sym_6589 _

theorem aux_lem_1106 (g M : ℕ) (hM : 0 < M) (aux_sym_2075 : aux_decl_875 g ∣ M) (τ τ' : aux_sym_3628 g) (hτ : AuxNs1421 τ) (hτ' : AuxNs1421 τ')
    (h_step_1732 : matrixComplexDef_166 M τ τ') :
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, AuxNs5772 (M * 2) γ ∧ τ' = matrixComplexDef_3 γ τ := by
  obtain ⟨n, en⟩ : ∃ n, n = aux_sym_4895 g := ⟨_, rfl⟩
  have hn : 0 < n := en ▸ aux_lt_lem_677 g
  have aux_sym_9871 := matrix_complex_lem_33 g n en
  have hN : 0 < 2 * n := by omega
  have hrel := mvpoly_matrix_ne_zero_lem_6 g (2 * n) _ hN rfl
  have hden := matrix_complex_lt_lem_3 g (2 * n) (auxDef_3279 g) hN ⟨n, rfl⟩
  have hmM : 2 * n * (auxDef_3279 g).factorial ∣ M := by rw [en]; exact aux_sym_2075
  have hNM : 2 * n ∣ M := (dvd_mul_right _ _).trans hmM
  have h2 : 2 ∣ M := (dvd_mul_right _ _).trans hNM
  have eK : auxDef_3279 g = Fintype.card (aux_sym_10374 g (2 * n)) * ((g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g) +
      (g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g + 16 := by
    rw [auxDef_3279, ← en, add_mul, one_mul, two_mul g, pow_add]
    simp
  obtain ⟨R, b, hR⟩ := AuxNs394.aux_lem_12180 (κ := Option (Fin g)) (aux_sym_9871 τ hτ) (aux_sym_9871 τ' hτ') (aux_sym_6437 τ M) (aux_sym_6437 τ' M)
    (by simp [add_comm]) (hrel τ hτ) (by omega) (by omega) (by omega) (hden M hM hmM τ hτ) (hden M hM hmM τ' hτ')
    fun a => by
      obtain ⟨s, hs, e⟩ := aux_lem_8064 g (2 * n) M τ τ' a.1 a.2 hM hNM hτ.1 hτ'.1 h_step_1732
      refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
      show matrixComplexDef_77 (2 * n) τ (aux_sym_728 τ M a.1 a.2) =
        s⁻¹ • matrixComplexDef_77 (2 * n) τ' (aux_sym_728 τ' M a.1 a.2)
      rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hF : ∀ z, matrixComplexDef_174 2 τ τ' z
      (LinearMap.toMatrix' (R : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) *ᵥ z + b) := by
    intro z
    obtain ⟨s, hs, e⟩ := hR z
    refine ⟨s, hs, funext fun c => ?_⟩
    obtain ⟨c', hc'⟩ := aux_lem_477 hn c
    have := congrFun e c'
    simp only [matrixComplexDef_77, Pi.smul_apply, hc'] at this
    rw [LinearMap.toMatrix'_mulVec]
    exact this
  refine aux_lem_6368 aux_lem_31008 AuxNs6580.aux_lem_19046
    (aux_lem_33535 aux_lem_8825 AuxNs6580.aux_lem_19046
      AuxNs6580.aux_lem_25577 aux_lem_31008 aux_lem_20665)
    g M τ τ' _ b hM h2 hτ hτ' hF fun p q => ?_
  obtain ⟨κ₁, hκ₁, e₁⟩ := hF (aux_sym_728 τ M p q)
  obtain ⟨κ₂, hκ₂, e₂⟩ := aux_lem_8064 g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_step_1732
  rw [Nat.cast_ofNat]
  refine AuxNs6580.aux_lem_25577 g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
  rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]

end aux_sym_9078.N
