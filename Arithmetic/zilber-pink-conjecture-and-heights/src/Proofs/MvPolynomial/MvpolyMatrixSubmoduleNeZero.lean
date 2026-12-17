import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq6
import Proofs.Matrix.MatrixComplexFinsetEq4

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_956
open aux_sym_5167.aux_sym_6953 Matrix Complex MvPolynomial

theorem aux_lem_4896 (g N : ℕ) (hN : 0 < N) : ∃ k : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ W : (aux_sym_10374 g N → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ,
      ∃ F : MvPolynomial (Option (Option (Fin g))) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
        ∀ z, eval (W (matrixComplexDef_77 N τ z)) F = 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = ((g + 1) * N ^ 2) ^ g := ⟨_, rfl⟩
  have aux_sym_1930 : 0 < n := by rw [hn]; positivity
  refine ⟨(g + 1) * n, fun τ hτ W => ?_⟩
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

def aux_sym_6437 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ Fin g → ℂ :=
  AddMonoidHom.mk' (fun a => aux_sym_728 τ M a.1 a.2) fun a b => by
    ext j
    simp only [aux_sym_728, aux_sym_8733, mulVec, dotProduct, Pi.smul_apply, Pi.add_apply, Prod.fst_add,
      Prod.snd_add, smul_eq_mul, Int.cast_add, mul_add, Finset.sum_add_distrib]
    ring

theorem matrix_complex_lt_lem (g N K : ℕ) (hN : 0 < N) (h2 : 2 ∣ N) : ∃ m : ℕ, 0 < m ∧ ∀ M : ℕ, 0 < M → m ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → AuxNs394.AuxNs235 (matrixComplexDef_77 N τ) (aux_sym_6437 τ M) K := by
  choose m hm h using fun k => AuxNs6580.aux_lem_32645 g N (k + 1) hN h2 (Nat.succ_pos k)
  refine ⟨∏ k ∈ Finset.range K, m k, Finset.prod_pos fun k _ => hm k, fun M hM hd τ hτ k hk G hG aux_sym_6589 z => ?_⟩
  cases k with
  | zero =>
    have h1 := hG.eq_of_complex_lem_794 0 (matrixComplexDef_77 N τ z)
    have h2 := hG.eq_of_complex_lem_794 0 (matrixComplexDef_77 N τ (aux_sym_6437 τ M 0))
    rw [zero_smul, pow_zero, one_mul] at h1 h2
    rw [← h1, h2, aux_sym_6589]
  | succ k =>
    obtain ⟨P, hP, e⟩ := hG
    obtain ⟨l, hl⟩ := (Finset.dvd_prod_of_mem m (Finset.mem_range.2 hk)).trans hd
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
    rw [← this, ← e]
    exact aux_sym_6589 _

theorem aux_lem_477 {g n : ℕ} (hn : 0 < n) (c : aux_sym_10374 g 2) : ∃ c' : aux_sym_10374 g (2 * n),
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), aux_sym_3667 (2 * n) τ z c' = aux_sym_3667 2 τ z c := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have e : ∀ x : ℕ, ((x * n : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ) = (x : ℂ) / ((2 : ℕ) : ℂ) := fun x => by
    push_cast; field_simp
  exact ⟨(fun j => ⟨c.1 j * n, Nat.mul_lt_mul_of_pos_right (c.1 j).2 hn⟩,
    fun j => ⟨c.2 j * n, Nat.mul_lt_mul_of_pos_right (c.2 j).2 hn⟩), fun τ z => by
      simp only [aux_sym_3667, e]⟩

theorem aux_lem_13032 : matrixComplexDef_31 := by
  intro g
  obtain ⟨n, hn, aux_sym_9871⟩ := aux_lt_lem_405 g
  have hN : 0 < 2 * n := by omega
  obtain ⟨k, hrel⟩ := aux_lem_4896 g (2 * n) hN
  obtain ⟨m, hm, hden⟩ := matrix_complex_lt_lem g (2 * n) (Fintype.card (aux_sym_10374 g (2 * n)) * k + k + 16) hN ⟨n, rfl⟩
  refine ⟨n * m, by positivity, fun M hM aux_sym_2075 τ τ' hτ hτ' h_step_1732 => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨n * m, rfl⟩ aux_sym_2075
  have hmM : m ∣ M := dvd_trans ⟨2 * n, by ring⟩ aux_sym_2075
  have hNM : 2 * n ∣ M := dvd_trans ⟨m, by ring⟩ aux_sym_2075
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

end aux_sym_9078.aux_sym_956
