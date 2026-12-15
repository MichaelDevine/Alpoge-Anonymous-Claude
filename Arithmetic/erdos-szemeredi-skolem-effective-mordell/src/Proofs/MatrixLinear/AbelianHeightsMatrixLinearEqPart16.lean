module
public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem matrix_linear_eq_of_matrix_lem_618 {M N : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CoreArithmeticNs3768 g M) (c' : CoreArithmeticNs3768 g N)
    (h1 : ∀ j, ((c'.1 j : ℕ) : ℂ) / N = ((c.1 j : ℕ) : ℂ) / M)
    (h2 : ∀ j, ((c'.2 j : ℕ) : ℂ) / N = ((c.2 j : ℕ) : ℂ) / M) :
    matrixDef_668 N τ c' = matrixDef_668 M τ c := by
  unfold matrixDef_668 matrixDef_362
  simp only [h1, h2]

private theorem inj_eq_lem_374 (g M : ℕ) : ∃ N, 2 ∣ N ∧ 0 < N ∧
    ∃ ι : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g N, Function.Injective ι ∧
      ∀ τ c, matrixDef_668 N τ (ι c) = matrixDef_668 M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_refl 2, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.1 j).elim0),
      fun c c' _ => Prod.ext (funext fun j => (c.1 j).elim0) (funext fun j => (c.1 j).elim0),
      fun τ c => matrix_linear_eq_of_matrix_lem_618 τ c _ (fun j => (c.1 j).elim0) (fun j => (c.1 j).elim0)⟩
  · refine ⟨2 * M, dvd_mul_right 2 M, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), ?_, ?_⟩
    · intro c c' h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
      · have := congrArg Fin.val (congrFun h.1 j); simp only at this; omega
      · have := congrArg Fin.val (congrFun h.2 j); simp only at this; omega
    · intro τ c
      have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      refine matrix_linear_eq_of_matrix_lem_618 τ c _ (fun j => ?_) (fun j => ?_) <;>
      · simp only
        push_cast
        field_simp

private theorem matrix_linear_eq_lem_7436 {σ τ : Type} (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ)
    (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  | single i k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

private theorem weighted_homog_prop_of_mvpoly_poly_lem_30 {σ τ : Type} {w : σ → ℕ} {w' : τ → ℕ}
    (f : σ → τ) (hw : ∀ i, w' (f i) = w i) {φ : MvPolynomial σ ℂ} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [matrix_linear_eq_lem_7436 w w' f hw, hφ (mem_support_iff.1 hd)]

private theorem matrix_linear_eq_of_matrix_lem_1296 {M N : ℕ} (ι : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g N)
    (hι : ∀ τ c, matrixDef_668 N τ (ι c) = matrixDef_668 M τ c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) :
    matrixDetMatrixDef_8 N τ (ι ∘ f) = matrixDetMatrixDef_8 M τ f := by
  unfold matrixDetMatrixDef_8 matrixDef_464
  simp only [Function.comp_apply, hι]

private def mvpolyPolyDef_1010 {N : ℕ} (σ : CoreArithmeticNs3768 g N ≃ CoreArithmeticNs3768 g N)
    (ζ : CoreArithmeticNs3768 g N → ℂ) :
    MvPolynomial (CoreArithmeticNs3768 g N ⊕ Frame g N) ℂ →ₐ[ℂ]
      MvPolynomial (CoreArithmeticNs3768 g N ⊕ Frame g N) ℂ :=
  bind₁ (Sum.elim (fun c => C (ζ c) * X (Sum.inl (σ c)))
    (fun f => C (∏ s, ζ (f s)) * X (Sum.inr (fun s => σ (f s)))))

private theorem prod_eq_of_mvpoly_poly_lem_42 {N : ℕ} (σ : CoreArithmeticNs3768 g N ≃ CoreArithmeticNs3768 g N)
    (ζ : CoreArithmeticNs3768 g N → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (CoreArithmeticNs3768 g N ⊕ Frame g N) ℂ) :
    aeval (matrixDef_196 N τ) (mvpolyPolyDef_1010 σ ζ G) =
      aeval (Sum.elim (fun c => ζ c * matrixDef_668 N τ (σ c))
        (fun f => (∏ s, ζ (f s)) * matrixDetMatrixDef_8 N τ (fun s => σ (f s)))) G := by
  unfold mvpolyPolyDef_1010
  rw [aeval_bind₁]
  refine congrArg (fun v => aeval v G) (funext fun x => ?_)
  rcases x with c | f <;> simp [matrixDef_196]

private theorem MvpolyPolyWeightedHomogStruct10 (hF : IsMvpolyPolyMatrixExistsPred82) (hC : IsCardExistsPred24)
    (hV : IsMvpolyPolyWeightedHomogExistsPred26) (g N : ℕ) (hN2 : 2 ∣ N) (hN : 0 < N) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ {ι : Type} [Fintype ι]
      (G : ι → MvPolynomial (CoreArithmeticNs3768 g N ⊕ Frame g N) ℂ),
      (∀ i, (G i).IsWeightedHomogeneous (polynomialRingsDef_156 g N) k) →
      LinearIndependent ℂ (fun i (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}) =>
        aeval (matrixDef_196 N τ.1) (G i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  obtain ⟨L, hL, Φ, h_step_hyp_25764, h_step_hyp_10910, -, -⟩ := hF g N hN
  obtain ⟨ρ, hρ⟩ := hV g N hN2 hN L hL
  obtain ⟨CoreArithmeticNs966, h_compact_hyp_6⟩ := hC g
  have : NeZero (8 * N ^ 2) := ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ hN.ne')⟩
  have : Fintype (rootsOfUnity (8 * N ^ 2) ℂ) := Fintype.ofFinite _
  let Y : ℝ := max 0 ρ
  have hY : 0 ≤ Y := le_max_left _ _
  let R : ℝ := Fintype.card (Equiv.Perm (CoreArithmeticNs3768 g N) ×
    (CoreArithmeticNs3768 g N → rootsOfUnity (8 * N ^ 2) ℂ))
  refine ⟨R * (|CoreArithmeticNs966| * Y + 1) ^ (g * (g + 1) / 2), ?_⟩
  intro k hk ι _ G hG hli
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨S, hS, h_card_le_hyp_104⟩ := h_compact_hyp_6 (k * Y) (by positivity)
  let sub : (Equiv.Perm (CoreArithmeticNs3768 g N) ×
      (CoreArithmeticNs3768 g N → rootsOfUnity (8 * N ^ 2) ℂ)) →
      MvPolynomial (CoreArithmeticNs3768 g N ⊕ Frame g N) ℂ →ₐ[ℂ]
        MvPolynomial (CoreArithmeticNs3768 g N ⊕ Frame g N) ℂ :=
    fun q => mvpolyPolyDef_1010 q.1 (fun c => ((q.2 c : ℂˣ) : ℂ))
  let Λ : (ι → ℂ) →ₗ[ℂ] ((Equiv.Perm (CoreArithmeticNs3768 g N) ×
      (CoreArithmeticNs3768 g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S → ℂ) :=
    LinearMap.pi fun r => LinearMap.proj r.2.1 ∘ₗ Φ ∘ₗ (sub r.1).toLinearMap ∘ₗ
      Fintype.linearCombination ℂ G
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card ((Equiv.Perm (CoreArithmeticNs3768 g N) ×
      (CoreArithmeticNs3768 g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) < Fintype.card ι := by
    have h1 : |CoreArithmeticNs966 * (k * Y) + 1| ≤ (|CoreArithmeticNs966| * Y + 1) * k := by
      calc |CoreArithmeticNs966 * (k * Y) + 1| ≤ |CoreArithmeticNs966 * (k * Y)| + |1| := abs_add_le _ _
        _ = |CoreArithmeticNs966| * Y * k + 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * Y), abs_one]; ring
        _ ≤ (|CoreArithmeticNs966| * Y + 1) * k := by nlinarith [abs_nonneg CoreArithmeticNs966]
    have h2 : (S.card : ℝ) ≤
        (|CoreArithmeticNs966| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by
      calc (S.card : ℝ) ≤ (CoreArithmeticNs966 * (k * Y) + 1) ^ (g * (g + 1) / 2) := h_card_le_hyp_104
        _ ≤ |CoreArithmeticNs966 * (k * Y) + 1| ^ (g * (g + 1) / 2) := by
          rw [← abs_pow]; exact le_abs_self _
        _ ≤ ((|CoreArithmeticNs966| * Y + 1) * k) ^ (g * (g + 1) / 2) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
        _ = _ := mul_pow _ _ _
    have h3 : ((Fintype.card ((Equiv.Perm (CoreArithmeticNs3768 g N) ×
        (CoreArithmeticNs3768 g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) : ℕ) : ℝ) <
        Fintype.card ι := by
      rw [Fintype.card_prod, Fintype.card_coe]
      push_cast
      calc R * (S.card : ℝ) ≤ R * ((|CoreArithmeticNs966| * Y + 1) ^ (g * (g + 1) / 2) *
            (k : ℝ) ^ (g * (g + 1) / 2)) := by gcongr
        _ = R * (|CoreArithmeticNs966| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by ring
        _ < _ := hlt
    exact_mod_cast h3
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) (by simpa using hcard))
  rw [LinearMap.mem_ker] at hc
  set MatrixLinearNs1222 := Fintype.linearCombination ℂ G c with h_step_hyp_10242
  have h_ne_zero_hyp_1506 : MatrixLinearNs1222.IsWeightedHomogeneous (polynomialRingsDef_156 g N) k := by
    rw [h_step_hyp_10242, Fintype.linearCombination_apply, ← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (hG i))
  have det_exists_lem_30 : ∀ q T (hT : T ∈ S), Φ (sub q MatrixLinearNs1222) T = 0 := fun q T hT => by
    simpa [Λ] using congrFun hc (q, ⟨T, hT⟩)
  have h_mem_hyp_1406 := hρ k MatrixLinearNs1222 hk h_ne_zero_hyp_1506 (fun σ ζ hζ => by
    let q : Equiv.Perm (CoreArithmeticNs3768 g N) ×
        (CoreArithmeticNs3768 g N → rootsOfUnity (8 * N ^ 2) ℂ) :=
      (σ, fun c => rootsOfUnity.mkOfPowEq (ζ c) (hζ c))
    have hq : (fun c => ((q.2 c : ℂˣ) : ℂ)) = ζ :=
      funext fun c => rootsOfUnity.coe_mkOfPowEq _
    refine ⟨Φ (sub q MatrixLinearNs1222), fun T hT => ⟨h_step_hyp_25764 _ _ hT, ?_⟩, fun τ hτ => ?_⟩
    · by_contra matrix_linear_mem_lem_1702
      push Not at matrix_linear_mem_lem_1702
      refine hT (det_exists_lem_30 q T (hS T (h_step_hyp_25764 _ _ hT) ?_))
      calc (sumDef_70 T : ℝ) ≤ ρ * k := matrix_linear_mem_lem_1702.le
        _ ≤ k * Y := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_max_right 0 ρ) (by positivity)
    · have := h_step_hyp_10910 (sub q MatrixLinearNs1222) τ hτ
      simp only [sub, prod_eq_of_mvpoly_poly_lem_42, hq] at this
      exact this)
  rw [Fintype.linearIndependent_iff] at hli
  refine c0 (funext fun i => hli c (funext fun τ => ?_) i)
  have h := h_mem_hyp_1406 τ.1 τ.2
  rw [h_step_hyp_10242, Fintype.linearCombination_apply, map_sum] at h
  simpa [map_smul] using h

public theorem matrix_linear_eq_lem_12014 : IsWittSubspaceEqPred250 := by
  intro hF hC hV g M
  obtain ⟨N, hN2, hN, ι, hι, hθ⟩ := inj_eq_lem_374 g M
  obtain ⟨K, hK⟩ := MvpolyPolyWeightedHomogStruct10 hF hC hV g N hN2 hN
  refine ⟨K, fun k hk s hs hli => ?_⟩
  let e : CoreArithmeticNs3768 g M ⊕ Frame g M → CoreArithmeticNs3768 g N ⊕ Frame g N :=
    Sum.map ι (fun f => ι ∘ f)
  have zmodDef_48 : ∀ τ, matrixDef_196 N τ ∘ e = matrixDef_196 M τ := fun τ => by
    funext x
    rcases x with c | f
    · simp [e, matrixDef_196, hθ]
    · simp [e, matrixDef_196, matrix_linear_eq_of_matrix_lem_1296 ι hθ]
  have hw : ∀ x, polynomialRingsDef_156 g N (e x) = polynomialRingsDef_156 g M x := fun x => by
    rcases x with c | f <;> rfl
  have h := hK k hk (ι := s) (fun G => rename e G.1)
    (fun G => weighted_homog_prop_of_mvpoly_poly_lem_30 e hw (hs G.1 G.2)) (by
      convert hli using 1
      funext G τ
      rw [aeval_rename, zmodDef_48])
  simpa [Fintype.card_coe] using h

end Arithmetic2.AbelianHeights
