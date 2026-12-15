import Mathlib
import Proofs.CombinatoricsGraph.CoreArithmeticNs1006CardEq526
import Proofs.MatrixLinear.MatrixLinearNs2372DiffProdMem
import Proofs.ConvexMeasure.MatrixLinearNs2372MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.CoreArithmeticNs1006
open Matrix Complex MvPolynomial MatrixLinearNs2372

variable {g : ℕ} {W : Set (ArtinGaloisNs1088 g)} {Δ : Subgroup (IsMultiplicativeSpectrumPoint g)}

section WittSubspaceWeightsNs4

variable {M : ℕ}

private lemma norm_eq_lem_92 (c : ℂ) : NormStruct26 W Δ M 0 fun _ => c := by
  refine ⟨differentiableOn_const c, fun _ _ _ _ s _ => by simp, ‖c‖, fun τ _ => by simp⟩

private lemma matrix_linear_eq_lem_4488 (k : ℕ) : NormStruct26 W Δ M k fun _ => 0 := by
  refine ⟨differentiableOn_const 0, fun _ _ _ _ s _ => by simp, 0, fun τ _ => by simp⟩

private lemma matrix_linear_eq_lem_13688 {k : ℕ} {u v : ArtinGaloisNs1088 g → ℂ} (hu : NormStruct26 W Δ M k u) (core_arithmetic_eq_lem_15176 : NormStruct26 W Δ M k v) :
    NormStruct26 W Δ M k fun τ => u τ + v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := core_arithmetic_eq_lem_15176.bdd
  refine ⟨hu.artin_galois_prop_lem_1672.add core_arithmetic_eq_lem_15176.artin_galois_prop_lem_1672, fun τ hτ τ' hτ' s h => ?_, C₁ + C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, core_arithmetic_eq_lem_15176.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ + v τ‖ ≤ ‖u τ‖ + ‖v τ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ k + C₂ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ k := add_le_add (hC₁ τ hτ) (hC₂ τ hτ)
      _ = (C₁ + C₂) * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ k := by ring

private lemma matrix_linear_eq_lem_784 {a b : ℕ} {u v : ArtinGaloisNs1088 g → ℂ} (hu : NormStruct26 W Δ M a u) (core_arithmetic_eq_lem_15176 : NormStruct26 W Δ M b v) :
    NormStruct26 W Δ M (a + b) fun τ => u τ * v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := core_arithmetic_eq_lem_15176.bdd
  refine ⟨hu.artin_galois_prop_lem_1672.mul core_arithmetic_eq_lem_15176.artin_galois_prop_lem_1672, fun τ hτ τ' hτ' s h => ?_, C₁ * C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, core_arithmetic_eq_lem_15176.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ * v τ‖ = ‖u τ‖ * ‖v τ‖ := norm_mul _ _
      _ ≤ (C₁ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ a) * (C₂ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ b) :=
        mul_le_mul (hC₁ τ hτ) (hC₂ τ hτ) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ τ hτ))
      _ = C₁ * C₂ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (a + b) := by ring

end WittSubspaceWeightsNs4

section Line

variable {κ : Type}

private def poly_eq_lem_2 (b : κ → ℕ) (u : κ → ArtinGaloisNs1088 g → ℂ) (τ : ArtinGaloisNs1088 g) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (u i τ) * Polynomial.X ^ b i

private lemma matrix_linear_eq_of_mvpoly_poly_lem_430 (b : κ → ℕ) (u : κ → ArtinGaloisNs1088 g → ℂ) (τ : ArtinGaloisNs1088 g) (P : MvPolynomial κ ℂ) (s : ℂ) :
    (poly_eq_lem_2 b u τ P).eval s = eval (fun i => s ^ b i * u i τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [poly_eq_lem_2]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp only [poly_eq_lem_2, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

private lemma coeff_eq_of_mvpoly_poly_lem_264 {M : ℕ} {b : κ → ℕ} {u : κ → ArtinGaloisNs1088 g → ℂ}
    (hu : ∀ i, NormStruct26 W Δ M (b i) (u i)) (P : MvPolynomial κ ℂ) (k : ℕ) :
    NormStruct26 W Δ M k fun τ => (poly_eq_lem_2 b u τ P).coeff k := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C a =>
    rcases k with _ | k
    · have h : (fun τ => (poly_eq_lem_2 b u τ (C a)).coeff 0) = fun _ => a := by
        funext τ
        simp [poly_eq_lem_2]
      rw [h]
      exact norm_eq_lem_92 a
    · have h : (fun τ => (poly_eq_lem_2 b u τ (C a)).coeff (k + 1)) = fun _ => 0 := by
        funext τ
        simp [poly_eq_lem_2]
      rw [h]
      exact matrix_linear_eq_lem_4488 _
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add]
    exact matrix_linear_eq_lem_13688 (hp k) (hq k)
  | mul_X p i hp =>
    have key : ∀ τ, (poly_eq_lem_2 b u τ (p * X i)).coeff k =
        if b i ≤ k then (poly_eq_lem_2 b u τ p).coeff (k - b i) * u i τ else 0 := by
      intro τ
      have h : poly_eq_lem_2 b u τ (p * X i) =
          poly_eq_lem_2 b u τ p * Polynomial.X ^ b i * Polynomial.C (u i τ) := by
        rw [map_mul]
        simp only [poly_eq_lem_2, aeval_X]
        ring
      rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
    simp_rw [key]
    by_cases h : b i ≤ k
    · simp only [h, ↓reduceIte]
      have := matrix_linear_eq_lem_784 (hp (k - b i)) (hu i)
      rwa [Nat.sub_add_cancel h] at this
    · simp only [h, ↓reduceIte]
      exact matrix_linear_eq_lem_4488 k

private lemma coeff_eq_zero_of_mvpoly_poly_lem_64 [Fintype κ] (b : κ → ℕ) (u : κ → ArtinGaloisNs1088 g → ℂ) (τ : ArtinGaloisNs1088 g)
    (P : MvPolynomial κ ℂ) (k : ℕ) (hk : (∑ i, b i) * P.totalDegree < k) :
    (poly_eq_lem_2 b u τ P).coeff k = 0 := by
  classical
  rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro α hα
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt _ hk
  rw [poly_eq_lem_2, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  have h_abs_hyp_36 : ∀ i, ((Polynomial.C (u i τ) * Polynomial.X ^ b i) ^ α i).natDegree ≤
      α i * ∑ j, b j := fun i =>
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i))))
  calc _ ≤ ∑ i ∈ α.support, α i * ∑ j, b j := Finset.sum_le_sum fun i _ => h_abs_hyp_36 i
    _ = (∑ j, b j) * α.sum fun _ e => e := by rw [← Finset.sum_mul, mul_comm, Finsupp.sum]
    _ ≤ (∑ j, b j) * P.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hα)

private lemma ideal_mem_of_mvpoly_poly_lem_74 (b : κ → ℕ) (u : κ → ArtinGaloisNs1088 g → ℂ) (X : Set (ArtinGaloisNs1088 g))
    (P : MvPolynomial κ ℂ) (h : ∀ k, ∀ τ ∈ X, (poly_eq_lem_2 b u τ P).coeff k = 0) :
    P ∈ vanishingIdeal ℂ (cone_2 b u X) := by
  rw [mem_vanishingIdeal_iff]
  rintro x ⟨s, -, τ, hτ, hx⟩
  have h_step_hyp_45128 : poly_eq_lem_2 b u τ P = 0 := Polynomial.ext fun k => by simpa using h k τ hτ
  have hx' : x = fun i => s ^ b i * u i τ := funext hx
  subst hx'
  show eval _ P = 0
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_430, h_step_hyp_45128, Polynomial.eval_zero]

end Line

private lemma mvpoly_poly_sum_exists_lem_16 {κ : Type} [Fintype κ] {M : ℕ} {b : κ → ℕ} {u : κ → ArtinGaloisNs1088 g → ℂ}
    (hu : ∀ i, NormStruct26 W Δ M (b i) (u i)) (X : Set (ArtinGaloisNs1088 g)) (m C : ℕ)
    (hE : ∀ k : ℕ, ∃ E : Finset (ArtinGaloisNs1088 g), ↑E ⊆ X ∧ E.card ≤ C * (k + 1) ^ m ∧
      ∀ v, NormStruct26 W Δ M k v → (∀ τ ∈ E, v τ = 0) → ∀ τ ∈ X, v τ = 0)
    (q : Fin (m + 1 + 1) → MvPolynomial κ ℂ) :
    ∃ R : MvPolynomial (Fin (m + 1 + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (cone_2 b u X) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (∑ i, b i) * ∑ j, (q j).totalDegree := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = C * (e + 1) ^ (m + 1) := ⟨_, rfl⟩
  choose E _ h_le_hyp_2358 h_step_hyp_57612 using hE
  let mon : (Fin (m + 1 + 1) → Fin (L + 1)) → (Fin (m + 1 + 1) →₀ ℕ) :=
    fun f => Finsupp.equivFunOnFinite.symm fun j => (f j : ℕ)
  have h_step_hyp_18768 : Function.Injective mon := by
    intro f f' h
    funext j
    exact Fin.ext (by simpa [mon] using DFunLike.congr_fun h j)
  let ψ : ((Fin (m + 1 + 1) → Fin (L + 1)) → ℂ) →ₗ[ℂ] MvPolynomial (Fin (m + 1 + 1)) ℂ :=
    Fintype.linearCombination ℂ fun f => monomial (mon f) (1 : ℂ)
  let Λ : ((Fin (m + 1 + 1) → Fin (L + 1)) → ℂ) →ₗ[ℂ] ((Σ k : Fin (e * L + 1), ↥(E k)) → ℂ) :=
    LinearMap.pi fun p => (Polynomial.lcoeff ℂ (p.1 : ℕ)) ∘ₗ (poly_eq_lem_2 b u p.2.1).toLinearMap ∘ₗ
      (aeval q).toLinearMap ∘ₗ ψ
  have hcard : Module.finrank ℂ ((Σ k : Fin (e * L + 1), ↥(E k)) → ℂ) <
      Module.finrank ℂ ((Fin (m + 1 + 1) → Fin (L + 1)) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc ∑ k : Fin (e * L + 1), Fintype.card ↥(E k)
        ≤ ∑ _k : Fin (e * L + 1), C * (e * L + 1) ^ m := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Fintype.card_coe]
          have := k.isLt
          exact (h_le_hyp_2358 k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = C * (e * L + 1) ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ]; ring
      _ ≤ C * ((e + 1) * (L + 1)) ^ (m + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = L * (L + 1) ^ (m + 1) := by rw [hL, mul_pow]; ring
      _ < (L + 1) * (L + 1) ^ (m + 1) := mul_lt_mul_of_pos_right (Nat.lt_succ_self L) (by positivity)
      _ = (L + 1) ^ (m + 1 + 1) := by ring
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) hcard)
  rw [LinearMap.mem_ker] at hc
  have htd : (aeval q (ψ c)).totalDegree ≤ L * ∑ j, (q j).totalDegree := by
    simp only [ψ, Fintype.linearCombination_apply, map_sum, map_smul]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
    refine (totalDegree_smul_le _ _).trans ?_
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans ?_
    simp only [mon, Finsupp.coe_equivFunOnFinite_symm]
    exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (f j).isLt)
  refine ⟨ψ c, fun h0 => hc0 ?_, ideal_mem_of_mvpoly_poly_lem_74 b u X _ fun k τ hτ => ?_⟩
  · funext f
    have := congrArg (fun p => p.coeff (mon f)) h0
    simpa [ψ, Fintype.linearCombination_apply, coeff_sum, coeff_monomial, h_step_hyp_18768.eq_iff] using this
  by_cases hk : k ≤ e * L
  · refine h_step_hyp_57612 k _ (coeff_eq_of_mvpoly_poly_lem_264 hu (aeval q (ψ c)) k) (fun τ' hτ' => ?_) τ hτ
    have := congrFun hc ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨τ', hτ'⟩⟩
    simpa [Λ] using this
  · refine coeff_eq_zero_of_mvpoly_poly_lem_64 b u τ _ k ?_
    calc (∑ i, b i) * (aeval q (ψ c)).totalDegree ≤ (∑ i, b i) * (L * ∑ j, (q j).totalDegree) :=
          Nat.mul_le_mul_left _ htd
      _ = e * L := by rw [he]; ring
      _ < k := by omega

private lemma ideal_prime_prop_of_diff_on_diff_lem {κ : Type} {b : κ → ℕ} {u : κ → ArtinGaloisNs1088 g → ℂ}
    {X : Set (ArtinGaloisNs1088 g)} {τ₀ : ArtinGaloisNs1088 g} {m : ℕ} {D : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → ArtinGaloisNs1088 g}
    (hΦ : ComplexAnalyticNs64 X τ₀ m D Φ) (val_fld_5760 : MatrixLinearNs224) (hu : ∀ i, DifferentiableOn ℂ (fun w => u i (Φ w)) D) :
    (vanishingIdeal ℂ (cone_2 b u X)).IsPrime := by
  classical
  set D' : Set (Fin (m + 1) → ℂ) := {v | 0 < (v 0).re ∧ Fin.tail v ∈ D}
  have htail : Differentiable ℂ fun v : Fin (m + 1) → ℂ => Fin.tail v :=
    differentiable_pi.2 fun j => differentiable_apply j.succ
  have hopen : IsOpen D' :=
    (isOpen_lt continuous_const (continuous_re.comp (continuous_apply 0))).inter
      (hΦ.op.preimage htail.continuous)
  have hconv : Convex ℝ D' := by
    intro v core_arithmetic_eq_lem_15176 w hw a c ha hc hac
    refine ⟨?_, hΦ.conv core_arithmetic_eq_lem_15176.2 hw.2 ha hc hac⟩
    simp only [Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul]
    rcases (show 0 < a ∨ 0 < c by
      rcases ha.lt_or_eq with h | h
      exacts [Or.inl h, Or.inr (by linarith)]) with ha' | hc'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' core_arithmetic_eq_lem_15176.1) (mul_nonneg hc hw.1.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha core_arithmetic_eq_lem_15176.1.le) (mul_pos hc' hw.1)
  let pt : (Fin (m + 1) → ℂ) → κ → ℂ := fun v i => v 0 ^ b i * u i (Φ (Fin.tail v))
  have hdiff : ∀ P : MvPolynomial κ ℂ, DifferentiableOn ℂ (fun v => aeval (pt v) P) D' := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp only [aeval_C]; exact differentiableOn_const _
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, aeval_X]
      refine hp.mul (((differentiable_apply 0).pow _).differentiableOn.mul ?_)
      exact (hu i).comp htail.differentiableOn fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2
  have matrix_linear_exists_lem_288 : ∀ v ∈ D', pt v ∈ cone_2 b u X := by
    intro v core_arithmetic_eq_lem_15176
    refine ⟨v 0, fun h => by simpa [h] using core_arithmetic_eq_lem_15176.1, Φ (Fin.tail v), ?_, fun i => rfl⟩
    rw [← hΦ.IsAbsExistsPred156]
    exact ⟨_, core_arithmetic_eq_lem_15176.2, rfl⟩
  have hinf : Set.Infinite {t : ℂ | 0 < t.re} := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) + 1)) ?_ ?_
    · intro a c h
      exact_mod_cast (add_left_injective (1 : ℂ)) h
    · intro n
      show 0 < ((n : ℂ) + 1).re
      simp only [add_re, natCast_re, one_re]
      positivity
  have key : ∀ P : MvPolynomial κ ℂ, (∀ v ∈ D', aeval (pt v) P = 0) →
      P ∈ vanishingIdeal ℂ (cone_2 b u X) := by
    intro P hP
    rw [mem_vanishingIdeal_iff]
    rintro x ⟨s, -, τ, hτ, hx⟩
    rw [← hΦ.IsAbsExistsPred156] at hτ
    obtain ⟨w, hw, rfl⟩ := hτ
    have h_step_hyp_45128 : poly_eq_lem_2 b u (Φ w) P = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun t ht => ?_)
      have core_arithmetic_eq_lem_15176 : (Fin.cons t w : Fin (m + 1) → ℂ) ∈ D' := by
        refine ⟨by simpa using ht, by simpa using hw⟩
      have := hP _ core_arithmetic_eq_lem_15176
      simp only [pt, Fin.cons_zero, Fin.tail_cons] at this
      show (poly_eq_lem_2 b u (Φ w) P).eval t = 0
      rw [matrix_linear_eq_of_mvpoly_poly_lem_430]
      simpa [MvPolynomial.coe_aeval_eq_eval] using this
    have hxe : x = fun i => s ^ b i * u i (Φ w) := funext hx
    subst hxe
    have := matrix_linear_eq_of_mvpoly_poly_lem_430 b u (Φ w) P s
    rw [h_step_hyp_45128, Polynomial.eval_zero] at this
    simpa [MvPolynomial.coe_aeval_eq_eval] using this.symm
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    have h0 : (0 : Fin (m + 1) → ℂ) + Pi.single 0 1 ∈ D' := by
      refine ⟨by simp, ?_⟩
      have : Fin.tail ((0 : Fin (m + 1) → ℂ) + Pi.single 0 1) = 0 := by
        funext j
        simp [Fin.tail, Fin.succ_ne_zero]
      rw [this]
      exact hΦ.zero
    simpa using h _ (matrix_linear_exists_lem_288 _ h0)
  · rw [mem_vanishingIdeal_iff] at hPQ
    have hmul : ∀ v ∈ D', aeval (pt v) P * aeval (pt v) Q = 0 := fun v core_arithmetic_eq_lem_15176 => by
      simpa using hPQ _ (matrix_linear_exists_lem_288 v core_arithmetic_eq_lem_15176)
    rcases (val_fld_5760 (m + 1) D' _ hopen hconv (hdiff P)).2 _ (hdiff Q) hmul with h | h
    · exact Or.inl (key P h)
    · exact Or.inr (key Q h)

theorem mvpolyPolyIdealDef_2 {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hL : ConvexMeasureCellNs8 g M 𝒯) {𝔩 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ₀)
    (hΔ : MatrixLinearNs1254 M (submoduleAbsDef 𝔩 τ₀) Δ) {κ : Type} [Fintype κ] (b : κ → ℕ) (u : κ → ArtinGaloisNs1088 g → ℂ)
    (hu : ∀ i, NormStruct26 (submoduleAbsDef 𝔩 τ₀) Δ M (b i) (u i)) : (vanishingIdeal ℂ (cone_2 b u (submoduleAbsDef 𝔩 τ₀))).IsPrime ∧
    ∀ q : Fin (finrankDef_12 𝔩 τ₀ + 1 + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (finrankDef_12 𝔩 τ₀ + 1 + 1)) ℂ,
      R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (cone_2 b u (submoduleAbsDef 𝔩 τ₀)) := by
  obtain ⟨D, Φ, hΦ⟩ := matrix_linear_eq_lem_1338 g 𝔩 τ₀ hN
  refine ⟨ideal_prime_prop_of_diff_on_diff_lem hΦ convex_measure_eq_zero_lem_822 fun i => diff_on_diff_eq_lem_20 hΦ (hu i).artin_galois_prop_lem_1672, fun q => ?_⟩
  obtain ⟨C, hC⟩ := matrix_linear_eq_of_mvpoly_poly_lem_8 hL hN hΔ
  exact mvpoly_poly_sum_exists_lem_16 hu _ _ C hC q

end CoreArithmeticNs192.CoreArithmeticNs1006
