import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section

namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma eval_eq_lem_43 {σ : Type} {n : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) P = t ^ n * eval x P := by
  classical
  simp only [eval_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hP.degree_eq_sum_deg_support hd]
  ring

private lemma eval_eq_zero_of_mvpoly_complex_lem_17 {σ : Type} (C : Set (σ → ℂ))
    (hC : ∀ x ∈ C, ∀ t : ℂ, t ≠ 0 → t • x ∈ C) {P : MvPolynomial σ ℂ}
    (hP : ∀ x ∈ C, eval x P = 0) (k : ℕ) : ∀ x ∈ C, eval x (homogeneousComponent k P) = 0 := by
  classical
  intro x hx
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent i P)) * Polynomial.X ^ i
  have hp : ∀ t : ℂ, p.eval t = eval (t • x) P := by
    intro t
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum,
      eval_eq_lem_43 (homogeneousComponent_isHomogeneous _ _), mul_comm]
  have aux_sym_6647 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ) ?_ (Set.finite_singleton 0).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hp, hP _ (hC x hx t ht)]
  by_cases hk : k ≤ P.totalDegree
  · have h := congrArg (fun q => q.coeff k) aux_sym_6647
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at h
    simpa [Nat.lt_succ_of_le hk] using h
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private lemma mvpoly_complex_lem_35 {n k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous k) (h0 : P ≠ 0) :
    ∃ S : MvPolynomial (Fin n) ℂ, S ≠ 0 ∧
      ∀ y : Fin n → ℂ, eval y S = eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P := by
  have h_step_33668 : ∀ (Q : MvPolynomial (Fin (n + 1)) ℂ) (y : Fin n → ℂ),
      eval y (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) Q) =
        eval (Fin.cons 1 y : Fin (n + 1) → ℂ) Q := by
    intro Q y
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, aeval_X, eval_X]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have aux_sym_398 := h_step_33668 P
  refine ⟨_, fun hS => h0 ?_, aux_sym_398⟩
  have aux_sym_3246 : ∀ y : Fin n → ℂ, eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P = 0 := fun y => by
    rw [← aux_sym_398, hS, map_zero]
  have h_step_52942 : X 0 * P = 0 := by
    apply MvPolynomial.funext
    intro z
    by_cases hz : z 0 = 0
    · simp [hz]
    · have hzs : z = z 0 • (Fin.cons 1 (fun i => z i.succ / z 0) : Fin (n + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [mul_div_cancel₀ _ hz]
      rw [map_mul, map_zero, hzs, eval_eq_lem_43 hP, aux_sym_3246, mul_zero, mul_zero]
  rcases mul_eq_zero.mp h_step_52942 with h | h
  · exact absurd h (X_ne_zero _)
  · exact h

private lemma mvpoly_lem_229 {n : ℕ} {R : MvPolynomial (Fin n) ℂ} (h0 : R ≠ 0) :
    ∃ H : MvPolynomial (Fin (n + 1)) ℂ, H ≠ 0 ∧ ∀ z : Fin (n + 1) → ℂ,
      (z 0 ≠ 0 → eval (fun i => z i.succ / z 0) R = 0) → eval z H = 0 := by
  classical
  set D := R.totalDegree
  let H₀ : MvPolynomial (Fin (n + 1)) ℂ := ∑ k ∈ Finset.range (D + 1),
    X 0 ^ (D - k) * rename Fin.succ (homogeneousComponent k R)
  have aux_sym_398 : ∀ z : Fin (n + 1) → ℂ, z 0 ≠ 0 →
      eval z H₀ = z 0 ^ D * eval (fun i => z i.succ / z 0) R := by
    intro z hz
    have hz' : z ∘ Fin.succ = z 0 • (fun i => z i.succ / z 0) := by
      funext i
      simp [mul_div_cancel₀ _ hz]
    conv_rhs => rw [← sum_homogeneousComponent R]
    simp only [H₀, map_sum, map_mul, map_pow, eval_X, eval_rename, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hz', eval_eq_lem_43 (homogeneousComponent_isHomogeneous k R), ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  refine ⟨X 0 * H₀, fun h => h0 ?_, fun z hz => ?_⟩
  · have hH : H₀ = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (X_ne_zero _)
      · exact h1
    apply MvPolynomial.funext
    intro y
    have h1 := aux_sym_398 (Fin.cons 1 y) (by simp)
    rw [hH, map_zero] at h1
    simpa using h1.symm
  · by_cases h : z 0 = 0
    · simp [h]
    · rw [map_mul, aux_sym_398 z h, hz h]
      simp

variable {g M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

private lemma aux_mem_lem_392 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma subset_of_subgroup_lem_3 (hL2 : AuxNs459) (Γ : Subgroup (aux_sym_5458 g)) (X : Set (aux_sym_3628 g)) :
    X ⊆ aux_sym_1032 Γ X := by
  intro x hx
  refine ⟨1, Γ.one_mem, x, hx, ?_⟩
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have aux_sym_3753 : aux_sym_345 ((1 : aux_sym_5458 g) : AuxNs196 g ℤ) = 1 := by
    simp [aux_sym_345]
  rw [h1, aux_sym_3753, (h3 x).1]

private lemma eq_zero_of_complex_lem_155 (hA2 : aux_sym_10) (hL : AuxNs5727 g M 𝒯) {X : Set (aux_sym_3628 g)} (hX : X ⊆ aux_sym_5808 g)
    {f : aux_sym_3628 g → ℂ} (hf : f ∈ complexDef_327 M) (h : ∀ x ∈ X, f x = 0) :
    ∀ x ∈ aux_sym_1032 (aux_sym_472 g M) X, f x = 0 := by
  rintro x ⟨γ, hγ, τ', hτ', rfl⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, -, hs⟩ := ((hA2 g M 𝒯 hL).1 γ).1 hγ τ' (hX hτ')
  have h' : eval (aux_sym_9136 M τ') P = 0 := h τ' hτ'
  change eval (aux_sym_9136 M (aux_sym_47 γ.1 τ')) P = 0
  rw [hs, eval_eq_lem_43 hP, h', mul_zero]

private lemma aux_sym_1879 (hA2 : aux_sym_10) (aux_sym_5044 : aux_sym_8971) (aux_sym_9466 : aux_sym_705) (h_step_45589 : AuxNs6134) (hL : AuxNs5727 g M 𝒯)
    {𝔩 : Lie g} {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ) :
    ∀ f ∈ complexDef_327 M, ∀ f' ∈ complexDef_327 M, (∀ x ∈ aux_sym_179 𝔩 τ, f x * f' x = 0) →
      (∀ x ∈ aux_sym_179 𝔩 τ, f x = 0) ∨ ∀ x ∈ aux_sym_179 𝔩 τ, f' x = 0 := by
  intro f hf f' hf' aux_sym_8200
  obtain ⟨D, Φ, hΦ⟩ := aux_sym_5044 g 𝔩 τ hN
  have hws : aux_sym_179 𝔩 τ ⊆ aux_sym_5808 g := fun x hx => hx.1
  have h_step_21241 := (h_step_45589 g M 𝒯 hL (aux_sym_179 𝔩 τ) τ (aux_sym_5355 𝔩 τ) D Φ hws hΦ).1
  have hdiff : ∀ f ∈ complexDef_327 M, DifferentiableOn ℂ (fun w => f (Φ w)) D := by
    rintro f ⟨k, P, hP, -, rfl⟩
    exact h_step_21241 _ ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 k P hP).aux_sym_5811
  have hmem : ∀ w ∈ D, Φ w ∈ aux_sym_179 𝔩 τ := fun w hw => hΦ.aux_sym_4418 ▸ Set.mem_image_of_mem Φ hw
  have aux_sym_3246 : ∀ (h : aux_sym_3628 g → ℂ), (∀ w ∈ D, h (Φ w) = 0) → ∀ x ∈ aux_sym_179 𝔩 τ, h x = 0 := by
    intro h hD x hx
    rw [← hΦ.aux_sym_4418] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hD w hw
  rcases (aux_sym_9466 (aux_sym_5355 𝔩 τ) D (fun w => f (Φ w)) hΦ.op hΦ.conv (hdiff f hf)).2 (fun w => f' (Φ w))
      (hdiff f' hf') (fun w hw => aux_sym_8200 _ (hmem w hw)) with h | h
  · exact Or.inl (aux_sym_3246 f h)
  · exact Or.inr (aux_sym_3246 f' h)

private lemma aux_lem_4185 (hL2 : AuxNs459) (hA2 : aux_sym_10) (h_step_40927 : auxDef_10560) (hL : AuxNs5727 g M 𝒯) {𝔩 : Lie g}
    {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ) : aux_sym_223 (complexDef_327 M) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ)) := by
  have hws : aux_sym_179 𝔩 τ ⊆ aux_sym_5808 g := fun x hx => hx.1
  have hL' := hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL'
  refine ⟨{f | f ∈ complexDef_327 M ∧ ∀ x ∈ aux_sym_179 𝔩 τ, f x = 0}, fun f hf => hf.1, ?_⟩
  ext x
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨aux_mem_lem_392 hL2 γ (hws hτ'),
      fun f hf => eq_zero_of_complex_lem_155 hA2 hL hws hf.1 hf.2 _ ⟨γ, hγ, τ', hτ', rfl⟩⟩
  · rintro ⟨hx, hxf⟩
    have hC := h_step_40927 g M 𝒯 hL 𝔩 τ hN Empty (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    simp only at hC
    set A := aux_decl_194 (Sum.elim (fun _ => 1) (fun e : Empty => e.elim))
      (Sum.elim (fun i τ => aux_sym_9136 M τ i) (fun e : Empty => e.elim)) (aux_sym_179 𝔩 τ)
    have hAs : ∀ z ∈ A, ∀ t : ℂ, t ≠ 0 → t • z ∈ A := by
      rintro z ⟨s, hs, τ', hτ', hz⟩ t ht
      refine ⟨t * s, mul_ne_zero ht hs, τ', hτ', fun i => ?_⟩
      cases i with
      | inl i => simp only [Pi.smul_apply, hz, smul_eq_mul, Sum.elim_inl, pow_one]; ring
      | inr e => exact e.elim
    let y : aux_sym_6119 g M ⊕ Empty → ℂ := Sum.elim (aux_sym_9136 M x) (fun e => e.elim)
    have hy : y ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
      rw [mem_zeroLocus_iff]
      intro R hR
      rw [mem_vanishingIdeal_iff] at hR
      have hcomp : ∀ k, eval y (homogeneousComponent k R) = 0 := by
        intro k
        set P : MvPolynomial (aux_sym_6119 g M) ℂ :=
          rename (Sum.elim id (fun e : Empty => e.elim)) (homogeneousComponent k R) with hP
        have h_step_35345 : P.IsHomogeneous k := (homogeneousComponent_isHomogeneous k R).rename_isHomogeneous
        have h_step_47041 : ∀ z : aux_sym_6119 g M → ℂ,
            eval z P = eval (Sum.elim z (fun e : Empty => e.elim)) (homogeneousComponent k R) := by
          intro z
          rw [hP, eval_rename]
          have hz : z ∘ Sum.elim id (fun e : Empty => e.elim) = Sum.elim z (fun e : Empty => e.elim) := by
            funext i
            cases i with
            | inl i => rfl
            | inr e => exact e.elim
          rw [hz]
        have hf : (fun τ => eval (aux_sym_9136 M τ) P) ∈ complexDef_327 M := ⟨k, P, h_step_35345, fun _ => Set.mem_univ _, rfl⟩
        have h_step_17180 : ∀ x' ∈ aux_sym_179 𝔩 τ, eval (aux_sym_9136 M x') P = 0 := by
          intro x' hx'
          rw [h_step_47041]
          refine eval_eq_zero_of_mvpoly_complex_lem_17 A hAs (fun z hz => ?_) k _ ⟨1, one_ne_zero, x', hx', fun i => ?_⟩
          · exact hR z hz
          · cases i with
            | inl i => simp
            | inr e => exact e.elim
        have h := hxf _ ⟨hf, h_step_17180⟩
        rw [h_step_47041] at h
        exact h
      show eval y R = 0
      rw [← sum_homogeneousComponent R, map_sum]
      exact Finset.sum_eq_zero fun k _ => hcomp k
    obtain ⟨T, hT, h_step_9666⟩ := hB.aux_sym_4076 x hx
    obtain ⟨s, hs, τ', hτ', hyx⟩ := hC y hy ⟨T, hT, by simpa [y] using h_step_9666⟩
    have aux_sym_5649 : aux_sym_5591 (aux_sym_9136 M τ') (aux_sym_9136 M x) := ⟨s, hs, funext fun i => by simpa [y] using hyx (.inl i)⟩
    obtain ⟨γ, hγ, h_step_17966⟩ := hB.sep τ' (hws hτ') x hx aux_sym_5649
    exact ⟨γ, hγ, τ', hτ', h_step_17966⟩

private lemma aux_lem_10476 (hL2 : AuxNs459) (aux_sym_9456 : aux_sym_10759) (hA2 : aux_sym_10) (aux_sym_5044 : aux_sym_8971) (aux_sym_9466 : aux_sym_705) (h_step_45589 : AuxNs6134)
    (h_step_40927 : auxDef_10560) (hL : AuxNs5727 g M 𝒯) {𝔩 : Lie g} {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ) :
    auxDef_14139 (complexDef_327 M) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ)) := by
  have hws : aux_sym_179 𝔩 τ ⊆ aux_sym_5808 g := fun x hx => hx.1
  have hsub := subset_of_subgroup_lem_3 hL2 (aux_sym_472 g M) (aux_sym_179 𝔩 τ)
  have h_step_39153 : ∀ x ∈ aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ), x ∈ aux_sym_5808 g := by
    rintro x ⟨γ, -, τ', hτ', rfl⟩
    exact aux_mem_lem_392 hL2 γ (hws hτ')
  refine ⟨aux_lem_4185 hL2 hA2 h_step_40927 hL hN, ⟨τ, hsub (aux_sym_9456 g 𝔩 τ hN).1⟩, ?_⟩
  rintro Y Z ⟨aux_sym_1345, hTY, rfl⟩ ⟨aux_sym_10331, h_step_37116, rfl⟩ h_step_4428
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨x₁, hx₁, h_step_38438⟩, ⟨x₂, hx₂, hx₂'⟩⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at h_step_38438 hx₂'
  obtain ⟨f, h_step_47080, hf₁⟩ := h_step_38438 (h_step_39153 x₁ hx₁)
  obtain ⟨f', h_step_4797, hf₂⟩ := hx₂' (h_step_39153 x₂ hx₂)
  have aux_sym_8200 : ∀ x ∈ aux_sym_179 𝔩 τ, f x * f' x = 0 := by
    intro x hx
    rcases h_step_4428 (hsub hx) with h | h
    · rw [h.2 f h_step_47080, zero_mul]
    · rw [h.2 f' h_step_4797, mul_zero]
  rcases aux_sym_1879 hA2 aux_sym_5044 aux_sym_9466 h_step_45589 hL hN f (hTY h_step_47080) f' (h_step_37116 h_step_4797) aux_sym_8200 with h | h
  · exact hf₁ (eq_zero_of_complex_lem_155 hA2 hL hws (hTY h_step_47080) h x₁ hx₁)
  · exact hf₂ (eq_zero_of_complex_lem_155 hA2 hL hws (h_step_37116 h_step_4797) h x₂ hx₂)

private lemma aux_lem_23369 (hA2 : aux_sym_10) (h_step_15758 : aux_sym_10471) (hL : AuxNs5727 g M 𝒯) {𝔩 : Lie g} {τ : aux_sym_3628 g}
    (hN : aux_sym_5787 𝔩 τ) (c₀ : aux_sym_6119 g M) (j : Fin (aux_sym_5355 𝔩 τ + 1) → aux_sym_6119 g M) :
    ¬ F.AuxNs5689 (F.aux_sym_3151 (aux_sym_9136 M) c₀ (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ))) j := by
  intro hind
  have hA := hA2 g M 𝒯 hL
  have aux_sym_4336 : ∀ i : aux_sym_6119 g M, ComplexNormStruct2 M 1 (fun x => aux_sym_9136 M x i) := by
    intro i
    have h := hA.2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)
    simpa using h
  obtain ⟨-, hrel⟩ := h_step_15758 g M 𝒯 hL 𝔩 τ hN (aux_sym_6119 g M) (fun _ => 1) (fun i x => aux_sym_9136 M x i) aux_sym_4336
  let q : Fin (aux_sym_5355 𝔩 τ + 1 + 1) → MvPolynomial (aux_sym_6119 g M) ℂ := Fin.cons (X c₀) (fun i => X (j i))
  obtain ⟨R, h_step_12408, hR⟩ := hrel q
  let C' : Set (Fin (aux_sym_5355 𝔩 τ + 1 + 1) → ℂ) :=
    (fun x i => eval x (q i)) '' aux_decl_194 (fun _ : aux_sym_6119 g M => 1) (fun i x => aux_sym_9136 M x i) (aux_sym_179 𝔩 τ)
  have hq : ∀ (t : ℂ) (x : aux_sym_6119 g M → ℂ) i, eval (t • x) (q i) = t * eval x (q i) := by
    intro t x i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [q]
  have aux_sym_2955 : ∀ y ∈ C', ∀ t : ℂ, t ≠ 0 → t • y ∈ C' := by
    rintro _ ⟨x, ⟨s, hs, x', hx', hx⟩, rfl⟩ t ht
    refine ⟨t • x, ⟨t * s, mul_ne_zero ht hs, x', hx', fun i => ?_⟩, ?_⟩
    · simp [hx i, mul_assoc]
    · funext i
      simp [hq]
  have h_step_51366 : ∀ y ∈ C', eval y R = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (mem_vanishingIdeal_iff.1 hR) x hx
    rw [comp_aeval_apply] at h
    simpa using h
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k R ≠ 0 := by
    by_contra h
    push Not at h
    apply h_step_12408
    rw [← sum_homogeneousComponent R]
    simp [h]
  obtain ⟨S, hS0, hS⟩ := mvpoly_complex_lem_35 (homogeneousComponent_isHomogeneous k R) hk
  apply hS0
  apply hind S
  rw [F.aux_sym_3151, mem_vanishingIdeal_iff]
  rintro _ ⟨x, ⟨h_step_30374, hx0⟩, rfl⟩
  rw [aeval_eq_eval, eval_rename, hS]
  apply eval_eq_zero_of_mvpoly_complex_lem_17 C' aux_sym_2955 h_step_51366 k
  refine ⟨(aux_sym_9136 M x c₀)⁻¹ • aux_sym_9136 M x, ?_, ?_⟩
  · obtain ⟨γ, hγ, x', hx', rfl⟩ := h_step_30374
    obtain ⟨s, hs, hs'⟩ := (hA.1 γ).1 hγ x' hx'.1
    refine ⟨(aux_sym_9136 M (aux_sym_47 γ.1 x') c₀)⁻¹ * s, mul_ne_zero (inv_ne_zero hx0) hs, x', hx', fun i => ?_⟩
    simp [hs', mul_assoc]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [q, hx0]
    · simp [q, F.aux_sym_138, div_eq_inv_mul]

private lemma aux_ne_zero_lem_1189 (hL2 : AuxNs459) (hA2 : aux_sym_10) (aux_sym_5044 : aux_sym_8971) (h_step_45589 : AuxNs6134) (h_step_31903 : aux_sym_3867)
    (hL : AuxNs5727 g M 𝒯) {𝔩 : Lie g} {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ) :
    ∃ (c₀ : aux_sym_6119 g M) (j : Fin (aux_sym_5355 𝔩 τ) → aux_sym_6119 g M),
      (∃ x ∈ aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ), aux_sym_9136 M x c₀ ≠ 0) ∧
        F.AuxNs5689 (F.aux_sym_3151 (aux_sym_9136 M) c₀ (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ))) j := by
  obtain ⟨D, Φ, hch⟩ := aux_sym_5044 g 𝔩 τ hN
  obtain ⟨h_step_52819, h_step_31414⟩ := h_step_45589 g M 𝒯 hL (aux_sym_179 𝔩 τ) τ (aux_sym_5355 𝔩 τ) D Φ (fun x hx => hx.1) hch
  have hsub : aux_sym_179 𝔩 τ ⊆ aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ) := subset_of_subgroup_lem_3 hL2 (aux_sym_472 g M) (aux_sym_179 𝔩 τ)
  obtain ⟨r, hr, h_step_16192⟩ := Metric.isOpen_iff.1 hch.op 0 hch.zero
  have htail : ∀ w ∈ Metric.ball (0 : Fin (aux_sym_5355 𝔩 τ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply h_step_16192
    rw [mem_ball_zero_iff] at hw ⊢
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
      fun i => norm_le_pi_norm w i.succ) hw
  have hmem : ∀ w ∈ Metric.ball (0 : Fin (aux_sym_5355 𝔩 τ + 1) → ℂ) r, Φ (Fin.tail w) ∈ aux_sym_179 𝔩 τ := fun w hw =>
    hch.aux_sym_4418 ▸ Set.mem_image_of_mem Φ (htail w hw)
  have h_step_48973 : ∀ i : aux_sym_6119 g M, DifferentiableOn ℂ (fun v => aux_sym_9136 M (Φ v) i) D := by
    intro i
    have h := ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)).aux_sym_5811
    have h' : matrixComplexDerivDef_4 (fun τ' : aux_sym_3628 g => aux_sym_9136 M τ' i) := by simpa only [eval_X] using h
    exact h_step_52819 _ h'
  have h_step_30589 : Differentiable ℂ (fun w : Fin (aux_sym_5355 𝔩 τ + 1) → ℂ => Fin.tail w) :=
    differentiable_pi.2 fun i => differentiable_apply i.succ
  have hdiff : DifferentiableOn ℂ
      (fun w : Fin (aux_sym_5355 𝔩 τ + 1) → ℂ => (1 + w 0) • aux_sym_9136 M (Φ (Fin.tail w))) (Metric.ball 0 r) := by
    refine differentiableOn_pi.2 fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    refine DifferentiableOn.mul ((differentiable_apply 0).const_add 1).differentiableOn ?_
    exact (h_step_48973 i).comp h_step_30589.differentiableOn htail
  obtain ⟨j, hj⟩ := h_step_31903 (aux_sym_5355 𝔩 τ + 1) (aux_sym_6119 g M) _ r hr hdiff (h_step_31414 1 one_ne_zero)
  refine ⟨j 0, fun i => j i.succ, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine X_ne_zero (R := ℂ) (0 : Fin (aux_sym_5355 𝔩 τ + 1)) (hj _ fun w hw => ?_)
    simp only [eval_X, Pi.smul_apply, smul_eq_mul]
    rw [h _ (hsub (hmem w hw)), mul_zero]
  · intro R hR
    by_contra h0
    obtain ⟨H, h_step_8519, hH⟩ := mvpoly_lem_229 h0
    refine h_step_8519 (hj H fun w hw => hH _ fun hz => ?_)
    simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
    have hw0 : 1 + w 0 ≠ 0 := left_ne_zero_of_mul hz
    have hx0 : aux_sym_9136 M (Φ (Fin.tail w)) (j 0) ≠ 0 := right_ne_zero_of_mul hz
    have aux_sym_6589 := (MvPolynomial.mem_vanishingIdeal_iff.1 hR) _
      ⟨Φ (Fin.tail w), ⟨hsub (hmem w hw), hx0⟩, rfl⟩
    have hv' : eval (F.aux_sym_138 (aux_sym_9136 M) (j 0) (Φ (Fin.tail w)) ∘ fun i => j i.succ) R = 0 := by
      rw [← eval_rename]
      exact aux_sym_6589
    refine Eq.trans (congrArg (fun y => eval y R) (funext fun i => ?_)) hv'
    simp only [Function.comp_apply, F.aux_sym_138]
    exact mul_div_mul_left _ _ hw0

private lemma aux_eq_lem_6197 (hL2 : AuxNs459) (aux_sym_9456 : aux_sym_10759) (hA2 : aux_sym_10) (aux_sym_5044 : aux_sym_8971) (aux_sym_9466 : aux_sym_705) (h_step_15758 : aux_sym_10471)
    (h_step_45589 : AuxNs6134) (h_step_31903 : aux_sym_3867) (h_step_40927 : auxDef_10560) (aux_sym_4840 : auxDef_229) (hK1 : F.AuxNs249) (hK2 : F.AuxNs452) (h_step_11496 : F.aux_sym_8323)
    (hL : AuxNs5727 g M 𝒯) {𝔩 : Lie g} {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ) :
    dim (complexDef_327 M) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ)) = aux_sym_5355 𝔩 τ := by
  have hsub := aux_lem_10476 hL2 aux_sym_9456 hA2 aux_sym_5044 aux_sym_9466 h_step_45589 h_step_40927 hL hN
  have h_step_6494 : F.auxDef_14139 (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ)) := hsub
  have aux_sym_3024 := aux_sym_4840 g M 𝒯 hL
  obtain ⟨c₀, j, hx, hind⟩ := aux_ne_zero_lem_1189 hL2 hA2 aux_sym_5044 h_step_45589 h_step_31903 hL hN
  have hdim := (h_step_11496 (aux_sym_3628 g) (aux_sym_6119 g M) (aux_sym_5808 g) (aux_sym_9136 M) 𝒯 aux_sym_3024).2 _ c₀ h_step_6494 hx
  have hprime := (((hK2 (aux_sym_3628 g) (aux_sym_6119 g M) (aux_sym_5808 g) (aux_sym_9136 M) 𝒯 aux_sym_3024).2 c₀).1 _ h_step_6494 hx).1
  have hrank := (hK1 (aux_sym_6119 g M) _ hprime).1
  change F.dim (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)) _ = _
  rw [hdim]
  refine le_antisymm ?_ ((hrank _).2 ⟨j, hind⟩)
  by_contra hlt
  obtain ⟨j', hj'⟩ := (hrank (aux_sym_5355 𝔩 τ + 1)).1 (Nat.succ_le_of_lt (not_le.1 hlt))
  exact aux_lem_23369 hA2 h_step_15758 hL hN c₀ j' hj'

end aux_sym_9078

theorem aux_sym_9078.AuxNs2023.aux_lem_15428 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.aux_sym_10 → aux_sym_9078.aux_sym_8971 → aux_sym_9078.aux_sym_705 → aux_sym_9078.aux_sym_10471 → aux_sym_9078.AuxNs6134 → aux_sym_9078.aux_sym_3867 → aux_sym_9078.auxDef_10560 → aux_sym_9078.auxDef_229 → aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.auxDef_11124 := by
  intro hL2 aux_sym_9456 hA2 aux_sym_5044 aux_sym_9466 h_step_15758 h_step_45589 h_step_31903 h_step_40927 aux_sym_4840 hK1 hK2 h_step_11496 g M 𝒯 hL
  exact ⟨fun 𝔩 τ hN => ⟨aux_sym_9078.aux_lem_10476 hL2 aux_sym_9456 hA2 aux_sym_5044 aux_sym_9466 h_step_45589 h_step_40927 hL hN,
      aux_sym_9078.aux_eq_lem_6197 hL2 aux_sym_9456 hA2 aux_sym_5044 aux_sym_9466 h_step_15758 h_step_45589 h_step_31903 h_step_40927 aux_sym_4840 hK1 hK2 h_step_11496 hL hN⟩,
    fun 𝔩 τ hN => aux_sym_9078.aux_sym_1879 hA2 aux_sym_5044 aux_sym_9466 h_step_45589 hL hN⟩
