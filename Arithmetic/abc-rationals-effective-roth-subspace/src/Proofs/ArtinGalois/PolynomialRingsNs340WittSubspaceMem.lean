import Proofs.WittSubspace.PolynomialRingsNs340SuppLePred2

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section ArtinGaloisNs1996

variable {σ : Type} {p : ℕ} [Fact p.Prime] {dep : σ → ℕ} {K : Type} [CommRing K]

private theorem witt_subspace_mem_lem_182 {Q : CoreArithmeticNs16 K dep} {γ γ' : ℝ} (h : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ IsSubmoduleAbsLePred p dep K 1 γ' :=
  (supp_iff_lem_50 (p := p)).2 fun a ha => ((supp_iff_lem_50 (p := p)).1 h a ha).trans hγ

private theorem witt_subspace_mem_of_prime_lem_20 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 0 := by
  simpa using abs_mem_lem_232 (p := p) (ω := 1) (γ := 0) (Q := (0 : CoreArithmeticNs16 K dep)) (zero_mem _) 0

private theorem witt_subspace_mem_lem_106 {S T C V : CoreArithmeticNs16 K dep} (hS : S ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (hT : T ∈ IsSubmoduleAbsLePred p dep K 1 1) (hC : C ∈ IsSubmoduleAbsLePred p dep K 1 1) (hV : V ∈ IsSubmoduleAbsLePred p dep K 1 1) (a G : ℕ) :
    ∃ α β : CoreArithmeticNs16 K dep, α ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ IsSubmoduleAbsLePred p dep K 1 2 := witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hS hT) (by norm_num)
  have h_step_hyp_40454 : C * V ∈ IsSubmoduleAbsLePred p dep K 1 2 := witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hC hV) (by norm_num)
  have hx := Submodule.add_mem _ hST h_step_hyp_40454
  induction a generalizing G with
  | zero =>
    exact ⟨_, 0, witt_subspace_mem_lem_182 (abs_mem_lem_232 hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    induction G with
    | zero =>
      exact ⟨0, _, zero_mem _, witt_subspace_mem_lem_182 (abs_mem_lem_232 hx (a + 1)) (by push_cast; linarith),
        by simp⟩
    | succ G h_eq_hyp_9832 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, h_step_hyp_50378, e₂⟩ := h_eq_hyp_9832
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂,
        Submodule.add_mem _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hS hα₁) ?_)
          (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 h_step_hyp_40454 hα₂) ?_),
        Submodule.add_mem _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hST hβ₁) ?_)
          (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hC h_step_hyp_50378) ?_),
        ?_⟩
      iterate 4 (push_cast; linarith)
      rw [show a + (G + 1) = a + G + 1 by omega] at e₁
      rw [show a + 1 + G = a + G + 1 by omega] at e₂
      rw [show a + 1 + (G + 1) = a + G + 1 + 1 by omega]
      linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem witt_subspace_mem_lem_34 {B : CoreArithmeticNs16 K dep} (hB : B ∈ IsSubmoduleAbsLePred p dep K 1 2) (N : ℕ) :
    ∃ γ : CoreArithmeticNs16 K dep, γ ∈ IsSubmoduleAbsLePred p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ IsSubmoduleAbsLePred p dep K 1 2 :=
    Submodule.add_mem _ (witt_subspace_mem_lem_182 witt_subspace_mem_of_prime_lem_20 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (witt_subspace_mem_lem_182 hγ (by push_cast; linarith))
      (witt_subspace_mem_lem_182 (abs_mem_lem_232 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem artin_galois_mem_lem_586 {S T C V : CoreArithmeticNs16 K dep} (hS : S ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (hT : T ∈ IsSubmoduleAbsLePred p dep K 1 1) (hC : C ∈ IsSubmoduleAbsLePred p dep K 1 1) (hV : V ∈ IsSubmoduleAbsLePred p dep K 1 1) (a G : ℕ) :
    ∃ α β γ : CoreArithmeticNs16 K dep, α ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧ γ ∈ IsSubmoduleAbsLePred p dep K 1 (2 * ((a : ℝ) + G)) ∧
      1 = T ^ a * α + V ^ G * β + (S * T + C * V - 1) * γ := by
  have hB : S * T + C * V - 1 ∈ IsSubmoduleAbsLePred p dep K 1 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hS hT) (by norm_num))
      (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hC hV) (by norm_num))) (witt_subspace_mem_lem_182 witt_subspace_mem_of_prime_lem_20 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := witt_subspace_mem_lem_106 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := witt_subspace_mem_lem_34 hB (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (witt_subspace_mem_lem_182 hγ (by push_cast; linarith)), ?_⟩
  rw [add_sub_cancel] at e₂
  linear_combination e₁ - e₂

private theorem coeff_eq_of_mvpoly_poly_lem_314 (K : Type) [Field K] [CharP K p] (n : ℕ)
    (P : MvPolynomial σ ℤ) :
    ((aeval (threeSiteGhzOrWittVar p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  have : CharP (CoreArithmeticNs16 K fun _ : σ => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (CoreArithmeticNs16 K fun _ : σ => n) p := ExpChar.prime Fact.out
  have h : (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoreArithmeticNs16 K fun _ : σ => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (threeSiteGhzOrWittVar p (fun _ : σ => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, IsPolynomialRingsExistsPred102]
      rfl
  exact (RingHom.congr_fun h P).symm

private theorem artin_galois_eq_lem_5778 {n : ℕ} (hn : 0 < n) (v : ConvexMeasureNs106 fun _ : σ => n)
    (core_arithmetic_eq_lem_15176 : v.1.2 = 0) : deg_ne_lem p 1 (Finsupp.single v (p ^ (n - 1))) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_single, Pi.one_apply, one_mul, val_iff_lem_160, core_arithmetic_eq_lem_15176, nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [Fact p.Prime] in
private theorem supp_eq_lem_2 [Nontrivial K] {n : ℕ} (v : ConvexMeasureNs106 fun _ : σ => n) :
    (X v ^ p ^ (n - 1) : CoreArithmeticNs16 K fun _ : σ => n).support = {Finsupp.single v (p ^ (n - 1))} := by
  classical
  simp [X_pow_eq_monomial, support_monomial]

private theorem artin_galois_mem_lem_358 [Nontrivial K] {n : ℕ} (hn : 0 < n)
    (v : ConvexMeasureNs106 fun _ : σ => n) (core_arithmetic_eq_lem_15176 : v.1.2 = 0) :
    (X v ^ p ^ (n - 1) : CoreArithmeticNs16 K fun _ : σ => n) ∈ IsSubmoduleAbsLePred p (fun _ : σ => n) K 1 1 :=
  (supp_iff_lem_50 (p := p)).2 fun b hb => by
    rw [supp_eq_lem_2, Finset.mem_singleton] at hb
    rw [hb, artin_galois_eq_lem_5778 hn v core_arithmetic_eq_lem_15176]

end ArtinGaloisNs1996

variable {ι κ φ : Type} {n s k : ℕ}

theorem artin_galois_prop_of_mvpoly_poly_lem_346 (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : PolynomialRingsStruct410 κ φ s) :
    ((mvpolyPolyDef_568 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MvPolynomial.map (Int.castRingHom _)
        (mvpolyPolyAbsDef_20 n k τ ρ u i)) :=
  coeff_eq_of_mvpoly_poly_lem_314 _ n _

theorem artin_galois_prop_of_mvpoly_poly_lem_430 (hn : 0 < n) (hk : 1 ≤ k) (τ : ι → ℝ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
    (i : PolynomialRingsStruct410 κ φ s) :
    ((mvpolyPolyDef_568 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈
      Arithmetic2.submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_1110 k) (mvpolyPolyDef_568 (s := s) p n k τ ρ u) :=
          by
  let v : ConvexMeasureNs106 fun _ : PolynomialRingsStruct410 κ φ s => n := ⟨(i, 0), hn⟩
  have IsPolyCoeffNatDegLePred6 := artin_galois_eq_lem_5778 (p := p) hn v rfl
  have hsupp := supp_eq_lem_2 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) v
  have hk' : (1 : ℝ) ≤ polynomialRingsDef_1110 k := by
    unfold polynomialRingsDef_1110
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hk 8)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨(supp_iff_lem_72 (p := p)).2 ?_,
    (supp_iff_lem_50 (p := p)).2 ?_⟩, ?_⟩
  · simp [hsupp, IsPolyCoeffNatDegLePred6]
  · simpa [hsupp, IsPolyCoeffNatDegLePred6] using hk'
  · simp only [AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354]
    rfl

theorem witt_subspace_mem_lem_314 (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ) (a G : ℕ) :
    ∃ α β γ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct210 ι φ s => n),
      α ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧ β ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧
      γ ∈ IsSubmoduleAbsLePred p _ _ 1 (2 * (a + G)) ∧
      1 = absDef_502 p _ n hn ^ a * α + IsPolynomialRingsExistsPred102 p _ _ (X (mvpolyPolyDef_1218 j f 0)) ^ G * β +
        ((mvpolyPolyDef_568 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1)
          * γ := by
  have : CharP (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct210 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (MatrixLinearNs370.AlgClosureLoc6 p)) p
  have : ExpChar (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct210 ι φ s => n) p := ExpChar.prime Fact.out
  have hc : ∀ l, (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0 =
      X (σ := ConvexMeasureNs106 fun _ : PolynomialRingsStruct210 ι φ s => n) ⟨(l, 0), hn⟩ := fun _ => by
    simp [threeSiteGhzOrWittVar, hn]
  let x : PolynomialRingsStruct210 ι φ s → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct210 ι φ s => n :=
    fun l => (threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff 0 ^ p ^ (n - 1)
  have hx : ∀ l, x l ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct210 ι φ s => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := fun l => by
    simp only [x, hc]
    exact artin_galois_mem_lem_358 hn _ rfl
  have hB : ((mvpolyPolyDef_568 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (mvpolyPolyDef_1218 j f 2) * x polynomialRingsDef_282 + x (mvpolyPolyDef_1218 j f 3) * x (mvpolyPolyDef_1218 j f 0) - 1 := by
    change (WittVector.constantCoeff (aeval (threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p))
      (X (mvpolyPolyDef_1218 j f 2) * X polynomialRingsDef_282 + X (mvpolyPolyDef_1218 j f 3) * X (mvpolyPolyDef_1218 j f 0) - 1 :
        MvPolynomial (PolynomialRingsStruct210 ι φ s) ℤ))) ^ p ^ (n - 1) = _
    simp only [map_sub, map_add, map_mul, map_one, aeval_X, sub_pow_char_pow, add_pow_char_pow,
      mul_pow, one_pow]
    rfl
  have hT : absDef_502 p _ n hn = x polynomialRingsDef_282 := by
    rw [show x polynomialRingsDef_282 = _ from congrArg (· ^ p ^ (n - 1)) (hc polynomialRingsDef_282)]
    rfl
  have hV : IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (mvpolyPolyDef_1218 j f 0)) = x (mvpolyPolyDef_1218 j f 0) := by
    simp only [IsPolynomialRingsExistsPred102, aeval_X, x]
  rw [hV, hB, hT]
  exact artin_galois_mem_lem_586 (hx _) (hx _) (hx _) (hx _) a G

end ExplicitBounds.PolynomialRingsNs340
