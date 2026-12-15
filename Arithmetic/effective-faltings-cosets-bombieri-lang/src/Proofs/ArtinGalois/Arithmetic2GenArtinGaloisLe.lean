module

public import Proofs.WittSubspace.Arithmetic2WittPrime26

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
namespace ArtinGaloisGenNs2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

section Gen
variable {K : Type} [Field K]

theorem artin_galois_le_of_mvpoly_poly_lem_24 {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)

theorem artin_galois_mem_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K dep}
    (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_32.1 h b hb).le.trans hγ

theorem artin_galois_mem_of_prime_lem_34 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K dep}
    (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 h b hb).trans hγ

theorem artin_galois_le_of_prime_lem_20 (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ν => n)) : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r := by
  unfold submoduleAbsDef_20
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => artin_galois_mem_of_prime_lem_34 hQ ?_)
  exact_mod_cast hk

end Gen

theorem witt_mvpoly_poly_le_lem_2 (k : ℕ) : k ≤ blockSize k := (Nat.le_self_pow two_ne_zero k).trans (witt_subspace_le_lem_208 k)

section h_step_hyp_13046
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem mvpoly_poly_eq_of_witt_lem_16 {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf =
      map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]

end h_step_hyp_13046

theorem witt_eq_of_mvpoly_lem_38 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))) (h_step_hyp_25156 : IsWittPrimeCoeffEqPred4)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (wittPrimeDef_26 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (u j, i))) ^ e) ∈
      Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyMvpolyDef_436 co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (wittPrimeDef_26 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ)))) (IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (u j, i))) =
      IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => h_step_hyp_25156 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n _ (u j, i)
  have hA : (wittPrimeDef_26 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ)))) (∏ i, IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (rename (fun a => (u j, a)) (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p)),
      mvpoly_poly_eq_of_witt_lem_16 p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, val_fld_1674⟩ : ∃ E : ℤ, mvpolyPolyMvpolyDef_436 co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyMvpolyDef_436 co Nf z u j)) =
      (E : (MatrixLinearNs370.AlgClosureLoc6 p)) • IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (rename (fun a => (u j, a)) (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have val_fld_2138 : (E : (MatrixLinearNs370.AlgClosureLoc6 p)) * (E : (MatrixLinearNs370.AlgClosureLoc6 p)) = 1 := by rw [← Int.cast_mul, val_fld_1674, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (MatrixLinearNs370.AlgClosureLoc6 p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, val_fld_2138, one_pow, mul_one]

theorem witt_eq_of_prime_lem_20 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (h_not_hyp_16 : ¬ (p : ℤ) ∣ Δ)
    (matrix_linear_eq_lem_10524 : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p)) (Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) = σ x := by
  have mvpoly_poly_coeff_eq_lem_106 : ∀ w : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))).coeff 0 = (Δ : (MatrixLinearNs370.AlgClosureLoc6 p)) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := (MatrixLinearNs370.AlgClosureLoc6 p))) Δ
    rw [h0]
    intro h
    exact h_not_hyp_16 ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p Δ).1 h)
  simp only [mvpoly_poly_coeff_eq_lem_106]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) =
        Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [matrix_linear_eq_lem_10524 x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

end ArtinGaloisGenNs2

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

theorem artin_galois_eq_lem_1284 : IsWittSubspaceEqPred520 := by
  intro h_step_hyp_31798 h_step_hyp_61088 h_step_hyp_25156 h_step_hyp_1640 h_step_hyp_8776 val_fld_4070 h_step_hyp_36814 h_step_hyp_60858 F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ h_step_hyp_52638 _hn h_step_hyp_60142 hρ hrel h_not_hyp_16 hσ h_mem_hyp_1406 G hG
  have hN := h_step_hyp_60858 F d θ f Δ co Nf p σ hθ h_step_hyp_60142 hσ
  have core_arithmetic_eq_lem_15176 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (fun q : ι × Fin d => co (z q.1) q.2)) ((wittPrimeDef_26 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine h_mem_hyp_1406 _ (h_step_hyp_1640 p (MatrixLinearNs370.AlgClosureLoc6 p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (blockSize k) s (wittPrimeDef_26 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + IsWittSubspaceLePred76 k) γ (fun j => γ j + IsWittSubspaceLePred76 k * k)
      (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (u j, i))) ^ g j)
      (fun j _ => IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyMvpolyDef_436 co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine ArtinGaloisGenNs2.artin_galois_le_of_mvpoly_poly_lem_24 _ _ _ fun P hP a ha => ?_
      have hd := h_step_hyp_31798 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine ArtinGaloisGenNs2.artin_galois_mem_of_prime_lem_16 hd ?_
      have h1 : deg_ne_lem p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := supp_iff_lem_50.1 hP a ha
      exact h1.trans (by exact_mod_cast ArtinGaloisGenNs2.witt_mvpoly_poly_le_lem_2 k)
    · intro j _
      refine ArtinGaloisGenNs2.artin_galois_le_of_mvpoly_poly_lem_24 _ _ _ fun P hP a ha => ?_
      have hP1 : deg_ne_lem p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k :=
        supp_iff_lem_50.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : deg_ne_lem p (fun q : ι × Fin d => τ q.1) a ≤ γ j := supp_iff_lem_50.1 (Submodule.mem_inf.1 hP).2 a ha
      have core_arithmetic_eq_lem_3242 := ArtinGaloisGenNs2.artin_galois_mem_of_prime_lem_16 (h_step_hyp_31798 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have has_deriv_eq_lem_62 := ArtinGaloisGenNs2.artin_galois_mem_of_prime_lem_16 (h_step_hyp_31798 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ IsWittSubspaceLePred76 k := by unfold IsWittSubspaceLePred76; positivity
      have h3 := h_step_hyp_8776 p (MatrixLinearNs370.AlgClosureLoc6 p) (ι × Fin d) n k (fun q => τ q.1) (IsWittSubspaceLePred76 k) (γ j) hδ (Submodule.mem_inf.2 ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩)
      exact Submodule.mem_inf.2 ⟨ArtinGaloisGenNs2.artin_galois_mem_of_prime_lem_34 core_arithmetic_eq_lem_3242 (by exact_mod_cast ArtinGaloisGenNs2.witt_mvpoly_poly_le_lem_2 k), h3⟩
    · exact (val_fld_4070 p (MatrixLinearNs370.AlgClosureLoc6 p) (ι × Fin d) κ d n k (wittPrimeDef_26 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ' i))
        (h_step_hyp_36814 F d ι κ n k θ f Δ co ρ' ρ p σ hθ h_not_hyp_16 hρ hrel)).trans
        (ArtinGaloisGenNs2.artin_galois_le_of_prime_lem_20 p n (ArtinGaloisGenNs2.witt_mvpoly_poly_le_lem_2 k) _)
    · intro j _ _
      exact ArtinGaloisGenNs2.witt_eq_of_mvpoly_lem_38 p n θ Δ co Nf z u σ h_step_hyp_25156 hN j (g j)
  have hE := h_step_hyp_61088 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ))) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (fun q : ι × Fin d => co (z q.1) q.2))
  have matrix_linear_exists_lem_288 : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p)) ((fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => ArtinGaloisGenNs2.witt_eq_of_prime_lem_20 p θ Δ co (σ q.2) h_not_hyp_16 hθ.coord (z q.1)
  have key : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (wittPrimeDef_26 p (MatrixLinearNs370.AlgClosureLoc6 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n)) matrix_linear_exists_lem_288.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact core_arithmetic_eq_lem_15176)

end Arithmetic2
