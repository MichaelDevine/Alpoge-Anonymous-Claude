module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
public import Proofs.PolynomialRings.LogCotangentLinearSubmoduleSumIff
public import Proofs.MatrixLinear.MatrixLinearNs1302ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs876
open Arithmetic2.V.EffectiveForm

section Conj
variable {S : MatrixLinearNs708} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private def artinGaloisDef_256 (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ (D (σ.symm x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, Derivation.map_smul, RingHom.id_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ (D (σ.symm (x * y))) = x * σ (D (σ.symm y)) + y * σ (D (σ.symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

private theorem artin_galois_eq_lem_7784 (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.CoreArithmeticNs62 Ω) (b : Fin S.ω.g) :
    S.artinGaloisDef_1510 (artinGaloisDef_256 σ D) (S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Q) b =
      σ (S.artinGaloisDef_1510 D Q b) :=
  S.G.abelian_heights_eq_lem_336 S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) b (D.restrictScalars S.k)
    ((artinGaloisDef_256 σ D).restrictScalars S.k) (fun t => by
      show σ (D (σ.symm (σ t))) = σ (D t)
      rw [AlgEquiv.symm_apply_apply]) Q

private theorem artin_galois_eq_lem_9202 (D : Derivation S.E Ω Ω) (A B : S.G.CoreArithmeticNs62 Ω) :
    S.artinGaloisDef_1510 D (A + B) = S.artinGaloisDef_1510 D A + S.artinGaloisDef_1510 D B := by
  funext a
  simp [MatrixLinearNs708.artinGaloisDef_1510, map_add]

end Conj

open ArtinGaloisNs1502 in
theorem artin_galois_exists_lem_266 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) {S : MatrixLinearNs708} {g : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.PolynomialRingsNs1212 g P o ξ T) (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.PolynomialRingsNs1844 (G g) θ P o ξ C) :
    ∃ (a : ℕ) (w : Fin a → Ω), AlgebraicIndependent ℚ w ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.CoreArithmeticNs62 S.E),
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i) ∧
      ∀ (m : ℕ) (x : C), g ≤ m → AlgOfSize m (fun t : T => ξ t) (algebraMap C Ω x) →
        AlgOfSize (G^[40] m) w (algebraMap C Ω x) := by
  classical
  obtain ⟨hch, h_eq_hyp_4096, -, log_height_finrank_log_le_lem_8⟩ := hP
  obtain ⟨_, h_step_hyp_12456, -⟩ := id hS
  have hr : S.r + 1 ≤ g := h_step_hyp_12456.2.2.2.1
  have hL : PolynomialRingsNs10.CoreArithmeticNs134 G := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have h_step_hyp_5246 : IsTranscendenceBasis ℚ (fun t : T => ξ t) := artin_galois_prop_lem_856 hbasis
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := h_step_hyp_5246.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.artin_galois_le_lem_3310 1 g).trans (hG.core_arithmetic_le_lem_2330 hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.core_arithmetic_le_lem_262 k g
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have h_mem_hyp_4090 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_mem_hyp_1318 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.witt_subspace_le_lem_236 g; omega
  obtain ⟨b, hb⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (K := Ω) hbasis
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ AlgOfSize (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine artin_galois_mem_of_card_lem_6 hL hy₁ (g := G g) (mvpoly_poly_ideal_exists_lem_42 1 le_rfl (by omega)) K0 (fun s => h_mem_hyp_1318 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (h_mem_hyp_1318 l) ((log_height_finrank_log_le_lem_8 l).mono (hG.core_arithmetic_le_lem_36 g).le)
    show b t (ξ s) ∈ K0 ∧ AlgOfSize (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, polynomial_rings_prop_lem_668 _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, polynomial_rings_prop_lem_668 _ hg3 (mul_zero 0)⟩
  let polynomial_rings_eq_lem_2610 := ArtinGaloisLinearNs.artinGaloisDef_1012 (E := S.E) S.ω o ξ
  have h_step_hyp_54974 : ∀ D, S.artinGaloisDef_1510 D P = polynomial_rings_eq_lem_2610 D := polynomial_rings_eq_lem_1002 S h_eq_hyp_4096 hch
  have hV₁ : ∀ (t : T) a, S.artinGaloisDef_1510 (b t) P a ∈ K0 ∧
      AlgOfSize (G^[2] (G (G g))) (fun t : T => ξ t) (S.artinGaloisDef_1510 (b t) P a) := by
    intro t a
    have h := artin_galois_prop_lem_1474 hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 h_mem_hyp_4090 o ξ
      (fun l => ⟨h_mem_hyp_1318 l, (log_height_finrank_log_le_lem_8 l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [h_step_hyp_54974]
    exact h
  have h_step_hyp_60088 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D =>
    sum_eq_lem_350 hbasis (fun t => b t) hb D
  have hrange : LinearMap.range polynomial_rings_eq_lem_2610 = Submodule.span Ω (Set.range fun (t : T) a => S.artinGaloisDef_1510 (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [h_step_hyp_60088 D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_step_hyp_54974]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [h_step_hyp_54974]⟩
  obtain ⟨q, e, h_step_hyp_18852, he, hδ, mvpoly_poly_submodule_exists_lem_6⟩ := MatrixLinearNs1930.submodule_exists_lem_8 (LinearMap.range polynomial_rings_eq_lem_2610)
  obtain ⟨-, hY⟩ := matrix_linear_prop_of_submodule_card_lem_4 hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.artinGaloisDef_1510 (b t) P a) (mvpoly_poly_ideal_exists_lem_42 4 (by norm_num) (by omega)) hV₁ e h_step_hyp_18852
    (fun s => by rw [← hrange]; exact he s) hδ (fun v core_arithmetic_eq_lem_15176 => mvpoly_poly_submodule_exists_lem_6 v (by rw [hrange]; exact core_arithmetic_eq_lem_15176))
  obtain ⟨A, T', -, hcard, hB, halg⟩ :=
    card_exists_lem_58 (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T h_step_hyp_5246
  let a := A.card
  let w : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen w = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range w) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have h_lin_indep_hyp_34 : AlgebraicIndependent ℚ w :=
    hB.1.comp (Sum.inl ∘ A.equivFin.symm) (Sum.inl_injective.comp A.equivFin.symm.injective)
  have ha : a ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    omega
  have h_step_hyp_4280 : ∀ s a', IsAlgebraic (gen w) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have h_step_hyp_46470 : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ s a', D (e s a') = 0 := fun D hD s a' =>
    MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (S := Set.range w) (by rintro _ ⟨i, rfl⟩; exact hD i)
      (h_step_hyp_4280 s a')
  have h_step_hyp_53000 : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ x : C, D (algebraMap C Ω x) = 0 := by
    intro D hD x
    have hE : ∀ c : S.E, D (algebraMap S.E Ω c) = 0 := fun c => MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 D
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
    obtain ⟨D', hD'⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := ℚ) (C := S.E) (K := Ω) D hE
    have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := by
      intro i
      rw [← hD']
      refine (Γ.stationary D').1 ((polynomial_rings_prop_lem_758 S h_eq_hyp_4096 hch e h_step_hyp_18852 he hδ mvpoly_poly_submodule_exists_lem_6 D').2 fun s a' => ?_) i
      rw [hD']
      exact h_step_hyp_46470 D hD s a'
    exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) ((Γ.closure _).1 ⟨x, rfl⟩)
  have h_step_hyp_52858 : ∀ x : C, IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) (algebraMap C Ω x) := by
    intro x
    have h : IsAlgebraic (gen w) (algebraMap C Ω x) := by
      refine MatrixLinearNs1930.matrix_linear_prop_lem_2136 fun D => ?_
      have h_mem_hyp_2902 : ∀ i, D.restrictScalars ℚ (w i) = 0 := fun i =>
        D.map_algebraMap (⟨w i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen w)
      exact h_step_hyp_53000 (D.restrictScalars ℚ) h_mem_hyp_2902 x
    rwa [gen, IntermediateField.isAlgebraic_adjoin_iff] at h
  have hinv : ∀ (τ : Ω ≃ₐ[S.E] Ω) (s₀ : S.G.CoreArithmeticNs62 S.E),
      S.G.map S.homogeneous ((τ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s₀ →
        ∀ s a', τ (e s a') = e s a' := by
    intro τ s₀ hτ
    have hmem : ∀ v ∈ LinearMap.range polynomial_rings_eq_lem_2610, (fun a' => τ (v a')) ∈ LinearMap.range polynomial_rings_eq_lem_2610 := by
      rintro _ ⟨D, rfl⟩
      refine ⟨artinGaloisDef_256 τ D, funext fun a' => ?_⟩
      rw [← h_step_hyp_54974 (artinGaloisDef_256 τ D), ← h_step_hyp_54974 D]
      have h1 := artin_galois_eq_lem_7784 τ D P a'
      rw [hτ, artin_galois_eq_lem_9202, MatrixLinearNs708.MatrixLinearNs1302.submodule_iff_lem_166, add_zero] at h1
      exact h1
    intro s a'
    have h_step_hyp_5854 : ∀ s', τ (e s (h_step_hyp_18852 s')) = if s = s' then 1 else 0 := by
      intro s'
      rw [hδ]
      split_ifs <;> simp
    rw [congrFun (mvpoly_poly_submodule_exists_lem_6 _ (hmem _ (he s))) a']
    simp [Finset.sum_apply, h_step_hyp_5854, ite_apply]
  have hsize : ∀ s a' m, g ≤ m → AlgOfSize (G^[8] m) (fun t : T => ξ t) (e s a') := by
    intro s a' m hgm
    have h7 : G^[3] (G^[2] (G (G g))) = G^[7] g := rfl
    exact ((hY s a').2).mono (by rw [h7]; exact hG.core_arithmetic_le_lem_2330 (by norm_num) hgm)
  refine ⟨a, w, h_lin_indep_hyp_34, fun τ s₀ hτ i => hinv τ s₀ hτ _ _, fun m x hgm hx => ?_⟩
  have h_eq_hyp_6716 := hG.artin_galois_le_lem_3310 8 m
  have hD := (hL.2.2.1 : PolynomialRingsNs10.WittSubspaceStruct6 G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[8] m)
    (Option (Fin a)) (fun o => o.elim (algebraMap C Ω x) w) ⟨by
      show Fintype.card T ≤ G^[8] m
      omega, by
      rw [Fintype.card_option, Fintype.card_fin]
      omega, by
      rintro (_ | i)
      · exact hx.mono (hG.core_arithmetic_le_lem_262 8 m)
      · exact hsize _ _ m hgm⟩
    fun h => ((h_lin_indep_hyp_34.option_iff_transcendental _).1 h) (h_step_hyp_52858 x)
  have h_step_hyp_61454 : G (G^[8] m) ≤ G^[40] m := by
    rw [← Function.iterate_succ_apply' G 8 m]
    exact hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  exact AlgOfSize.mono h_step_hyp_61454 hD

end Corollaries.LogCotangent.PolynomialRingsNs876
