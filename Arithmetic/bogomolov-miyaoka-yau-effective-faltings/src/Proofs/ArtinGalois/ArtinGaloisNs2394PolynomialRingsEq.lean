module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyEqPart2
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.PolynomialRings.ArtinGaloisNs1152MvpolyPolySupp
public import Proofs.PolynomialRings.PolynomialRingsNs1982MatrixLinearEq
public import Proofs.PolynomialRings.PolynomialRingsNs1982PolynomialRingsEqPart2
public import Proofs.PolynomialRings.PolynomialRingsNs1982PolynomialRingsNe
public import Proofs.ArtinGalois.PolynomialRingsNs1982SumMem2000
public import Proofs.ArtinGalois.PolynomialRingsNs1982FinrankProdExists
public import Proofs.AbelianHeights.PolynomialRingsNs1982WittSubspaceEq
public import Proofs.PolynomialRings.ArtinGaloisNs2394MvpolyPolyExists
public import Proofs.PolynomialRings.ArtinGaloisNs2394ArtinGalois1890
public import Proofs.CoreArithmetic.ArtinGaloisNs2394MatrixLinearLe
public import Proofs.ArtinGalois.ArtinGaloisNs2394Specialise
public import Proofs.ArtinGalois.ArtinGaloisNs2394ArtinGalois2228
public import Proofs.CoreArithmetic.ArtinGaloisNs2394CoreArithmetic1940
public import Proofs.ArtinGalois.ArtinGaloisNs2394ArtinGaloisMem
public import Proofs.ArtinGalois.ArtinGaloisNs2394ArtinGalois2116
public import Proofs.PolynomialRings.ArtinGaloisNs2394PolynomialRingsMvpoly
public import Proofs.ArtinGalois.ArtinGaloisNs2394MatrixLinearIff
public import Proofs.ArtinGalois.ArtinGaloisNs2394PolyNatDeg

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1982
theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (w : ι → A)
    (q : MvPolynomial ι ℤ) : f (aeval w q) = aeval (f ∘ w) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem artin_galois_prop_of_mvpoly_poly_lem_342 {G : ℕ → ℕ} (hG : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, AlgOfSize g E.y (w l)) (q : MvPolynomial ι ℤ) (hq : Bounded2 g q) : AlgOfSize (G g) E.y (aeval w q) :=
  (hG E g ι).1 w _ hw ⟨q, 1, hq, PolynomialRingsNs10.ArtinGaloisNs1152.mvpoly_poly_eq_lem_34.mono (Nat.zero_le g), by simp, by simp⟩

theorem artin_galois_eq_lem_8794 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) : PolynomialRingsNs808 E t fun i => φ ⟨t i, ht i⟩ := by
  intro q hq
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

theorem artin_galois_prop_lem_2062 {K τ : Type} [CommRing K] {g : ℕ} (y : τ → K) {c : K}
    (h : Exceptional g fun _ : Unit => c) : AlgOfSize g y c := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨rename (fun _ => none) H, fun h1 => h0 (rename_injective _ (fun _ _ _ => rfl) (by rw [h1, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem artin_galois_le_lem_3018 {y f r1 c1 s S₁ f₁ c2 D₁ matrix_linear_eq_lem_12938 L combinatoricsGraphDef_634 : ℝ} (hy : y ≤ f * (r1 * (c1 * (1 + s)))) (core_arithmetic_eq_zero_lem_46 : 0 ≤ f)
    (hf : f ≤ combinatoricsGraphDef_634) (hr1 : 0 ≤ r1) (hc1 : 0 ≤ c1) (hs0 : 0 ≤ s) (hs : s * f₁ ≤ S₁) (hf₁ : 1 ≤ f₁)
    (hS₁ : S₁ ≤ c2 * (1 + D₁)) (norm_le_lem_26 : 0 ≤ c2) (h_le_hyp_11480 : D₁ ≤ matrix_linear_eq_lem_12938 * L) (hL : 1 ≤ L) :
    y ≤ combinatoricsGraphDef_634 * (r1 * (c1 * (1 + c2 * (1 + matrix_linear_eq_lem_12938)))) * L := by
  have h1 : s ≤ c2 * (1 + matrix_linear_eq_lem_12938) * L := by
    have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : s ≤ s * f₁ := le_mul_of_one_le_right hs0 hf₁
    have h2 : c2 * (1 + D₁) ≤ c2 * (1 + matrix_linear_eq_lem_12938 * L) := mul_le_mul_of_nonneg_left (by linarith) norm_le_lem_26
    have h3 : c2 * (1 + matrix_linear_eq_lem_12938 * L) ≤ c2 * (1 + matrix_linear_eq_lem_12938) * L := by nlinarith
    linarith
  have h4 : 1 + s ≤ (1 + c2 * (1 + matrix_linear_eq_lem_12938)) * L := by nlinarith
  have h5 : f * (r1 * (c1 * (1 + s))) ≤ combinatoricsGraphDef_634 * (r1 * (c1 * ((1 + c2 * (1 + matrix_linear_eq_lem_12938)) * L))) := by
    have core_arithmetic_eq_lem_23628 : 0 ≤ r1 * (c1 * (1 + s)) := by positivity
    calc f * (r1 * (c1 * (1 + s))) ≤ combinatoricsGraphDef_634 * (r1 * (c1 * (1 + s))) := mul_le_mul_of_nonneg_right hf core_arithmetic_eq_lem_23628
      _ ≤ combinatoricsGraphDef_634 * (r1 * (c1 * ((1 + c2 * (1 + matrix_linear_eq_lem_12938)) * L))) := by
        have h_eq_hyp_1426 : 0 ≤ combinatoricsGraphDef_634 := core_arithmetic_eq_zero_lem_46.trans hf
        gcongr
  calc y ≤ _ := hy.trans h5
    _ = combinatoricsGraphDef_634 * (r1 * (c1 * (1 + c2 * (1 + matrix_linear_eq_lem_12938)))) * L := by ring

set_option maxHeartbeats 1000000 in
theorem core_arithmetic_mem_lem_1072 {G G' G'' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (hJ' : CoreArithmeticNs78 1 G' G'') (hT : PolynomialRingsNs54 G)
    (h_eq_hyp_9156 : PolynomialRingsNs788 G G') (h_step_hyp_45194 : PolynomialRingsNs1036 G) (val_fld_1746 : PolynomialRingsNs394 G) (hFE : IsPolynomialRingsEqPred460 G)
    (h_step_hyp_16080 : IsFinrankExistsPred172 G) (h_le_hyp_5934 : IsPolynomialRingsExistsPred202 G) (h_eq_hyp_5894 : IsPolynomialRingsEqPred1072 G) (h_step_hyp_36386 : IsPolynomialRingsLePred200 G)
    (h_step_hyp_146 : IsDiscrFinrankLogExistsPred2 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k} (hS : S.PolynomialRingsNs1340 g θ) (hΛ : ∀ b, S.ω.Λ b = ∅)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.IsMvpolyPolyEqZeroPred o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous2 σ)
    (h_ne_zero_hyp_1246 : ∀ i, Sized2 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (P : S.G.CoreArithmeticNs62 S.E) (n : ℕ) (z : Fin (S.r + 1) → F)
    (h_step_hyp_23300 : P.ArtinGaloisNs2186 σ) (hn : n ≠ 0) (hz : (n • P).ConvexMeasureNs74 fun l => algebraMap F S.E (z l)) :
    ∃ (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) (Q : S.G.CoreArithmeticNs62 S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.IsMvpolyPolyPropPred158 (G'' (g + finrank ℚ F)) H ∧ Q.ConvexMeasureNs74 (fun l => (y l : S.E)) ∧
        P - Q ∈ H ∧ (∀ b ∈ H, (Q + b).ArtinGaloisNs2186 σ) ∧ finrank F F' ≤ G'' (g + finrank ℚ F) ∧
        logHeight y ≤ G'' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  obtain ⟨hlt, -, -, h_step_hyp_28920, hsum, -⟩ := core_arithmetic_eq_lem_4820 G hG
  set d := finrank ℚ F with h_step_hyp_16406
  obtain ⟨o, x, hx, hPx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous P
  have h_step_hyp_43982 : ∀ i, aeval x (σ i) = 0 := (hPx.ideal_iff_lem_104 hσ).1 h_step_hyp_23300
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_le_hyp_12364, hξ, h_eq_hyp_7686, hbasis, h_step_hyp_21436, hspec, h_eq_hyp_1274⟩ :=
    IdealPrimeStruct24 hG h_eq_hyp_9156 S hS h_ne_zero_hyp_1246 hx h_step_hyp_43982 (Nat.le_add_right g d)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨ArtinGaloisNs444, h_step_hyp_48220⟩ : ∃ ArtinGaloisNs444 : S.G.CoreArithmeticNs62 Ω, ArtinGaloisNs444.ConvexMeasureNs74 ξ :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.PolynomialRingsNs1212 m ArtinGaloisNs444 o ξ T := ⟨hξ, h_step_hyp_48220, hbasis.1, h_step_hyp_21436⟩
  have h_step_hyp_57186 : S.PolynomialRingsNs1340 m θ := hS.mono ((Nat.le_add_right g d).trans hgm)
  have core_arithmetic_le_of_exp_norm_lem : ∀ i j, i ≤ j → G^[i] m ≤ G^[j] m := fun i j hij => h_step_hyp_28920 i j m m hij le_rfl
  have val_fld_2938 : m ≤ G m := (hlt m).le
  obtain ⟨K₀, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, Z, h_eq_hyp_7248, h_step_hyp_11688, T₀, IsConvexMeasureExistsPred82, h_step_hyp_21332⟩ := h_step_hyp_45194 S m θ h_step_hyp_57186 K o₁ ζ hgen
  have h_log_hyp_526 : S.PolynomialRingsNs20 (G m) θ := ⟨h_step_hyp_57186.mono val_fld_2938, hΛ, K₀, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, Z, h_eq_hyp_7248, h_step_hyp_11688, T₀, IsConvexMeasureExistsPred82, h_step_hyp_21332⟩
  obtain ⟨Ψ⟩ := hFE S m θ h_step_hyp_57186 Ω ArtinGaloisNs444 o ξ T hSP hbasis
  let F₀ : IntermediateField S.k S.E := (IsScalarTower.toAlgHom S.k F S.E).fieldRange
  have : Module.Finite S.k F := Module.Finite.of_restrictScalars_finite ℚ S.k F
  have h_finrank_hyp_20 : finrank S.k F₀ = finrank S.k F := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom S.k F S.E)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional S.k F₀ := Module.finite_of_finrank_pos (by rw [h_finrank_hyp_20]; exact Module.finrank_pos)
  have hF₀ : finrank S.k F₀ ≤ G m := by
    rw [h_finrank_hyp_20]
    have h1 : finrank S.k F ≤ d := by
      rw [h_step_hyp_16406, ← Module.finrank_mul_finrank ℚ S.k F]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact h1.trans ((Nat.le_add_left d g).trans (hgm.trans val_fld_2938))
  obtain ⟨V, R, hV, h_step_hyp_23360, h_step_hyp_14068, h_step_hyp_35234, h_step_hyp_35154⟩ := h_step_hyp_16080 S (G m) θ h_log_hyp_526 Ω ArtinGaloisNs444 o ξ T Ψ F₀ inferInstance hF₀
  have h_le_hyp_4168 : ∀ e, e ≤ G^[50] m → General e ξ T x := fun e he => polynomial_rings_prop_of_mvpoly_poly_lem_750 hspec hbasis.1 fun H hH hW => by
    have h := h_eq_hyp_1274 (rename some H) ((hH.rename _).mono he) (by rw [aeval_rename]; exact hW)
    rwa [aeval_rename] at h
  have hfix : ∀ τ ∈ F₀.fixingSubgroup, S.arithmeticAction τ (n • P) = n • P := by
    intro τ hτ
    have h := artin_galois_eq_lem_1816 S τ hz
    have e : (fun l => τ (algebraMap F S.E (z l))) = fun l => algebraMap F S.E (z l) :=
      funext fun l => (mem_fixingSubgroup_iff _).1 hτ _ ⟨z l, rfl⟩
    rw [e] at h
    exact h.ext hz
  have h_step_hyp_37434 : ∀ τ ∈ F₀.fixingSubgroup, (∀ t ∈ V, τ t = t) → R • (S.arithmeticAction τ P - P) ∈ Ψ.H :=
    h_step_hyp_35154 P x n hPx (h_le_hyp_4168 _ (core_arithmetic_le_of_exp_norm_lem 2 50 (by norm_num))) hn hfix
  have matrix_linear_eq_zero_lem_508 : m ≤ G^[2] m := core_arithmetic_le_of_exp_norm_lem 0 2 (by norm_num)
  obtain ⟨o', val_fld_48, T', h_step_hyp_49978, h_step_hyp_12610, h_step_hyp_52476⟩ := polynomial_rings_exists_lem_394 hT val_fld_1746 hG S
    (hS.mono (((Nat.le_add_right g d).trans hgm).trans matrix_linear_eq_zero_lem_508)) (hSP.mono matrix_linear_eq_zero_lem_508) hbasis h_step_hyp_14068 h_step_hyp_35234
  have hgk : ∀ k, g ≤ G^[k] m := fun k => ((Nat.le_add_right g d).trans hgm).trans (core_arithmetic_le_of_exp_norm_lem 0 k (Nat.zero_le k))
  obtain ⟨C, ⟨Γ⟩⟩ := h_le_hyp_5934 S (G^[4] m) θ (hS.mono (hgk 4)) Ω (R • ArtinGaloisNs444) o' val_fld_48 T' h_step_hyp_49978 h_step_hyp_12610
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨N, nn, h_step_hyp_44458, y, h_abs_le_hyp_192, hy, hint⟩ := h_eq_hyp_5894 S (G^[5] m) θ (hS.mono (hgk 5)) K₀ Z h_eq_hyp_7248 h_step_hyp_11688 T₀
    (IsConvexMeasureExistsPred82.mono (core_arithmetic_le_of_exp_norm_lem 1 5 (by norm_num))) h_step_hyp_21332 Ω C (R • ArtinGaloisNs444) o' val_fld_48 Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o', h_step_hyp_49978.1.1, by rw [h_step_hyp_49978.1.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_exists_hyp_116, h_step_hyp_37152, h_step_hyp_18390⟩ := artin_galois_prop_lem_2076 S C Γ hN nn h_step_hyp_44458 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  obtain ⟨A, φ, h_mem_hyp_3902, h_eq_hyp_5538, hunit, hloc⟩ := mvpoly_poly_exists_of_ideal_prime_lem_4 ξ x hspec
  have h_step_hyp_58958 : ∀ (a : A) (e : ℕ), e ≤ G^[50] m → AlgOfSize e (fun t : T => ξ t) (a : Ω) → (a : Ω) ≠ 0 →
      φ a ≠ 0 := fun a e he hs h0 => polynomial_rings_ne_zero_of_mvpoly_poly_lem_124 (h_le_hyp_4168 e he) hbasis.1 φ hloc a hs h0
  let EB : ArtinGaloisNs758 := ⟨Ω, T, fun t : T => ξ t, (S.artin_galois_iff_lem_510 _).1 hbasis.1⟩
  have h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G := hT.1.1
  have h_eq_zero_hyp_102 : P.ConvexMeasureNs74 fun l => φ ⟨ξ l, h_mem_hyp_3902 l⟩ := by
    convert hPx using 1
    exact funext h_eq_hyp_5538
  obtain ⟨h_mem_hyp_2838, h_step_hyp_45096⟩ := core_arithmetic_prop_lem_1940 S φ hunit h_mem_hyp_3902 h_step_hyp_48220 h_eq_zero_hyp_102 R h_step_hyp_49978.2.1 h_step_hyp_49978.1.2.1 fun a l matrix_linear_ne_zero_lem_686 => by
    have coeff_ne_zero_of_val_lem : val_fld_48 l ≠ 0 := right_ne_zero_of_mul_eq_one matrix_linear_ne_zero_lem_686
    have ha : (a : Ω) = (val_fld_48 l)⁻¹ := eq_inv_of_mul_eq_one_left matrix_linear_ne_zero_lem_686
    refine h_step_hyp_58958 a (G^[4] m) (core_arithmetic_le_of_exp_norm_lem 4 50 (by norm_num)) ?_ (by rw [ha]; exact inv_ne_zero coeff_ne_zero_of_val_lem)
    rw [ha]
    exact ((h_mem_hyp_2498 EB _ _ _ (h_step_hyp_52476 l) (h_step_hyp_52476 l)).2.2.2.1 : AlgOfSize (G (G^[3] m)) EB.y _)
  have hsucc : ∀ k, G (G^[k] m) = G^[k + 1] m := fun k => (Function.iterate_succ_apply' G k m).symm
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, h_step_hyp_17138, -⟩ := hS
    exact h_step_hyp_17138.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  let v' : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => val_fld_48 t
  let EB' : ArtinGaloisNs758 := ⟨Ω, Fin Γ.a ⊕ Γ.T, v', Γ.basis.1⟩
  let W' : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) val_fld_48
  have h_le_hyp_344 : G (G^[4] m) ≤ G^[6] m := (hsucc 4).le.trans (core_arithmetic_le_of_exp_norm_lem 5 6 (by norm_num))
  have h_step_hyp_23616 : EB'.ConvexMeasureNs1988 (G^[6] m) W' := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · have hT' : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
      have := Γ.card
      change Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ _
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      have := core_arithmetic_le_of_exp_norm_lem 1 6 (by norm_num)
      change S.r + 1 + 1 ≤ G^[6] m
      have : G^[1] m = G m := rfl
      omega
    · rcases i with _ | l
      · exact S.polynomial_rings_prop_lem_1626 (hS.mono (hgk 6)) _
      · exact (Γ.size l).mono h_le_hyp_344
  have hquot : ∀ j l, QuotOfSize (G^[7] m) W' (algebraMap C Ω (y j l)) := fun j l =>
    (hT.1.2.2.2.2.1 EB' (G^[6] m) _ W' _ h_step_hyp_23616 ((artin_galois_eq_lem_8608 _ ((hy j).2.2.2.1 l).1).mono (hsucc 5).le)
      ((hy j).2.2.2.1 l).2) |>.mono (hsucc 6).le
  choose matrix_linear_prop_lem_860 artin_galois_exists_lem_488 hqa hqb h_ne_zero_hyp_142 h_step_hyp_33384 using hquot
  let x' : Fin (S.r + 1) → S.E := fun l => φ ⟨val_fld_48 l, h_mem_hyp_2838 l⟩
  let CoreArithmeticNs2938 : Option (Fin (S.r + 1)) → A := fun i => i.elim (algebraMap S.E A (algebraMap S.k S.E θ)) fun l => ⟨val_fld_48 l, h_mem_hyp_2838 l⟩
  let h_step_hyp_13760 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x'
  have h_step_hyp_45492 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, ((aeval CoreArithmeticNs2938 q : A) : Ω) = aeval W' q := fun q => by
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_142 A.val.toRingHom CoreArithmeticNs2938 q
    have e : A.val.toRingHom ∘ CoreArithmeticNs2938 = W' := funext fun i => by
      rcases i with _ | l
      · exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
      · rfl
    rw [e] at h
    exact h
  have h_step_hyp_12450 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, φ (aeval CoreArithmeticNs2938 q) = aeval h_step_hyp_13760 q := fun q => by
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_142 φ.toRingHom CoreArithmeticNs2938 q
    have e : φ.toRingHom ∘ CoreArithmeticNs2938 = h_step_hyp_13760 := funext fun i => by
      rcases i with _ | l
      · exact φ.commutes _
      · rfl
    rw [e] at h
    exact h
  have h_step_hyp_20282 : ∀ l, AlgOfSize (G^[7] m) EB.y (W' l) := fun l => by
    rcases l with _ | l
    · exact S.polynomial_rings_prop_lem_1626 (hS.mono (hgk 7)) _
    · exact (h_step_hyp_52476 l).mono (core_arithmetic_le_of_exp_norm_lem 3 7 (by norm_num))
  have h_eventually_hyp_206 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[7] m) q → aeval W' q ≠ 0 →
      φ (aeval CoreArithmeticNs2938 q) ≠ 0 := fun q hq h0 =>
    h_step_hyp_58958 _ (G^[8] m) (core_arithmetic_le_of_exp_norm_lem 8 50 (by norm_num))
      (by rw [h_step_hyp_45492, ← hsucc 7]; exact artin_galois_prop_of_mvpoly_poly_lem_342 hT.1.2.1 EB W' h_step_hyp_20282 q hq) (by rw [h_step_hyp_45492]; exact h0)
  have hyA : ∀ j l, algebraMap C Ω (y j l) ∈ A := fun j l => by
    obtain ⟨u, hu⟩ := hunit _ (h_eventually_hyp_206 _ (hqb j l) (h_ne_zero_hyp_142 j l))
    have hu' : ((u : A) : Ω) = aeval W' (artin_galois_exists_lem_488 j l) := by rw [hu, h_step_hyp_45492]
    have e : algebraMap C Ω (y j l) = ((aeval CoreArithmeticNs2938 (matrix_linear_prop_lem_860 j l) * ↑u⁻¹ : A) : Ω) := by
      rw [Subalgebra.coe_mul, h_step_hyp_45492, ← h_step_hyp_33384 j l, ← hu', mul_comm, ← mul_assoc]
      rw [show (((u⁻¹ : Aˣ) : A) : Ω) * ((u : A) : Ω) = 1 by rw [← Subalgebra.coe_mul, Units.inv_mul]; rfl, one_mul]
    rw [e]
    exact SetLike.coe_mem _
  let t : Fin N → Fin (S.r + 1) → S.E := fun j l => φ ⟨_, hyA j l⟩
  have ht : ∀ j l, t j l = aeval h_step_hyp_13760 (matrix_linear_prop_lem_860 j l) / aeval h_step_hyp_13760 (artin_galois_exists_lem_488 j l) := fun j l => by
    have hb := h_eventually_hyp_206 _ (hqb j l) (h_ne_zero_hyp_142 j l)
    rw [h_step_hyp_12450] at hb
    rw [eq_div_iff hb, ← h_step_hyp_12450, ← h_step_hyp_12450, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, h_step_hyp_45492, h_step_hyp_45492, mul_comm]
    exact h_step_hyp_33384 j l
  let h_step_hyp_10150 : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  let V₁ : Finset S.E := V ∪ h_step_hyp_10150
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, h_step_hyp_17138, -⟩ := hS
    exact h_step_hyp_17138.2.2.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  have hV₁ : PolynomialRingsNs2214 (G^[7] m) V₁ := by
    have val_fld_4140 : PolynomialRingsNs2214 (G^[6] m) h_step_hyp_10150 := by
      refine ⟨?_, fun c hc => ?_⟩
      · have hp : Γ.p ≤ G^[5] m := by have := Γ.card; rw [← hsucc 4]; omega
        have h_eq_hyp_1984 : S.ω.g ≤ G^[5] m := hg1.trans (core_arithmetic_le_of_exp_norm_lem 0 5 (by norm_num))
        calc h_step_hyp_10150.card ≤ Fintype.card (Fin Γ.p × Fin S.ω.g) := Finset.card_image_le.trans (by simp)
          _ = Γ.p * S.ω.g := by simp
          _ ≤ G^[6] m := (hsum 5 m _ _ hp h_eq_hyp_1984).2.1
      · obtain ⟨ib, -, rfl⟩ := Finset.mem_image.1 hc
        exact (Γ.prop_fld_114 ib.1 ib.2).1.mono h_le_hyp_344
    have h_step_hyp_42836 : PolynomialRingsNs2214 (G^[6] m) V := hV.mono (core_arithmetic_le_of_exp_norm_lem 2 6 (by norm_num))
    exact (h_step_hyp_42836.convex_measure_prop_of_measurable_lem val_fld_4140).mono (hsum 6 m _ _ le_rfl le_rfl).1
  obtain ⟨h_step_hyp_42808, h_nat_deg_hyp_24, h_step_hyp_20174⟩ := h_step_hyp_146 (G^[7] m) F S.E V₁ hV₁
  set F₁ : IntermediateField F S.E := IntermediateField.adjoin F (V₁ : Set S.E) with h_step_hyp_36682
  have hH : Ψ.H ≤ S.artinGaloisDef_1462 (R • ArtinGaloisNs444) := matrix_linear_le_lem_2450 S Ψ.le Ψ.schemes_curves_exists_lem_46 h_step_hyp_14068
  have h_step_hyp_49888 : x' o' = 1 := by
    change φ ⟨val_fld_48 o', h_mem_hyp_2838 o'⟩ = 1
    rw [show (⟨val_fld_48 o', h_mem_hyp_2838 o'⟩ : A) = 1 from Subtype.ext h_step_hyp_49978.1.2.1, map_one]
  have h_step_hyp_24292 : PolynomialRingsNs808 S.E val_fld_48 x' := artin_galois_eq_lem_8794 A φ val_fld_48 h_mem_hyp_2838
  have h_mem_hyp_3128 : ∀ j l, t j l ∈ F₁ := fun j l => by
    refine artin_galois_mem_lem_374 F₁ fun τ hτ => ?_
    let h_step_hyp_42846 : S.E ≃ₐ[S.k] S.E := τ.restrictScalars S.k
    have h_step_hyp_30222 : h_step_hyp_42846 ∈ F₀.fixingSubgroup := (mem_fixingSubgroup_iff _).2 fun c hc => by
      obtain ⟨f, rfl⟩ := hc
      exact τ.commutes f
    have hs := h_step_hyp_37434 h_step_hyp_42846 h_step_hyp_30222 fun c hc => hτ c (IntermediateField.subset_adjoin F _ (Finset.mem_union_left _ hc))
    have hact : S.arithmeticAction h_step_hyp_42846 (R • P) = R • P + R • (S.arithmeticAction h_step_hyp_42846 P - P) := by
      rw [map_nsmul, smul_sub]
      abel
    have h_step_hyp_26576 : (R • P + R • (S.arithmeticAction h_step_hyp_42846 P - P)).ConvexMeasureNs74 fun l => τ (x' l) := by
      rw [← hact]
      exact artin_galois_eq_lem_1816 S h_step_hyp_42846 h_step_hyp_45096
    have h_step_hyp_10252 : τ (algebraMap S.k S.E θ) = algebraMap S.k S.E θ := h_step_hyp_42846.commutes θ
    have h_ne_zero_hyp_1444 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) q =
          τ (aeval h_step_hyp_13760 q) := fun q => by
      have h := polynomial_rings_eq_of_mvpoly_poly_lem_142 (τ : S.E →+* S.E) h_step_hyp_13760 q
      have e : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) =
          (τ : S.E →+* S.E) ∘ h_step_hyp_13760 := funext fun i => by
        rcases i with _ | l
        · exact h_step_hyp_10252.symm
        · rfl
      rw [show τ (aeval h_step_hyp_13760 q) = (τ : S.E →+* S.E) (aeval h_step_hyp_13760 q) from rfl, h, e]
    have hbx : aeval h_step_hyp_13760 (artin_galois_exists_lem_488 j l) ≠ 0 := by rw [← h_step_hyp_12450]; exact h_eventually_hyp_206 _ (hqb j l) (h_ne_zero_hyp_142 j l)
    have key := core_arithmetic_eq_lem_18122 S C Γ hH Ψ.schemes_curves_exists_lem_46 (y j l).2 (by rw [mul_comm]; exact h_step_hyp_33384 j l) h_step_hyp_45096 h_step_hyp_24292
      hs h_step_hyp_26576 (by rw [h_step_hyp_49888, map_one]) hbx (by rw [h_ne_zero_hyp_1444]; exact (map_ne_zero _).2 hbx)
    rw [h_ne_zero_hyp_1444, h_ne_zero_hyp_1444] at key
    rw [ht, map_div₀, ← key]
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  have h_le_hyp_12468 : Γ.a + N + Γ.p ≤ G^[7] m := by
    have h1 : Γ.a + Γ.p ≤ G^[6] m := by have := Γ.card; have := h_le_hyp_344; omega
    have h2 : N ≤ G^[6] m := h_abs_le_hyp_192.trans (hsucc 5).le
    have : Γ.a + Γ.p + N ≤ G^[7] m := (hsum 6 m _ _ h1 h2).1
    omega
  have h_le_hyp_11184 : G (G^[5] m) ≤ G^[7] m := (hsucc 5).le.trans (core_arithmetic_le_of_exp_norm_lem 6 7 (by norm_num))
  obtain ⟨hh, h_step_hyp_32836, h_log_height_hyp_20, h_step_hyp_9692⟩ := h_step_hyp_36386 S (G^[7] m) θ (hS.mono (hgk 7)) C Γ.a N Γ.p Γ.u nn h_step_hyp_44458
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_le_hyp_12468 hu (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h_le_hyp_11184)
    (fun i => (Γ.prop_fld_114 i.1 i.2).1.mono (h_le_hyp_344.trans (core_arithmetic_le_of_exp_norm_lem 6 7 (by norm_num))))
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h_le_hyp_11184, (hy j).2.2.1, fun D i => h_exists_hyp_116 j D i⟩) h_step_hyp_37152
  have h_step_hyp_62790 : ∀ j l, AlgOfSize (G^[8] m) EB.y (algebraMap C Ω (y j l)) := fun j l => by
    rw [← hsucc 7]
    exact (hT.1.2.1 EB (G^[7] m) _).1 W' _ h_step_hyp_20282 ⟨matrix_linear_prop_lem_860 j l, artin_galois_exists_lem_488 j l, hqa j l, hqb j l, h_ne_zero_hyp_142 j l, h_step_hyp_33384 j l⟩
  have h_mem_hyp_3086 : algebraMap S.k S.E θ ∈ F₁ := by
    rw [IsScalarTower.algebraMap_apply S.k F S.E]
    exact F₁.algebraMap_mem _
  have h_mem_hyp_1304 : ∀ i b, Γ.lam i b ∈ F₁ := fun i b =>
    IntermediateField.subset_adjoin F _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, b), Finset.mem_univ _, rfl⟩))
  let x₁ : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F₁ := fun i =>
    i.elim ⟨_, h_mem_hyp_3086⟩ (Sum.elim (fun ib => ⟨_, h_mem_hyp_1304 ib.1 ib.2⟩) fun matrix_det_prod_ne_zero_lem => ⟨_, h_mem_hyp_3128 matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2⟩)
  let CoreArithmeticNs2090 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C := fun i =>
    i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  have h_step_hyp_52836 : ∀ i, algebraMap C Ω (CoreArithmeticNs2090 i) ∈ A := fun i => by
    rcases i with _ | (ib | matrix_det_prod_ne_zero_lem)
    · change algebraMap C Ω (algebraMap S.k C θ) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact A.algebraMap_mem _
    · change algebraMap C Ω (algebraMap S.E C _) ∈ A
      rw [← IsScalarTower.algebraMap_apply]
      exact A.algebraMap_mem _
    · exact hyA matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2
  have h_step_hyp_3638 : ∀ i, φ ⟨_, h_step_hyp_52836 i⟩ = algebraMap F₁ S.E (x₁ i) := fun i => by
    rcases i with _ | (ib | matrix_det_prod_ne_zero_lem)
    · have e : (⟨_, h_step_hyp_52836 none⟩ : A) = algebraMap S.E A (algebraMap S.k S.E θ) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.k C θ) = _
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
        rfl)
      rw [e, φ.commutes]
      rfl
    · have e : (⟨_, h_step_hyp_52836 (some (.inl ib))⟩ : A) = algebraMap S.E A (Γ.lam ib.1 ib.2) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.E C _) = _
        rw [← IsScalarTower.algebraMap_apply]
        rfl)
      rw [e, φ.commutes]
      rfl
    · rfl
  have h_step_hyp_34746 : Specialises CoreArithmeticNs2090 x₁ := by
    intro f hf
    refine artin_galois_prop_of_inj_lem_4 A φ (fun i => algebraMap C Ω (CoreArithmeticNs2090 i)) h_step_hyp_52836 x₁ h_step_hyp_3638 f ?_
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap C Ω) CoreArithmeticNs2090 f
    rw [hf, map_zero] at h
    exact h.symm
  have h_step_hyp_19176 : ∀ i, AlgOfSize (G^[8] m) EB.y (algebraMap C Ω (CoreArithmeticNs2090 i)) := fun i => by
    rcases i with _ | (ib | matrix_det_prod_ne_zero_lem)
    · change AlgOfSize _ _ (algebraMap C Ω (algebraMap S.k C θ))
      rw [← IsScalarTower.algebraMap_apply]
      exact S.polynomial_rings_prop_lem_1626 (hS.mono (hgk 8)) _
    · change AlgOfSize _ _ (algebraMap C Ω (algebraMap S.E C _))
      rw [← IsScalarTower.algebraMap_apply]
      obtain ⟨H, h0, hb, hz⟩ := (Γ.prop_fld_114 ib.1 ib.2).1
      refine artin_galois_prop_lem_2062 _ ⟨H, h0, hb.mono (h_le_hyp_344.trans (core_arithmetic_le_of_exp_norm_lem 6 8 (by norm_num))), ?_⟩
      have h := polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap S.E Ω) (fun _ : Unit => Γ.lam ib.1 ib.2) H
      rw [hz, map_zero] at h
      exact h.symm
    · exact h_step_hyp_62790 matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2
  have h_ne_zero_hyp_204 : aeval x₁ hh ≠ 0 := by
    have h_step_hyp_61992 : aeval (fun i => algebraMap C Ω (CoreArithmeticNs2090 i)) hh ≠ 0 := by
      have h := polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap C Ω) CoreArithmeticNs2090 hh
      change aeval (algebraMap C Ω ∘ CoreArithmeticNs2090) hh ≠ 0
      rw [← h]
      exact (map_ne_zero _).2 h_log_height_hyp_20
    have hmem : aeval (fun i => algebraMap C Ω (CoreArithmeticNs2090 i)) hh ∈ A := by
      have h : aeval (fun i => algebraMap C Ω (CoreArithmeticNs2090 i)) hh = ((aeval (fun i => (⟨_, h_step_hyp_52836 i⟩ : A)) hh : A) : Ω) :=
        (polynomial_rings_eq_of_mvpoly_poly_lem_142 A.val.toRingHom (fun i => (⟨_, h_step_hyp_52836 i⟩ : A)) hh).symm
      rw [h]
      exact SetLike.coe_mem _
    have h1 := h_step_hyp_58958 ⟨_, hmem⟩ (G^[9] m) (core_arithmetic_le_of_exp_norm_lem 9 50 (by norm_num))
      (by rw [← hsucc 8]; exact artin_galois_prop_of_mvpoly_poly_lem_342 hT.1.2.1 EB _ h_step_hyp_19176 hh (h_step_hyp_32836.mono (hsucc 7 ▸ le_rfl))) h_step_hyp_61992
    have e : (⟨_, hmem⟩ : A) = aeval (fun i => (⟨_, h_step_hyp_52836 i⟩ : A)) hh :=
      Subtype.ext (polynomial_rings_eq_of_mvpoly_poly_lem_142 A.val.toRingHom (fun i => (⟨_, h_step_hyp_52836 i⟩ : A)) hh).symm
    rw [e] at h1
    have h2 := polynomial_rings_eq_of_mvpoly_poly_lem_142 φ.toRingHom (fun i => (⟨_, h_step_hyp_52836 i⟩ : A)) hh
    change φ.toRingHom _ ≠ 0 at h1
    have e2 : (φ.toRingHom ∘ fun i => (⟨_, h_step_hyp_52836 i⟩ : A)) = ⇑(algebraMap F₁ S.E) ∘ x₁ := funext h_step_hyp_3638
    rw [h2, e2, ← polynomial_rings_eq_of_mvpoly_poly_lem_142] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  have hbound := h_step_hyp_9692 F₁ x₁ h_step_hyp_34746 h_ne_zero_hyp_204 ∅ fun v _ => ⟨⟨0, hN⟩,
    artin_galois_prop_of_fin_place_lem hΛ v (o := h_step_hyp_44458 ⟨0, hN⟩) (Subtype.ext (by
      change φ ⟨_, hyA _ _⟩ = 1
      rw [show (⟨_, hyA ⟨0, hN⟩ (h_step_hyp_44458 ⟨0, hN⟩)⟩ : A) = 1 from Subtype.ext (by
        change algebraMap C Ω _ = 1
        rw [(hy ⟨0, hN⟩).2.2.1.2.1, map_one]), map_one]))⟩
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  have h_card_le_hyp_260 : T.card + N * (S.r + 1) + 1 ≤ G^[9] m := by
    have val_fld_5822 : T.card ≤ G^[7] m := (by simpa using T.card_le_univ : T.card ≤ S.r + 1).trans
      (hr1.trans (core_arithmetic_le_of_exp_norm_lem 0 7 (by norm_num)))
    have h_le_hyp_9180 : N ≤ G^[6] m := h_abs_le_hyp_192.trans (hsucc 5).le
    have h_eq_hyp_7020 : S.r + 1 ≤ G^[6] m := hr1.trans (core_arithmetic_le_of_exp_norm_lem 0 6 (by norm_num))
    have h7 : N * (S.r + 1) ≤ G^[7] m := (hsum 6 m _ _ h_le_hyp_9180 h_eq_hyp_7020).2.1
    have h_dvd_hyp_98 : T.card + N * (S.r + 1) ≤ G^[8] m := (hsum 7 m _ _ val_fld_5822 h7).1
    have h1 : 1 ≤ G^[8] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (core_arithmetic_le_of_exp_norm_lem 1 8 (by norm_num))
    exact (hsum 8 m _ _ h_dvd_hyp_98 h1).1
  choose PolynomialRingsNs756 h_step_hyp_32460 h_step_hyp_58466 h_step_hyp_27298 using fun l => artin_galois_prop_lem_1112 hT hG S Ψ h_step_hyp_14068 C Γ y h_step_hyp_18390 EB.indep h_card_le_hyp_260
    (fun j l => (h_step_hyp_62790 j l).mono (core_arithmetic_le_of_exp_norm_lem 8 9 (by norm_num))) (fun l => (Ψ.convex_measure_prop_lem_1812.2.2 l).mono (core_arithmetic_le_of_exp_norm_lem 1 9 (by norm_num))) l
  obtain ⟨A', h_le_hyp_2876, φ', h_step_hyp_43758, schemes_curves_eq_lem_3492⟩ := artin_galois_exists_lem_510 (h_le_hyp_4168 (G m) (core_arithmetic_le_of_exp_norm_lem 1 50 (by norm_num))) A φ hunit h_mem_hyp_3902
    h_eq_hyp_5538 EB.indep Ψ.η Ψ.convex_measure_prop_lem_1812.2.2
  let e : Fin (S.r + 1) → S.E := fun l => φ' ⟨Ψ.η l, h_step_hyp_43758 l⟩
  have h_mem_hyp_1086 : ∀ l, ξ l ∈ A' := fun l => h_le_hyp_2876 (h_mem_hyp_3902 l)
  have h_step_hyp_17326 : ∀ l, φ' ⟨ξ l, h_mem_hyp_1086 l⟩ = x l := fun l => (schemes_curves_eq_lem_3492 ⟨ξ l, h_mem_hyp_3902 l⟩).trans (h_eq_hyp_5538 l)
  have h_step_hyp_6444 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval Ψ.η q = 0 → aeval e q = 0 := fun q hq => by
    have h := artin_galois_eq_lem_8794 A' φ' Ψ.η h_step_hyp_43758 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rwa [aeval_map_algebraMap] at h
  have h_ne_hyp_284 : e o = 1 := by
    have h := h_step_hyp_6444 (X o - 1) (by simp [Ψ.convex_measure_prop_lem_1812.1.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.CoreArithmeticNs62 S.E, Q.ConvexMeasureNs74 e :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous (fun i => h_step_hyp_6444 _ (Ψ.convex_measure_prop_lem_1812.1.2.2 i))
      ⟨o, Ψ.convex_measure_prop_lem_1812.1.1, by rw [h_ne_hyp_284]; exact one_ne_zero⟩
  have h_step_hyp_22898 : P.ConvexMeasureNs74 fun l => φ' ⟨ξ l, h_mem_hyp_1086 l⟩ := by
    convert hPx using 1
    exact funext h_step_hyp_17326
  obtain ⟨hPQ, h_step_hyp_342⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_198 S φ' h_step_hyp_48220 Ψ.convex_measure_prop_lem_1812.2.1 h_mem_hyp_1086 h_step_hyp_43758 Ψ.val_fld_3694 Ψ.le hσ ((h_step_hyp_48220.ideal_iff_lem_104 hσ).2 h_eq_hyp_7686) h_step_hyp_22898 hQ
  let artinGaloisDef_74 : Fin N × Fin (S.r + 1) → F₁ := fun q => ⟨t q.1 q.2, h_mem_hyp_3128 q.1 q.2⟩
  let mvpolyPolyDef_1426 : Fin N × Fin (S.r + 1) → A := fun q => ⟨_, hyA q.1 q.2⟩
  have h_step_hyp_20216 : A.val.toRingHom.comp (aeval mvpolyPolyDef_1426).toRingHom =
      (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [mvpolyPolyDef_1426])
  have h_step_hyp_13214 : φ.toRingHom.comp (aeval mvpolyPolyDef_1426).toRingHom = (aeval fun q => (artinGaloisDef_74 q : S.E)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [mvpolyPolyDef_1426, artinGaloisDef_74, t])
  have h_step_hyp_58844 : ∀ l, (PolynomialRingsNs756 l).eval₂ (aeval fun q => (artinGaloisDef_74 q : S.E)).toRingHom (e l) = 0 := fun l => by
    let h_step_hyp_1294 : Fin N × Fin (S.r + 1) → A' := fun q => ⟨_, h_le_hyp_2876 (hyA q.1 q.2)⟩
    have h1 : A'.val.toRingHom.comp (aeval h_step_hyp_1294).toRingHom =
        (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [h_step_hyp_1294])
    have h2 : φ'.toRingHom.comp (aeval h_step_hyp_1294).toRingHom = (aeval fun q => (artinGaloisDef_74 q : S.E)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        exact schemes_curves_eq_lem_3492 ⟨_, hyA q.1 q.2⟩)
    have h0 : (PolynomialRingsNs756 l).eval₂ (aeval h_step_hyp_1294).toRingHom ⟨Ψ.η l, h_step_hyp_43758 l⟩ = 0 := Subtype.ext (by
      have h := Polynomial.hom_eval₂ (PolynomialRingsNs756 l) (aeval h_step_hyp_1294).toRingHom A'.val.toRingHom ⟨Ψ.η l, h_step_hyp_43758 l⟩
      rw [h1] at h
      exact h.trans (h_step_hyp_27298 l))
    have h3 := Polynomial.hom_eval₂ (PolynomialRingsNs756 l) (aeval h_step_hyp_1294).toRingHom φ'.toRingHom ⟨Ψ.η l, h_step_hyp_43758 l⟩
    rw [h0, map_zero, h2] at h3
    exact h3.symm
  have h_step_hyp_22122 : G (G (G^[9] m)) ≤ G^[11] m := by rw [hsucc 9, hsucc 10]
  have h_mem_hyp_4110 : ∀ l, ∃ k, aeval artinGaloisDef_74 ((PolynomialRingsNs756 l).coeff k) ≠ 0 := fun l => by
    obtain ⟨k, hk⟩ := h_step_hyp_58466 l
    refine ⟨k, fun h0 => ?_⟩
    have hc : ((aeval mvpolyPolyDef_1426 ((PolynomialRingsNs756 l).coeff k) : A) : Ω) =
        aeval (fun q => algebraMap C Ω (y q.1 q.2)) ((PolynomialRingsNs756 l).coeff k) := RingHom.congr_fun h_step_hyp_20216 _
    have hw : ∀ q : Fin N × Fin (S.r + 1), AlgOfSize (G^[11] m) EB.y (algebraMap C Ω (y q.1 q.2)) :=
      fun q => (h_step_hyp_62790 q.1 q.2).mono (core_arithmetic_le_of_exp_norm_lem 8 11 (by norm_num))
    have hb : Bounded2 (G^[11] m) ((PolynomialRingsNs756 l).coeff k) := ((h_step_hyp_32460 l).2 k).mono h_step_hyp_22122
    have hsz' := artin_galois_prop_of_mvpoly_poly_lem_342 hT.1.2.1 EB (fun q : Fin N × Fin (S.r + 1) => algebraMap C Ω (y q.1 q.2)) hw _ hb
    have log_height_finrank_log_le_lem_8 : AlgOfSize (G^[12] m) EB.y ((aeval mvpolyPolyDef_1426 ((PolynomialRingsNs756 l).coeff k) : A) : Ω) := by
      rw [hc, ← hsucc 11]
      exact hsz'
    have coeff_ne_zero_of_val_lem := h_step_hyp_58958 _ (G^[12] m) (core_arithmetic_le_of_exp_norm_lem 12 50 (by norm_num)) log_height_finrank_log_le_lem_8 (by rw [hc]; exact hk)
    have core_arithmetic_eq_lem_15176 : φ (aeval mvpolyPolyDef_1426 ((PolynomialRingsNs756 l).coeff k)) = algebraMap F₁ S.E (aeval artinGaloisDef_74 ((PolynomialRingsNs756 l).coeff k)) := by
      have h := RingHom.congr_fun h_step_hyp_13214 ((PolynomialRingsNs756 l).coeff k)
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap F₁ S.E) artinGaloisDef_74]
      exact h
    rw [core_arithmetic_eq_lem_15176, h0, map_zero] at coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem rfl
  obtain ⟨F', h_le_hyp_8294, artinGaloisDef_864, hyv, h_step_hyp_2024, h_step_hyp_26362⟩ := artin_galois_exists_of_mvpoly_poly_lem_40 hT.2.2.2.2.2.2.1 F₁ artinGaloisDef_74 e PolynomialRingsNs756 h_step_hyp_32460 h_mem_hyp_4110 h_step_hyp_58844
  have h_eq_hyp_7032 : Q.ConvexMeasureNs74 fun l => (artinGaloisDef_864 l : S.E) := by
    have h : (fun l => (artinGaloisDef_864 l : S.E)) = e := funext hyv
    rw [h]
    exact hQ
  obtain ⟨hlt', -, -, h_step_hyp_26292, -⟩ := core_arithmetic_eq_lem_4820 G' hJ'.1
  have h_le_hyp_8024 : ∀ b, G' b ≤ G'' b := fun b =>
    (h_step_hyp_26292 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (h_step_hyp_26292 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' (g + d) := fun i hi => ((core_arithmetic_le_of_exp_norm_lem i 50 hi).trans h_le_hyp_12364).trans (h_le_hyp_8024 _)
  have hdm : d ≤ m := (Nat.le_add_left d g).trans hgm
  have h_finrank_le_hyp_90 : finrank F F₁ ≤ G^[8] m := h_nat_deg_hyp_24.trans (hsucc 7).le
  have h_le_hyp_1476 : S.r + 1 ≤ G^[11] m := hr1.trans (core_arithmetic_le_of_exp_norm_lem 0 11 (by norm_num))
  have h_eq_hyp_9244 : G (G (G^[9] m)) ^ (S.r + 1) ≤ G^[12] m :=
    (Nat.pow_le_pow_left h_step_hyp_22122 _).trans (hsum 11 m _ _ le_rfl h_le_hyp_1476).2.2.1
  have h_finrank_le_hyp_92 : finrank F F' ≤ G^[13] m :=
    h_step_hyp_2024.trans ((Nat.mul_le_mul_right _ (h_finrank_le_hyp_90.trans (core_arithmetic_le_of_exp_norm_lem 8 12 (by norm_num)))).trans
      (hsum 12 m _ _ le_rfl h_eq_hyp_9244).2.1)
  have h_le_hyp_5024 : m ≤ G^[7] m := core_arithmetic_le_of_exp_norm_lem 0 7 (by norm_num)
  have h_step_hyp_27134 : G (G^[7] m + d) ≤ G^[9] m := by
    rw [← hsucc 8]
    exact hG.1 ((hsum 7 m _ _ le_rfl (hdm.trans h_le_hyp_5024)).1)
  have h_finrank_hyp_2 : finrank ℚ F₁ = d * finrank F F₁ := (Module.finrank_mul_finrank ℚ F F₁).symm
  have h_finrank_hyp_48 : finrank ℚ F' = d * finrank F F' := (Module.finrank_mul_finrank ℚ F F').symm
  have h_step_hyp_24752 : G (G^[7] m + finrank ℚ F₁) ≤ G^[11] m := by
    rw [← hsucc 10]
    refine hG.1 ?_
    have h_eq_hyp_32 : finrank ℚ F₁ ≤ G^[9] m := by
      rw [h_finrank_hyp_2]
      exact (hsum 8 m _ _ (hdm.trans (core_arithmetic_le_of_exp_norm_lem 0 8 (by norm_num))) h_finrank_le_hyp_90).2.1
    exact (hsum 9 m _ _ (core_arithmetic_le_of_exp_norm_lem 7 9 (by norm_num)) h_eq_hyp_32).1
  have h_eq_hyp_3992 : 1 ≤ G^[9] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (core_arithmetic_le_of_exp_norm_lem 1 9 (by norm_num))
  have h_step_hyp_38042 : G (G (G (G^[9] m))) ≤ G^[12] m := by rw [hsucc 9, hsucc 10, hsucc 11]
  have hK : d * G^[13] m * ((S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
      (1 + G (G^[7] m + finrank ℚ F))))) ≤ G'' (g + d) := by
    have core_arithmetic_eq_lem_3886 : 1 + G (G^[7] m + finrank ℚ F) ≤ G^[10] m := (hsum 9 m _ _ h_eq_hyp_3992 h_step_hyp_27134).1
    have h_ideal_eq_zero_hyp_2 : G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[12] m :=
      (hsum 11 m _ _ h_step_hyp_24752 (core_arithmetic_eq_lem_3886.trans (core_arithmetic_le_of_exp_norm_lem 10 11 (by norm_num)))).2.1
    have h_step_hyp_43398 : 1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[13] m :=
      (hsum 12 m _ _ (h_eq_hyp_3992.trans (core_arithmetic_le_of_exp_norm_lem 9 12 (by norm_num))) h_ideal_eq_zero_hyp_2).1
    have h_step_hyp_25034 : G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F))) ≤
        G^[14] m := (hsum 13 m _ _ (h_step_hyp_38042.trans (core_arithmetic_le_of_exp_norm_lem 12 13 (by norm_num))) h_step_hyp_43398).2.1
    have h_finrank_hyp_30 : (S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
        (1 + G (G^[7] m + finrank ℚ F)))) ≤ G^[15] m :=
      (hsum 14 m _ _ (hr1.trans (core_arithmetic_le_of_exp_norm_lem 0 14 (by norm_num))) h_step_hyp_25034).2.1
    have h_step_hyp_7514 : d * G^[13] m ≤ G^[14] m := (hsum 13 m _ _ (hdm.trans (core_arithmetic_le_of_exp_norm_lem 0 13 (by norm_num))) le_rfl).2.1
    have h_eq_hyp_5182 := (hsum 15 m _ _ (h_step_hyp_7514.trans (core_arithmetic_le_of_exp_norm_lem 14 15 (by norm_num))) h_finrank_hyp_30).2.1
    exact h_eq_hyp_5182.trans (hto 16 (by norm_num))
  have h_eq_hyp_7622 : ∀ {L : Type} [Field L] [NumberField L] (u : L), 0 ≤ AbcStatement.ht u := fun u =>
    div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)
  have hs : (∑ q, AbcStatement.ht (artinGaloisDef_74 q)) * (finrank ℚ F₁ : ℝ) ≤ ∑ i, logHeight₁ (x₁ i) := by
    have h_finrank_ne_zero_hyp : (finrank ℚ F₁ : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁)).ne'
    have e1 : (∑ q, AbcStatement.ht (artinGaloisDef_74 q)) * (finrank ℚ F₁ : ℝ) = ∑ q, logHeight₁ (x₁ (some (.inr q))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      show logHeight₁ (artinGaloisDef_74 q) / (finrank ℚ F₁ : ℝ) * (finrank ℚ F₁ : ℝ) = _
      rw [div_mul_cancel₀ _ h_finrank_ne_zero_hyp]
      rfl
    rw [e1, Fintype.sum_option, Fintype.sum_sum_type]
    have h1 := Height.zero_le_logHeight₁ (x₁ none)
    have h2 : 0 ≤ ∑ a, logHeight₁ (x₁ (some (Sum.inl a))) := Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    linarith
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hchain := artin_galois_le_lem_3018 h_step_hyp_26362 (Nat.cast_nonneg _)
    (show (finrank ℚ F' : ℝ) ≤ (d * G^[13] m : ℕ) by rw [h_finrank_hyp_48]; exact_mod_cast Nat.mul_le_mul_left d h_finrank_le_hyp_92)
    (by positivity) (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ => h_eq_hyp_7622 _) hs
    (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁))) hbound (Nat.cast_nonneg _) h_step_hyp_20174 hL
  obtain ⟨o₂, b₂, T₂, hδ⟩ := Ψ.combinatorics_graph_le_lem_2338
  refine ⟨Ψ.H, Q, F', h_le_hyp_8294, artinGaloisDef_864, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, ArtinGaloisNs444 - Ψ.Q, o₂, b₂,
    T₂, hδ.2.1, hδ.1.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono (hto 1 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← Ψ.val_fld_3694]; rfl⟩, h_eq_hyp_7032, hPQ, h_step_hyp_342, h_finrank_le_hyp_92.trans (hto 13 (by norm_num)), ?_⟩
  refine hchain.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast hK

end Corollaries.LogCotangent.ArtinGaloisNs2394
