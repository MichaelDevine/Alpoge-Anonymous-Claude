import Proofs.ArtinGalois.CombinatoricsGraphNs1064Matrix4
import Proofs.PolynomialRings.ArtinGaloisNs2232PolynomialRingsMvpoly
import Proofs.MatrixLinear.MixedShimuraBoundsMatrixLinearExists
import Proofs.ArtinGalois.MixedShimuraBoundsFinrankSumLe
import Proofs.ArtinGalois.CoreArithmeticNs1482ArtinGaloisLe
import Proofs.MatrixLinear.PolynomialRingsNs1360MatrixEq724
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.CombinatoricsGraphNs1064
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial PureShimuraBounds.K PureShimuraBounds.U.CoreArithmeticNs1482 Set ArtinGaloisNs2232
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 IsCombinatoricsGraphLePred60 artinGaloisDef IsArtinGaloisEqPred1512 IsPolynomialRingsExistsPred280 ArtinGaloisNs818)
open CoreArithmeticNs1418 (Le E matrix_linear_prop_of_surj_lem_4)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open ArtinGaloisNs298 (CoreArithmeticNs1386 TensorLiouvilleUltraNs)

theorem core_arithmetic_eq_lem_12164 (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) {κ₁ κ₂ μ₁ μ₂ ν₁ ν₂ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype μ₁] [Fintype μ₂] [Fintype ν₁] [Fintype ν₂] {j R : ℕ} (b : ContainsSpecialLinear R)
    (l : j ≤ R) (c₁ : Fintype.card κ₁ ≤ R) (c₂ : Fintype.card κ₂ ≤ R) (m₁ : Fintype.card μ₁ ≤ R) (m₂ : Fintype.card μ₂ ≤ R)
    (n₁ : Fintype.card ν₁ ≤ R) (n₂ : Fintype.card ν₂ ≤ R) {C₁ : (μ₁ × μ₂ → ℂ) → Prop} {C₂ : (ν₁ × ν₂ → ℂ) → Prop}
    {G : Fin j → (ν₂ → ℂ) × (κ₂ → ℂ) → Prop} (d₁ : IsArtinGaloisEqPred1512 R C₁) (d₂ : IsArtinGaloisEqPred1512 R C₂) (g : ∀ i, IsArtinGaloisEqPred1512 R (G i)) (ι : κ₁ → μ₁) (π : Fin j → ν₁ → μ₁) :
    IsArtinGaloisEqPred1512 (A 45 R) fun p : ((Fin j → κ₁ × κ₂) → ℂ) × (ν₁ × ν₂ → ℂ) => C₂ p.2 ∧ ∃ (x : Fin j → μ₁ → ℂ) (v' : Fin j → μ₂ → ℂ) (v : Fin j → κ₂ → ℂ)
      (y : ν₂ → ℂ) (s : ℂ), ¬s = 0 ∧ (∀ i, C₁ (fun k => x i k.1 * v' i k.2) ∧ G i (y, v i)) ∧
        (∀ c, p.1 c = s * ∏ i, x i (ι (c i).1) * v i (c i).2) ∧ ∀ k, p.2 k = (∏ i, x i (π i k.1)) * y k.2 := by
  have := MatrixLinearNs502.coreArithmeticDef_2880 matrixMatrixDef_114 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) j 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ₁) 0 := ⟨c₁⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ₂) 0 := ⟨c₂⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card μ₁) 0 := ⟨m₁⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card μ₂) 0 := ⟨m₂⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card ν₁) 0 := ⟨n₁⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card ν₂) 0 := ⟨n₂⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) d₁).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) d₂).comp
  have := fun i => (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) (g i)).comp
  exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 45
def IsLinearRecurrenceIffPred8 : Prop := ∀ M, 0 < M → 3 ∣ M → ∀ (D E : PolynomialRingsNs280) j (e : Fin j × Fin D.n ≃ Fin E.n), PureShimuraBounds.U.PolynomialRingsNs922 e → ∀ p q,
  PureShimuraBounds.U.matrixLinearDef_486 e q ∈ PureShimura.abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 M) {PureShimuraBounds.U.matrixLinearDef_486 e p} → ∀ i, q i ∈ PureShimura.abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {p i}
theorem card_le_lem_444 {g r M R : ℕ} (b : ContainsSpecialLinear R) (l : g + r ≤ R) (m : M ≤ R) : Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ≤ E 1 R := matrix_linear_prop_of_surj_lem_4 b (by
  have r' : ∀ {j}, Le j R r := Le.coreArithmeticDef_56 (by omega)
  have g' : ∀ {j}, Le j R g := Le.coreArithmeticDef_56 (by omega)
  refine Le.core_arithmetic_le_lem_78 (b := (r * r + 1) * M ^ (g + g)) ?_ (((r'.mul r').add Le.abelian_heights_le_lem_14).mul ((Le.coreArithmeticDef_56 m).pow (g'.add g')))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))) (by simp))
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} {g r M R m n k : ℕ}
theorem abs_lt_lem_418 (γ : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (m : ℕ) : ContainsSpecialLinear (F^[m] R) := b.trans (core_arithmetic_le_lem_5572 (m := 0) γ (Nat.zero_le m) R)
theorem matrix_linear_le_lem_32 {x : ℕ} (γ : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (m : ℕ) (h : Le 99 (F^[m] R) x) : x ≤ F^[m + 1] R := (matrix_linear_prop_of_surj_lem_4 (abs_lt_lem_418 γ b m) h).trans (core_arithmetic_le_lem_354 γ (abs_lt_lem_418 γ b m) le_rfl)
theorem polynomialRingsDef_692 {x : ℕ} (γ : PolynomialRingsNs712 F) (n : ℕ) (h : x ≤ F^[m] R) (l : k ≤ 9 * n := by omega) : A k x ≤ F^[n + m] R :=
  (core_arithmetic_le_lem_2526 γ l x).trans ((γ.mono.iterate n h).trans_eq (Function.iterate_add_apply F n m R).symm)
theorem polynomial_rings_le_lem_124 {D : PolynomialRingsNs280} (d : m ∣ n) : D.core_arithmetic_eq_of_matrix_lem_476 n ≤ D.core_arithmetic_eq_of_matrix_lem_476 m :=
  Subgroup.closure_mono fun _ h => And.intro h.1 fun a c => (Int.natCast_dvd_natCast.2 d).trans (h.2 a c)
theorem polynomial_rings_dvd_lem (h : ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M) : ArtinGaloisNs298.ConvexMeasureSitesNs 7 g M := ⟨h.1, (Nat.factorial_dvd_factorial (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by omega) _)).trans h.2⟩
theorem norm_abs_le_lem_8 (h : ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M) : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 9 _))).trans h.2
theorem polynomial_rings_exists_lem_154 (a : CoreArithmeticStruct268) (lm : IsPolynomialRingsEqPred1482) (fa : IsIdealPrimeExistsPred32 F S) (h : ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M) (r : ℕ) (B : CoreArithmeticNs3622 g) : MatrixLinearNs2280 B r M ((S.C B.D).θ M) ∧
    ∃ (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M ⊥) (ε : Fin 𝒟.n ≃ OptimalSubvarieties.tensorLiouvilleDef_74 g r M) (f : CoreArithmeticNs1898 S ⟨r, ⊥, 𝒟, B⟩), (∀ T i, 𝒟.θ T i = OptimalSubvarieties.co M T (ε i)) ∧
      ∀ Q R, ContainsSpecialLinear Q → g + r ≤ Q → M ≤ Q → E 95 Q ≤ R → MatrixLinearNs2200 B R → CombinatoricsGraphNs938 ⟨r, ⊥, 𝒟, B⟩ R ∧ ArtinGaloisNs2926 f.coreArithmeticDef_62 (F R) := by
  have l := lm g M (polynomial_rings_dvd_lem h) r B _ _ _ ((S.C B.D).base M h.1 (norm_abs_le_lem_8 h)).1
  obtain ⟨c, h_step_hyp_5426, tac_step_4⟩ := l.core_arithmetic_eq_of_matrix_lem_476.2.2.1
  obtain ⟨⟨h_step_hyp_7054, finrankDef_12⟩, -⟩ := a.b.val_fld_2890 _ r _ c h_step_hyp_5426 tac_step_4
  obtain ⟨𝒟, ε, d, q⟩ := ArtinGaloisNs298.PolynomialRingsNs58.core_arithmetic_prop_of_matrix_norm_lem a.l.val_fld_3830 (a.b.val_fld_5832 _ _ _ c h_step_hyp_5426 tac_step_4) finrankDef_12
  obtain ⟨f, k⟩ := fa g M h ⟨r, ⊥, 𝒟, B⟩
  refine ⟨l, 𝒟, ε, f, q, fun Q R b u v w s => (and_iff_left_of_imp (k R)).2 ⟨⟨⟨(CoreArithmeticNs1418.matrix_linear_le_lem_1746 95 v).trans w, u.trans ((CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 Q).trans w)⟩,
    ((Fintype.card_fin _).symm.trans (Fintype.card_congr ε)).trans_le ((CoreArithmeticNs1418.up (card_le_lem_444 b u v)).trans w), fun i => (d i).trans_le (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 s.1.1), bot_le⟩, s⟩⟩
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
variable (a : CoreArithmeticStruct268) (fx : CoreArithmeticNs1418.SchemesCurvesNs450) (p1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (polyIdealPrimeDef : CardStruct106) (norm_le_lem_130 : IsNormAbsNeZeroPred) (polynomialRingsDef_528 : IsPolyDiscrFinrankExistsPred2) (tensorPower : PureShimuraBounds.U.ArtinGaloisNs444) (sl : IsLinearRecurrenceIffPred8) (bL : OptimalSubvarieties.MatrixLinearNs192.MatrixLinearStruct158)
  (lm : IsPolynomialRingsEqPred1482) (polynomialRingsDef_452 : IsProdDvdPred) (absDef_436 : IsPolynomialRingsDvdPred) (x : MvpolyPolyStruct20 F S) (fa : IsIdealPrimeExistsPred32 F S) (zp : IsWittSubspaceEqPred242 F S)
include a fx p1 matrixMatrixDef_114 polyIdealPrimeDef norm_le_lem_130 polynomialRingsDef_528 tensorPower sl bL lm polynomialRingsDef_452 absDef_436 x fa zp
theorem pow {B : CoreArithmeticNs3622 g} (lv : ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M) {Q j : ℕ} (u : g + r ≤ Q) (v : M ≤ Q) (s : MatrixLinearNs2200 B Q) (l : j ≤ Q) : ∃ h_step_hyp_12926 h_exists_hyp_290,
    PolynomialRingsNs922 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M)) (PolynomialRingsNs272 M ⊥) (CoreArithmeticNs3754 M ⊥) j ((g + r) ^ 2 + B.E.n) h_step_hyp_12926 h_exists_hyp_290 ∧ ∀ R ≤ Q, ∀ 𝒢, CoreArithmeticNs1386 R 𝒢 →
      IsNcardAbsLePred30 (PolynomialRingsNs1468.mvpolyPolyIdealDef_20 j (B.X r)) (PolynomialRingsNs1468.tensorPower (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M))) h_step_hyp_12926 (F^[30] Q)
        (TensorLiouvilleUltraNs (PolynomialRingsNs1468.mvpolyPolyIdealDef_20 j (B.X r)) (PolynomialRingsNs1468.tensorPower (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := by
  have γ := x.matrixLinearDef_1292.toPolynomialRingsNs712
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] Q ≤ F^[n] Q := fun h => core_arithmetic_le_lem_5572 γ h Q
  have witt_subspace_eq_lem_336 : Q * Q + 65536 ≤ F^[1] Q := matrix_linear_le_lem_32 γ b 0 (((Le.coreArithmeticDef_56 le_rfl).mul (Le.coreArithmeticDef_56 le_rfl)).add Le.abelian_heights_le_lem_14)
  have core_arithmetic_exists_lem_182 : g * j + r * j ≤ Q * Q := (add_mul _ _ _).ge.trans (Nat.mul_le_mul u l)
  obtain ⟨D', e, p, artinGaloisDef_678⟩ := tensorPower B.D j
  obtain ⟨B', rfl, s'⟩ := x.matrix_linear_exists_of_lin_indep_matrix_lem (g * j) D' (Q * Q) (by omega) (artinGaloisDef_678 Q s.1 l)
  obtain ⟨M', d, matrixLinearDef_832, v'⟩ : ∃ M', M ∣ M' ∧ ArtinGaloisNs298.ConvexMeasureSitesNs 9 (g * j) M' ∧ M' ≤ F^[3] Q := ⟨_, dvd_mul_right M _, ⟨Nat.mul_pos lv.1 (Nat.factorial_pos _),
    dvd_mul_left _ _⟩, matrix_linear_le_lem_32 γ b 2 ((Le.coreArithmeticDef_56 (v.trans (up (m := 0) (by omega)))).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_354 (m := 1) γ le_add_self (by omega))).core_arithmetic_eq_lem_178)⟩
  obtain ⟨h, -⟩ := polynomial_rings_exists_lem_154 a lm fa lv r B
  obtain ⟨-, val_fld_376, ε₁, f₁, e₁, k₁⟩ := polynomial_rings_exists_lem_154 a lm fa ⟨matrixLinearDef_832.1, lv.2.trans d⟩ r B
  obtain ⟨h', 𝒟, ε, f, e₂, k₂⟩ := polynomial_rings_exists_lem_154 a lm fa matrixLinearDef_832 (r * j) B'
  have w : E 95 (F^[3] Q) ≤ F^[4] Q := core_arithmetic_le_lem_354 γ (abs_lt_lem_418 γ b 3) le_rfl
  replace s' := matrix_linear_le_lem_362 s' ((core_arithmetic_le_lem_6324 (m := 1) γ (by omega)).trans (up (n := 4) (by omega)))
  replace s := matrix_linear_le_lem_362 s (up (m := 0) (n := 4) (by omega))
  obtain ⟨t₁, -, -, -, c₁⟩ := k₁ _ _ (abs_lt_lem_418 γ b 3) (u.trans (up (m := 0) (by omega))) v' w s
  obtain ⟨t₂, n₂, -, -, c₂⟩ := k₂ _ _ (abs_lt_lem_418 γ b 3) ((core_arithmetic_exists_lem_182.trans (le_self_add.trans witt_subspace_eq_lem_336)).trans (up (by omega))) v' w s'
  have L : PureShimuraBounds.ConvexMeasureSitesNs M (F^[4] Q) := ⟨lv.1, norm_abs_le_lem_8 lv, v.trans (up (m := 0) (by omega))⟩
  have L' : PureShimuraBounds.ConvexMeasureSitesNs M' (F^[4] Q) := ⟨matrixLinearDef_832.1, norm_abs_le_lem_8 matrixLinearDef_832, v'.trans (up (by omega))⟩
  have core_arithmetic_le_lem_5312 : F (F^[4] Q) = F^[5] Q := (Function.iterate_succ_apply' F 4 Q).symm
  have G := fun i => x.nm.matrixLinearDef_1292 _ _ (idealSumDef e i) 0 M' M _ s'.1 s.1 L' L (fun a k => artin_galois_le_lem_174 s.1.1 (by
    simp only [idealSumDef, Matrix.of_apply]; split_ifs <;> simp)) (fun _ => artin_galois_le_lem_174 s.1.1 (mul_zero (0 : ℝ))) (artin_galois_eq_lem_10352 p i).1
  simp only [(artin_galois_eq_lem_10352 p _).2] at G
  have h_eq_hyp_404 := (x.nm.nm _ M _ s.1 L).r
  have r2 := (x.nm.nm _ M' _ s.1 L').r
  have matrix_linear_le_lem_238 := (x.nm.nm _ M' _ s'.1 L').r
  rw [core_arithmetic_le_lem_5312] at c₁ c₂ n₂ G h_eq_hyp_404 r2 matrix_linear_le_lem_238
  obtain ⟨π, hπ⟩ := (bL g r j M').1
  obtain ⟨ι, hι⟩ := (bL g r j M).2 M' matrixLinearDef_832.1 d
  have matrix_linear_eq_lem_6312 := ((card_le_lem_444 b u v).trans (core_arithmetic_le_lem_354 (m := 0) γ b le_rfl)).trans (up (n := 5) (by omega))
  have matrixLinearDef_888 := l.trans (up (m := 0) (n := 5) (by omega))
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ∀ {n c}, n ≤ c → Fintype.card (Fin n) ≤ c := (Fintype.card_fin _).trans_le
  have coreArithmeticDef_2492 : ∀ z ∈ PolynomialRingsNs1468.mvpolyPolyIdealDef_20 j (B.X r), matrixLinearDef_486 e z ∈ B'.X (r * j) := fun z m => ⟨(hπ _ fun i => (m i trivial).1).1, (p.2.1 _).2 fun i => (m i trivial).2⟩
  have gp : IsArtinGaloisEqPred1512 (F^[10] Q) (IsPolynomialRingsExistsPred280 (PolynomialRingsNs1468.mvpolyPolyIdealDef_20 j (B.X r)) (PolynomialRingsNs1468.tensorPower (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M))) fun z => f.coreArithmeticDef_62.θ (matrixLinearDef_486 e z)) := by
    refine PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 ((congrArg (IsArtinGaloisEqPred1512 _) (funext fun z => propext ⟨?_, ?_⟩)).mpr (core_arithmetic_eq_lem_12164 matrixMatrixDef_114 (abs_lt_lem_418 γ b 5) matrixLinearDef_888 matrix_linear_eq_lem_6312 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 h_eq_hyp_404) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (t₁.1.2.1.trans (up (by omega))))
      (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 r2) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (t₂.1.2.1.trans (up (by omega)))) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrix_linear_le_lem_238) c₁ c₂ G (ε₁.symm ∘ ι) fun i => ε₁.symm ∘ π i ∘ ε)) (polynomialRingsDef_692 γ 5 le_rfl)
    · rintro ⟨z, m, t, t', t0, t1, rfl⟩
      refine ⟨⟨_, coreArithmeticDef_2492 z m, t', t1, rfl⟩, fun i => val_fld_376.θ (z i).1, fun i => (S.C B.D).θ M' (z i).2, fun i => (S.C B.D).θ M (z i).2,
        t' • (S.C B'.D).θ M' (matrixLinearDef_486 e z).2, t, t0, fun i => ⟨⟨z i, m i trivial, 1, one_ne_zero, (one_smul _ _).symm⟩, _, (coreArithmeticDef_2492 z m).2, t', 1, t1,
          one_ne_zero, Prod.ext rfl ((congrArg _ (matrix_eq_lem_1832 (fun i => (z i).2) i).symm).trans (one_smul _ _).symm)⟩, fun c => ?_, fun k => ?_⟩
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← hι]; rfl
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← (hπ _ fun i => (m i trivial).1).2, ← e₂]
        exact mul_left_comm _ _ _
    rintro ⟨⟨z₀, m₀, h_eq_hyp_7248⟩, X, V', V, y, t, t0, o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩
    rw [funext polynomial_rings_le_lem_1078] at h_eq_hyp_7248
    obtain ⟨τ, h_lt_hyp_930, rfl⟩ := (matrixDef_4 (a := 𝒟.θ z₀.1) (b := (S.C B'.D).θ M' z₀.2) (x := fun k => ∏ i, X i (ε₁.symm (π i (ε k)))) (y := y) h_eq_hyp_7248 (f.model.ne z₀ m₀)).2
    choose T m₁ o₁ using fun i => (o i).1
    choose α α0 hα using fun i => (matrixDef_4 (a := val_fld_376.θ (T i).1) (b := (S.C B.D).θ M' (T i).2) (x := X i) (y := V' i) (o₁ i) (f₁.model.ne _ (m₁ i))).1
    choose Y m σ σ' h_step_hyp_7516 σ1 q using fun i => (o i).2
    have matrixDef_400 : ∀ z ∈ B'.D.X, ∀ i, (fun a => z (e (i, a))) ∈ B.D.X := fun z m => (p.2.1 _).1 ((artin_galois_eq_lem_6336 z).symm ▸ m)
    choose β h_ne_zero_hyp_1158 hβ using fun i => show ConvexMeasureNs1122 ((S.C B.D).θ M fun a => z₀.2 (e (i, a))) ((S.C B.D).θ M fun a => Y i (e (i, a))) from
      let ⟨γ, g, k⟩ := (((S.C B'.D).base M' L'.1 L'.2.1).1.sep _ m₀.2 _ (m i)).1 ⟨(σ i)⁻¹ * τ, mul_ne_zero (inv_ne_zero (h_step_hyp_7516 i)) h_lt_hyp_930, by
        rw [mul_smul, eq_inv_smul_iff₀ (h_step_hyp_7516 i)]; exact (congrArg Prod.fst (q i) :).symm⟩
      let ⟨δ, c, _, w, z⟩ := sl M L.1 L.2.1 _ _ j e p _ _ ⟨γ, polynomial_rings_le_lem_124 d g,
        _, (artin_galois_eq_lem_6336 _).symm, (artin_galois_eq_lem_6336 _).trans k⟩ i
      (((S.C B.D).base M L.1 L.2.1).1.sep _ (matrixDef_400 _ m₀.2 i) _ (matrixDef_400 _ (m i) i)).2 ⟨δ, c, w ▸ z⟩
    refine ⟨fun i => ((T i).1, fun a => z₀.2 (e (i, a))), fun i _ => ⟨(m₁ i).1, matrixDef_400 _ m₀.2 i⟩, t * ∏ i, α i * (σ' i * β i), (∏ i, α i) * τ,
      mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (α0 i) (mul_ne_zero (σ1 i) (h_ne_zero_hyp_1158 i))),
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => α0 i) h_lt_hyp_930, Prod.ext (funext fun c => (matrix_linear_le_lem_2040 c).trans ?_) (funext fun k => (polynomial_rings_le_lem_1078 k).trans ?_)⟩
    · show _ = _ * ∏ i, OptimalSubvarieties.co M (T i).1 (c i).1 * (S.C B.D).θ M (fun a => z₀.2 (e (i, a))) (c i).2
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (t * ·) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα, show V i = σ' i • (S.C B.D).θ M fun a => Y i (e (i, a)) from congrArg Prod.snd (q i), hβ, hι]
      simp only [e₁, Function.comp, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · show _ = _ * (𝒟.θ (OptimalSubvarieties.MatrixLinearNs192.matrixLinearDef_486 j fun i => (T i).1) k.1 * (S.C B'.D).θ M' (PureShimuraBounds.U.matrixLinearDef_486 e fun i a => z₀.2 (e (i, a))) k.2)
      rw [artin_galois_eq_lem_6336, e₂, (hπ _ fun i => (m₁ i).1).2, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα]
      exact congrArg (α i * ·) ((e₁ _ _).trans (congrArg _ (ε₁.apply_symm_apply _)))
  have complexAnalyticDef_42 : ∀ z k, f.coreArithmeticDef_62.θ z k = artin_galois_exists_lem_240 (OptimalSubvarieties.co M') ((S.C B'.D).θ M') z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B'.D).θ M' x.2 i.2) (e₂ x.1 i.1)
  have matrix_det_deriv_eq_lem_18 : polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M') ((S.C B'.D).θ M')) = polynomial_rings_iff_lem_218 f.coreArithmeticDef_62.θ :=
    (OptimalSubvarieties.MatrixLinearNs192.polynomial_rings_eq_lem_952 (ε.prodCongr (.refl _)) complexAnalyticDef_42 _).symm
  have n₁ : Fintype.card (Fin j → OptimalSubvarieties.tensorLiouvilleDef_74 g r M × Fin ((S.C B.D).r M)) ≤ F^[6] Q := matrix_linear_le_lem_32 γ b 5 (by
    rw [Fintype.card_fun, Fintype.card_prod]; exact ((Le.coreArithmeticDef_56 matrix_linear_eq_lem_6312).mul (Le.coreArithmeticDef_56 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 h_eq_hyp_404))).pow (Le.coreArithmeticDef_56 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrixLinearDef_888)))
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := h.mod
  obtain ⟨h_step_hyp_59978, matrix_linear_mem_of_norm_lem_8⟩ := PolynomialRingsNs1468.artin_galois_le_lem_3398 mvpolyPolyDef_182 j
  obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := polynomialRingsDef_452 g r j B B' e p M _ _ _ _ _ d h h'
  refine ⟨_, _, x1, fun R lR 𝒢 i => ?_⟩
  have cl := (absDef_436 g r j B B' e p M _ _ _ _ _ d h h').1 _ (polynomial_rings_prop_of_mvpoly_poly_lem_548 i)
  replace core_arithmetic_le_lem_5742 := fun W => core_arithmetic_le_lem_5742 _ W (polynomial_rings_prop_of_mvpoly_poly_lem_548 i)
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := mvpoly_poly_abs_exists_lem (X := PolynomialRingsNs1468.mvpolyPolyIdealDef_20 j (B.X r)) (θ := PolynomialRingsNs1468.tensorPower (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M))) p1 i
    ((matrix_linear_le_lem_32 γ b 0 (Le.pow Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 lR))).trans (up (n := 10) (by omega)))
  rw [matrix_det_deriv_eq_lem_18] at cl core_arithmetic_le_lem_5742
  have norm_le_lem_972 : ∀ {κ} (v : κ → ℂ), ConvexMeasureNs1122 v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨𝒢', c, g1, ⟨K, sum_exists_of_lin_indep_lem, c', g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩, artin_galois_eq_lem_1364⟩ := mvpoly_poly_exists_lem_276 matrixMatrixDef_114 (abs_lt_lem_418 γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) polyIdealPrimeDef gp norm_le_lem_130 polynomialRingsDef_528 u1 cl
    (fun w m => by
      obtain ⟨γ, a, δ, c, _, ⟨z, n, rfl⟩, o⟩ := id m
      obtain ⟨t, t0, o'⟩ := (h'.sep _ (coreArithmeticDef_2492 z n.1) w (cl.elim fun _ u => (u.2.le m).1)).2 ⟨γ, a, δ, c, _, rfl, o⟩
      exact ⟨z, core_arithmetic_eq_lem_20322 ▸ n, t, t0, _root_.funext fun k => (complexAnalyticDef_42 w k).trans ((congrFun o' (ε k.1, k.2)).trans
        (congrArg (t * ·) (complexAnalyticDef_42 _ k).symm))⟩)
    fun z n => ⟨_, let ⟨γ, a, δ, c, _, w, o⟩ := (h'.sep _ (coreArithmeticDef_2492 z n.1) _ (coreArithmeticDef_2492 z n.1)).1 (norm_le_lem_972 _); ⟨γ, a, δ, c, _, ⟨z, core_arithmetic_eq_lem_20322.ge n, w.symm⟩, o⟩, rfl⟩
  have h_step_hyp_17058 : A 20 (F^[10] Q) ≤ F^[13] Q := polynomialRingsDef_692 γ 3 le_rfl
  obtain ⟨ω, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := zp _ M' matrixLinearDef_832 _ f _ (matrix_linear_lt_lem_134 t₂ ((up (n := 10) (by omega)).trans (PureShimuraBounds.PolynomialRingsNs274.matrix_linear_le_lem_576 20 _))) 1
    (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 ((abs_lt_lem_418 γ b 10).trans (PureShimuraBounds.PolynomialRingsNs274.matrix_linear_le_lem_576 20 _))) 𝒢' g1 c _ _ ⟨K, sum_exists_of_lin_indep_lem, c', g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩
  have h_log_le_hyp_876 : ∀ {j}, Le j (F^[14] Q) (A 19 (F^[10] Q)) := Le.coreArithmeticDef_56 (polynomialRingsDef_692 γ 4 le_rfl)
  replace abelianHeightsDef_260 : ω ≤ F^[15] Q := le_trans (by exact_mod_cast abelianHeightsDef_260) (matrix_linear_le_lem_32 γ b 14 (((h_log_le_hyp_876.add h_log_le_hyp_876).add (Le.abelian_heights_le_lem_14 (a := 2))).pow (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_6324 γ h_step_hyp_17058))))
  rw [artin_galois_eq_lem_1364] at core_arithmetic_le_lem_5742
  have artin_galois_le_lem_2234 : {W | _} ⊆ deriv_norm_integral_le_lem_2 e M '' {W | _} := fun W o => (core_arithmetic_le_lem_5742 W o).imp fun _ v => ⟨v.1, v.2.symm⟩
  refine ⟨(complexAnalyticDef_38.image _).subset artin_galois_le_lem_2234, (((ncard_le_ncard artin_galois_le_lem_2234 (complexAnalyticDef_38.image _)).trans (ncard_image_le complexAnalyticDef_38)).trans complexAnalyticDef_128).trans (abelianHeightsDef_260.trans (up (by omega))), fun W o => ?_⟩
  obtain ⟨W', o', rfl⟩ := core_arithmetic_le_lem_5742 W o
  have N : ∀ {j}, Le j (F^[15] Q) (Fintype.card f.coreArithmeticDef_62.κ) := Le.coreArithmeticDef_56 (n₂.trans (up (by omega)))
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ArtinGaloisNs298.A.card_prop_lem_8 fx f.model o'.1 ((matrix_linear_le_lem_32 γ b 5 ((Le.coreArithmeticDef_56 n₂).add Le.abelian_heights_le_lem_14)).trans (up (n := 15) (by omega))) (ArtinGaloisNs298.A.ArtinGaloisNs3186.mono (complexAnalyticDef_66 W' o').1 abelianHeightsDef_260)
  obtain ⟨ω', dg⟩ := mvpoly_poly_exists_lem_270 fx matrix_linear_mem_of_norm_lem_8 o.1
  refine ArtinGaloisNs298.A.ArtinGaloisNs3186.mono (artin_galois_prop_lem_2776 (V := {z ∈ PolynomialRingsNs1468.mvpolyPolyIdealDef_20 j (B.X r) | matrixLinearDef_486 e z ∈ W'}) (W := deriv_norm_integral_le_lem_2 e M W') matrixMatrixDef_114 (abs_lt_lem_418 γ b 16) (n₂.trans (up (by omega))) (n₁.trans (up (by omega))) polyIdealPrimeDef
    (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 (card_eq_lem_490 (abs_lt_lem_418 γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) gp) (polynomialRingsDef_692 γ 6 le_rfl))
    ⟨Z, fun P m => matrix_linear_prop_lem_1856 (matrix_linear_mem_lem_1776 P m) (matrix_linear_le_lem_32 γ b 15 ((Le.coreArithmeticDef_56 le_rfl).pow ((Le.pow Le.abelian_heights_le_lem_14 ((N.add Le.abelian_heights_le_lem_14).mul (N.add Le.abelian_heights_le_lem_14))).mul
      ((N.add Le.abelian_heights_le_lem_14).pow Le.abelian_heights_le_lem_14)))), Set.ext fun z => and_congr_right fun m => (Set.ext_iff.1 matrix_linear_ne_zero_lem_38 _).trans (and_iff_right (coreArithmeticDef_2492 z m))⟩
    (fun z m => ⟨z, fun i => ⟨m.1 i trivial, (h.sep _ (m.1 i trivial) _ (m.1 i trivial)).1 (norm_le_lem_972 _)⟩, m.2⟩) (fun q m => ?_) dg) (polynomialRingsDef_692 γ 13 (polynomialRingsDef_692 γ 1 le_rfl))
  obtain ⟨z, m1, log_sum_prod_exists_lem⟩ := id m
  exact ⟨z, ⟨fun i _ => (m1 i).1, log_sum_prod_exists_lem⟩, PureShimuraBounds.U.PolynomialRingsNs1360.matrix_linear_eq_of_matrix_lem_4 fun i => (h.sep _ (m1 i).1 _ ((o.2.1 m).1 i trivial)).2 (m1 i).2⟩

theorem polynomial_rings_eq_lem_5594 (y : CoreArithmeticStruct38) (t : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (matrix_linear_eventually_of_submodule_lem_4 : PolynomialRingsNs954) : IsCoreArithmeticEqPred692 (artinGaloisDef (IsCombinatoricsGraphLePred60 F)) S := fun g r M R B lv scheme_eq_lem_284 s δ V coreArithmeticDef_800 => by
  have γ := x.matrixLinearDef_1292.toPolynomialRingsNs712
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => core_arithmetic_le_lem_5572 γ h R
  have v := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := polynomial_rings_exists_lem_154 a lm fa lv r B
  obtain ⟨-, n, -, -, c⟩ := k R _ b scheme_eq_lem_284.2 v (core_arithmetic_le_lem_354 (m := 0) γ b le_rfl) (matrix_linear_le_lem_362 s (up (m := 0) (by omega)))
  rw [← Function.iterate_succ_apply' F] at n c
  have n' := (Fintype.card_congr (ε.prodCongr (.refl _))).ge.trans n
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := h.mod
  obtain ⟨ω, d⟩ := mvpoly_poly_exists_lem_270 fx mvpolyPolyDef_182 (top a t l1 h)
  replace d := ArtinGaloisNs298.A.ArtinGaloisNs3186.mono (artin_galois_prop_lem_2776 matrixMatrixDef_114 (abs_lt_lem_418 γ b 3) (n'.trans (up (by omega))) (n'.trans (up (by omega))) polyIdealPrimeDef (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 (self matrixMatrixDef_114 (abs_lt_lem_418 γ b _) n' n
    (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)) c) (polynomialRingsDef_692 γ 1 le_rfl)) ⟨∅, fun _ => False.elim,
      Set.ext fun _ => (and_iff_left fun _ => False.elim).symm⟩ Subset.rfl
    (fun q m => ⟨q, m, 1, one_ne_zero, (one_smul _ _).symm⟩) d) (polynomialRingsDef_692 γ 3 (polynomialRingsDef_692 γ 1 le_rfl))
  have polynomial_rings_exists_lem_690 := (matrix_linear_le_lem_32 γ b 0 (((Le.coreArithmeticDef_56 scheme_eq_lem_284.2).pow (Le.abelian_heights_le_lem_14 (a := 2))).add (Le.coreArithmeticDef_56 s.2.2.1.2.1.1))).trans (up (n := 3 + (1 + 3)) (by omega))
  have polynomial_rings_eq_lem_4406 := n'.trans (up (n := 3 + (1 + 3)) (by omega))
  have mvpoly_poly_eq_lem_1986 := abs_lt_lem_418 γ b (3 + (1 + 3))
  have matrix_linear_eq_lem_4104 := up (m := 0) (n := 3 + (1 + 3)) (by omega)
  have core_arithmetic_le_lem_4402 : F^[3 + (1 + 3)] R ≤ F^[7] (δ + R) := γ.mono.iterate 7 le_add_self
  generalize F^[3 + (1 + 3)] R = β at *
  have c1 : Monotone fun d => F^[30] (d + R) := fun _ _ l => γ.mono.iterate 30 (Nat.add_le_add_right l R)
  have am : ∀ k, Monotone (A k) := by unfold A; exact (ack_mono_right 6).iterate
  have linear_recurrence_eq_lem_96 : ∀ x, A 1 x ≤ A 3 (F^[30] (A 3 (x + β) + R) + x + β) := fun x => (core_arithmetic_le_lem_4240 (by decide) x).trans (am 3 (le_add_self.trans le_self_add))
  refine mono_card_le_lem (artin_galois_eq_lem_7748 fx _ _ _ _ 𝒯 _ β _ mvpolyPolyDef_182 (top a t l1 h) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 d (fun x z l => am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3
    (Nat.add_le_add_right l β))) l) β)) linear_recurrence_eq_lem_96 (matrix_linear_eventually_of_submodule_lem_4 _ _ _ _ 𝒯 _ _ β _ mvpolyPolyDef_182 (matrix_linear_eq_lem_1876 a t l1 h) (matrix_linear_eq_lem_4574 a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 c1 fun R' j l => ?_) δ V coreArithmeticDef_800) ?_
  · obtain ⟨S', s', k, k'⟩ := pow a fx p1 matrixMatrixDef_114 polyIdealPrimeDef norm_le_lem_130 polynomialRingsDef_528 tensorPower sl bL lm polynomialRingsDef_452 absDef_436 x fa zp (Q := R' + R) lv (scheme_eq_lem_284.2.trans le_add_self) (v.trans le_add_self)
      (matrix_linear_le_lem_362 s le_add_self) (l.trans le_self_add)
    exact ⟨S', s', ⟨k.sub, k.card_le_of_mvpoly_poly_lem_20, fun Y Z p core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 T core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 => (k.up Y Z p core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 T core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792).imp fun _ v =>
      ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 polynomial_rings_exists_lem_690) le_rfl)⟩, k.low⟩, k' R' le_self_add⟩
  have f1 : ∀ x, β ≤ x → A 3 (F^[30] (A 3 (x + β) + R) + x + β) ≤ F^[35] x := fun x l => by
    have artin_galois_eq_lem_2998 := mvpoly_poly_eq_lem_1986.trans l
    have u : ∀ {j} m {z}, z ≤ x → Le j (F^[m] x) z := fun m _ h => Le.coreArithmeticDef_56 (h.trans (core_arithmetic_le_lem_5572 (m := 0) γ (Nat.zero_le m) x))
    exact polynomialRingsDef_692 γ 1 (matrix_linear_le_lem_32 γ artin_galois_eq_lem_2998 (30 + 3) (((Le.coreArithmeticDef_56 ((γ.mono.iterate 30 (matrix_linear_le_lem_32 γ artin_galois_eq_lem_2998 2 ((Le.coreArithmeticDef_56 (polynomialRingsDef_692 γ 1 (matrix_linear_le_lem_32 γ artin_galois_eq_lem_2998 0 ((u 0 le_rfl).add (u 0 l))))).add
      (u 2 (matrix_linear_eq_lem_4104.trans l))))).trans_eq (Function.iterate_add_apply F 30 3 x).symm)).add (u _ le_rfl)).add (u _ l)))
  generalize hf : (fun x => A 3 (F^[30] (A 3 (x + β) + R) + x + β)) = φ
  have f2 : ∀ n x, β ≤ x → φ^[n] x ≤ F^[35 * n] x := fun n => by
    induction n with
    | zero => exact fun _ _ => le_rfl
    | succ n ih => exact fun x l => (ih _ (hf ▸ l.trans ((PureShimuraBounds.PolynomialRingsNs274.matrix_linear_le_lem_576 1 x).trans (linear_recurrence_eq_lem_96 x)))).trans (((γ.mono.iterate _ (hf ▸ f1 x l))).trans_eq
        (Function.iterate_add_apply F (35 * n) 35 x).symm)
  have artin_galois_eq_lem_2998 : ContainsSpecialLinear (δ + R) := b.trans le_add_self
  have matrix_linear_mem_lem_1776 := matrix_linear_le_lem_32 γ artin_galois_eq_lem_2998 7 ((Le.coreArithmeticDef_56 (le_self_add.trans (core_arithmetic_le_lem_5572 (m := 0) γ (Nat.zero_le 7) _))).add (Le.coreArithmeticDef_56 core_arithmetic_le_lem_4402))
  have matrix_linear_ne_zero_lem_38 := (matrix_linear_le_lem_32 γ artin_galois_eq_lem_2998 7 ((Le.coreArithmeticDef_56 core_arithmetic_le_lem_4402).add (Le.coreArithmeticDef_56 core_arithmetic_le_lem_4402))).trans (core_arithmetic_le_lem_5572 (n := 99) γ (by omega) _)
  refine (f2 _ _ le_add_self).trans (((γ.mono.iterate _ matrix_linear_mem_lem_1776).trans_eq (Function.iterate_add_apply F _ _ _).symm).trans ((core_arithmetic_le_lem_5572 γ
    (n := 99 * F^[99] (δ + R)) (by unfold ContainsSpecialLinear at mvpoly_poly_eq_lem_1986; omega) _).trans_eq (congrFun (Function.iterate_mul F 99 _) _)))
omit a fx p1 matrixMatrixDef_114 polyIdealPrimeDef norm_le_lem_130 polynomialRingsDef_528 tensorPower sl bL lm polynomialRingsDef_452 absDef_436 x fa zp
theorem sum_prod_eq_lem_184 (ch : N.PolynomialRingsMapsNs) (cn : PureShimura.CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : PureShimura.F.CanonicalHeights) (base : IsConvexMeasureEqPred2) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (S : WittSubspaceNs1120) : IsLinearRecurrenceIffPred8 := fun _ m0 abelian_heights_eq_lem_2914 D _ _ _ h p q =>
  ((PureShimuraBounds.U.PolynomialRingsNs1360.matrix_linear_iff_lem_1214 ch cn lv abelian_heights_eq_lem_2914 base polynomial_rings_eq_lem_776 dq m0 (S.C D) h).2.2.2 p q).1
end MixedShimuraBounds.CombinatoricsGraphNs1064
