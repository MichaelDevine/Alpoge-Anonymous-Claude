module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4EvalWittSubspaceEq

@[expose] public section

noncomputable section
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

def IsWittSubspaceLtPred42 (s g ρ matrix_linear_le_lem_1332 : ℕ) : ℕ := Nat.log 2 (100 * matrix_linear_le_lem_1332 * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s) + 1

theorem witt_subspace_lt_lem_12 (s g ρ matrix_linear_le_lem_1332 : ℕ) :
    100 * matrix_linear_le_lem_1332 * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ IsWittSubspaceLtPred42 s g ρ matrix_linear_le_lem_1332 :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem witt_subspace_prop_of_witt_prime_lem {γ Φ B : Type} {s A l c W D₀ g ρ m : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (𝒜 : wittSubspaceDef_950 γ Φ B s A)
    (hA : IsWittSubspaceEqPred1530 𝓜 l c W D₀ 𝒜) (κ : γ → ℤ) (hκ : 𝓜.MatrixLinearNs622 κ) (p : ℕ) [Fact p.Prime] {𝒜' : Type}
    [CommRing 𝒜'] (M : WittSubspaceNs1086 ℤ 𝒜' s g ρ Φ B) (hfr : ∀ β i, M.fr β i = 𝓜.fr β i) (witt_subspace_prop_of_mvpoly_poly_lem_138 : M.root = 𝓜.root)
    (h_step_hyp_25648 : ∀ β, M.val_exists_lem β = M.gen (𝓜.absDef_232 β))
    (hχ : ∀ (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p (m + 1) S)
      (Θ : TruncatedWittVector p (m + 1) S), IsUnit (mvpolyPolyDef_454 κ T 𝓜.dl) → zmodDef_250 κ T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜' →+* TruncatedWittVector p (m + 1) S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, mvpolyPolyDef_454 κ T 𝓜.dl * χ (M.gen f) = zmodDef_250 κ T Θ (𝓜.el f))
    (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => m + 1) (f : WittSubspaceNs338 B s A) (κ' : ℕ)
    (hloc : M.IsWittPropPred p (MatrixLinearNs370.AlgClosureLoc6 p) (Int.castRingHom _) l m (D₀ * p ^ m) κ' Q f.1 f.mvpolyPolyIdealDef_196 f.expDef_4
      (f.sumDef_144 l c W * p ^ m)) :
    ∃ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1,
      R ∈ IsSubmoduleAbsLePred p _ _ 1 ((1 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      R ∈ IsSubmoduleAbsLePred p _ _ (Sum.elim 0 1) ((0 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      𝒜.PolynomialRingsNs232 κ p (m + 1) f Q R := by
  obtain ⟨PolynomialRingsNs756, h_step_hyp_34740, h_step_hyp_36194, h_step_hyp_27298⟩ := hloc
  refine ⟨mvpolyPolyDef_796 (D₀ * p ^ m) PolynomialRingsNs756, witt_subspace_mem_of_mvpoly_poly_lem_72 p _ _ PolynomialRingsNs756 h_step_hyp_34740 h_step_hyp_36194 1 1 le_rfl (fun _ => rfl)
    (fun _ => ⟨zero_le_one, le_rfl⟩), witt_subspace_mem_of_mvpoly_poly_lem_72 p _ _ PolynomialRingsNs756 h_step_hyp_34740 h_step_hyp_36194 (Sum.elim 0 1) 0 zero_le_one
    (fun _ => rfl) (fun _ => ⟨zero_le_one, le_rfl⟩), ?_⟩
  intro S _ _ x Θ Y Z β hD hW hY IsConvexMeasureExistsPred82 hβ
  have hD0 : IsUnit (mvpolyPolyDef_454 κ (fun v => (x v).coeff 0) 𝒜.D) := by rwa [← coeff_eq_of_witt_mvpoly_lem_22]
  obtain ⟨hu0, core_arithmetic_eq_zero_lem_46⟩ := hA.2.2.2.2 κ S (fun v => (x v).coeff 0) (Θ.coeff 0)
  obtain ⟨h_step_hyp_31108, hx0⟩ := hu0.1 hD0
  obtain ⟨IsCoreArithmeticLePred400, polynomialRingsDef_1182, coreArithmeticDef_2008, h_step_hyp_18516, h_step_hyp_2984, IsMatrixLinearEqZeroPred8⟩ := core_arithmetic_eq_zero_lem_46 f
  have h_prod_ne_zero_hyp_6 : zmodDef_250 κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) 𝓜.W = 0 := by
    have h := hW 0 (Nat.succ_pos m)
    rw [coeff_eq_of_witt_mvpoly_lem_20, hA.2.1, mvpoly_poly_eq_lem_1184, WittVector.zero_coeff] at h
    exact h
  have h_step_hyp_24056 : IsUnit (mvpolyPolyDef_454 κ (fun v => WittVector.truncate (m + 1) (x v)) 𝒜.D) := by
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_22]
    exact witt_prop_of_coeff_lem_6 (K := MatrixLinearNs370.AlgClosureLoc6 p) m hD
  obtain ⟨hut, hft⟩ := hA.2.2.2.2 κ (TruncatedWittVector p (m + 1) S) (fun v => WittVector.truncate (m + 1) (x v))
    (WittVector.truncate (m + 1) Θ)
  obtain ⟨h_val_hyp_70, -⟩ := hut.1 h_step_hyp_24056
  obtain ⟨-, -, -, -, IsMatrixLinearEqPred602, h_eq_hyp_5176⟩ := hft f
  have h_prod_eq_hyp_8 : zmodDef_250 κ (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ) 𝓜.W = 0 := by
    have h := witt_eq_lem_152 hW
    rw [witt_subspace_eq_of_mvpoly_poly_lem_356, map_zero, hA.2.1, mvpoly_poly_eq_lem_1184] at h
    exact h
  obtain ⟨χ, h_step_hyp_45468, h_step_hyp_20576⟩ := hχ S (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ)
    h_val_hyp_70 h_prod_eq_hyp_8
  have hG : ∀ a, mvpolyPolyDef_454 κ (fun i => (x (.inl i)).coeff 0) 𝓜.dl * (χ (M.gen a)).coeff 0 =
      zmodDef_250 κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (𝓜.el a) := by
    intro a
    have h := congrArg (fun y => TruncatedWittVector.coeff 0 y) (h_step_hyp_20576 a)
    simp only [coeff_eq_of_witt_lem_86] at h
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_22 (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) 𝓜.dl,
      ← witt_subspace_eq_of_mvpoly_poly_lem_356 (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) Θ (𝓜.el a), witt_coeff_eq_lem_112,
      witt_coeff_eq_lem_112, coeff_eq_of_witt_mvpoly_lem_22, coeff_eq_of_witt_mvpoly_lem_20] at h
    exact h
  obtain ⟨-, hinv, -⟩ := hκ S (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (fun a => (χ (M.gen a)).coeff 0) h_step_hyp_31108 h_prod_ne_zero_hyp_6 hG
  have h_mem_hyp_2608 : ∀ i, mvpolyPolyDef_454 κ (fun v => (x v).coeff 0) 𝒜.D * Y i =
      zmodDef_250 κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.y f i) := by
    intro i
    have h := hY i
    rwa [coeff_eq_of_witt_mvpoly_lem_22, coeff_eq_of_witt_mvpoly_lem_20] at h
  have h_diff_hyp : ∀ i, mvpolyPolyDef_454 κ (fun v => (x v).coeff 0) 𝒜.D * (Z i).coeff 0 =
      zmodDef_250 κ (fun v => (x v).coeff 0) (zmodDef_250 κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.mvpolyPolyDef_720 f i)) (𝒜.submoduleDef_176 f i) := by
    intro i
    have h := IsConvexMeasureExistsPred82 i 0 (Nat.succ_pos m)
    rwa [WittVector.mul_coeff_zero, coeff_eq_of_witt_mvpoly_lem_22, coeff_eq_of_witt_mvpoly_lem_20, coeff_eq_of_witt_mvpoly_lem_20] at h
  have h_le_hyp_1566 : (Z none).coeff 0 = (x (.inr (f, false))).coeff 0 := by
    have h := h_diff_hyp none
    rw [(hA.2.2.1 f).2, poly_eq_zero_lem_38] at h
    exact witt_subspace_eq_lem_3106 hD0 h h_step_hyp_2984
  have h_step_hyp_32108 : Y (.inr (.inl ())) = (x (.inr (f, true))).coeff 0 := witt_subspace_eq_lem_3106 hD0 (h_mem_hyp_2608 _) polynomialRingsDef_1182
  have h_step_hyp_52078 : ∀ a, Y (.inl a) = (x (.inr (f, true))).coeff 0 * (χ (M.gen a)).coeff 0 :=
    fun a => witt_subspace_eq_lem_2252 hD0 h_step_hyp_31108 (h_mem_hyp_2608 _) (IsCoreArithmeticLePred400 a) (hG a)
  have h_ne_zero_hyp_1696 : (x (.inr (f, true))).coeff 0 ^ D₀ * (x (.inr (f, false))).coeff 0 ^ f.sumDef_144 l c W * β =
      (χ (M.gen (𝓜.absDef_232 f.1))).coeff 0 ^ l := by
    have h := hβ
    rw [coeff_eq_of_witt_mvpoly_lem_22, coeff_eq_of_witt_mvpoly_lem_20] at h
    exact witt_subspace_eq_lem_822 hD0 h_step_hyp_31108 h h_step_hyp_18516 (hG _)
  have ht : ∀ i, Y (.inr (.inr i)) * (Z (some i)).coeff 0 = (Z none).coeff 0 ^ f.expDef_4 := by
    intro i
    have hz := h_diff_hyp (some i)
    rw [(hA.2.2.2.1 f i).2, mvpoly_poly_eq_lem_1184] at hz
    rw [h_le_hyp_1566]
    exact witt_subspace_eq_lem_2254 (by omega) hD0 h_step_hyp_31108 (hx0 _) (h_mem_hyp_2608 _) (coreArithmeticDef_2008 i) hz (IsMatrixLinearEqZeroPred8 i _) (hG _) (hG _)
      (hinv _).1
  have h_eq_hyp_2662 : WittVector.truncate (m + 1) (Z none) = WittVector.truncate (m + 1) (x (.inr (f, false))) := by
    have h := witt_eq_lem_152 (IsConvexMeasureExistsPred82 none)
    rw [(hA.2.2.1 f).2, poly_eq_zero_lem_38, map_mul, witt_subspace_eq_of_mvpoly_poly_lem_22, witt_subspace_eq_of_mvpoly_poly_lem_356, map_zero] at h
    exact witt_subspace_eq_lem_3106 h_step_hyp_24056 h IsMatrixLinearEqPred602
  have hd : ∀ i, χ (M.gen (M.fr f.1 i)) * WittVector.truncate (m + 1) (Z none) ^ (-f.mvpolyPolyIdealDef_196 i).toNat =
      WittVector.truncate (m + 1) (Z none ^ (f.mvpolyPolyIdealDef_196 i).toNat * Z (some i)) := by
    intro i
    have h := witt_eq_lem_152 (IsConvexMeasureExistsPred82 (some i))
    rw [(hA.2.2.2.1 f i).2, map_mul, witt_subspace_eq_of_mvpoly_poly_lem_22, witt_subspace_eq_of_mvpoly_poly_lem_356, witt_subspace_eq_of_mvpoly_poly_lem_356, mvpoly_poly_eq_lem_1184] at h
    rw [hfr, map_mul, map_pow, h_eq_hyp_2662]
    exact witt_subspace_eq_lem_3340 h_step_hyp_24056 h_val_hyp_70 h (h_eq_hyp_5176 i _) (h_step_hyp_20576 _)
  have hσ : ∀ c, χ (algebraMap ℤ 𝒜' c) = WittVector.truncate (m + 1)
      (WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) ((Int.castRingHom (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) c)) :=
    fun c => by simp
  have h_eq_hyp_1326 := h_step_hyp_27298 S χ (Z none) (fun i => Z (some i)) (fun i => Y (.inr (.inr i))) hσ (h_le_hyp_1566 ▸ hx0 _) ht hd
  have hQx : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q :=
    witt_subspace_eq_of_coeff_lem_2 (fun i j hj => by rw [witt_subspace_prop_of_mvpoly_poly_lem_138, hfr, h_step_hyp_45468, witt_coeff_eq_lem_116 _ hj]) Q
  rw [hQx, h_step_hyp_25648, h_le_hyp_1566] at h_eq_hyp_1326
  have h_witt_teichmuller_eq_hyp : (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 = (x (.inr (f, true))).coeff 0 := by
    rw [WittVector.teichmuller_coeff_zero, h_step_hyp_32108]
  have hR : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) (mvpolyPolyDef_796 (D₀ * p ^ m) PolynomialRingsNs756) =
      (x (.inr (f, true))).coeff 0 ^ (D₀ * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0)
        (wittDef_70 p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))) PolynomialRingsNs756 := by
    simp only [ev]
    rw [witt_subspace_eq_of_mvpoly_poly_lem_404 (D₀ * p ^ m) PolynomialRingsNs756 h_step_hyp_34740 _ (fun a => (χ (M.gen a)).coeff 0)
      (wittDef_70 p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))]
    · exact congrArg (· * _) (congrArg (· ^ (D₀ * p ^ m)) h_witt_teichmuller_eq_hyp)
    · rintro (a | ⟨o, j⟩ | i)
      · show (WittVector.teichmuller p (Y (.inl a))).coeff 0 =
          (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 * (χ (M.gen a)).coeff 0
        rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, h_step_hyp_32108, h_step_hyp_52078]
      · cases o <;> rfl
      · show (WittVector.teichmuller p (Y (.inr (.inr i)))).coeff 0 = Y (.inr (.inr i))
        rw [WittVector.teichmuller_coeff_zero]
  rw [hR, Nat.add_sub_cancel]
  exact witt_subspace_eq_lem_422 (hx0 _) h_eq_hyp_1326 h_ne_zero_hyp_1696

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

theorem Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.witt_subspace_eq_lem_2012 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsPrimeEqPred106 := by
  intro hU h_step_hyp_57816 γ Φ B _ _ _ s 𝓜 hs
  obtain ⟨g, -, hUg⟩ := hU γ Φ B s 𝓜
  set c' := IsWittSubspaceLtPred42 s g 𝓜.W.natDegree (Fintype.card B)
  have hc' : 1 ≤ c' := by
    show 1 ≤ IsWittSubspaceLtPred42 s g 𝓜.W.natDegree (Fintype.card B)
    unfold IsWittSubspaceLtPred42
    omega
  refine ⟨4 * c', 27 * g * s ^ 2 * (4 * c'), by omega, fun l A 𝒜 hA κ hκ p _ hp h_eq_hyp_6110 => ?_⟩
  obtain ⟨𝒜', _, M, hfr, witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_25648, hχ⟩ := hUg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_24324, h_mem_hyp_2912⟩ := h_step_hyp_57816 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    (witt_subspace_lt_lem_12 _ _ _ _)
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : WittSubspaceNs338 B s A, ∃ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ IsSubmoduleAbsLePred p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ IsSubmoduleAbsLePred p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.PolynomialRingsNs232 κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.IsWittPropPred p (MatrixLinearNs370.AlgClosureLoc6 p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.mvpolyPolyIdealDef_196
        f.expDef_4 (f.sumDef_144 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have h_step_hyp_43844 : f.expDef_4 = 0 := by simp [WittSubspaceNs338.expDef_4, hk]
        by_cases he : f.mvpolyPolyIdealDef_196 = 0
        · have hN : f.sumDef_144 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [WittSubspaceNs338.sumDef_144, hk,      he]
          rw [h_step_hyp_43844, hN, zero_mul, he]
          exact (h_mem_hyp_2912 f.1).1
        · have hN : f.sumDef_144 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.mvpolyPolyIdealDef_196 i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [WittSubspaceNs338.sumDef_144, hk,      he]
          rw [h_step_hyp_43844, hN]
          refine (h_mem_hyp_2912 f.1).2.1 f.mvpolyPolyIdealDef_196 ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast h_eq_hyp_6110
          rw [abs_lt]
          simp only [WittSubspaceNs338.mvpolyPolyIdealDef_196]
          constructor <;> linarith [hb.1,   hb.2]
      · have h_step_hyp_43844 : f.expDef_4 = 1 := by simp [WittSubspaceNs338.expDef_4, hk]
        have hN : f.sumDef_144 l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [WittSubspaceNs338.sumDef_144, hk]
        rw [h_step_hyp_43844, hN]
        exact (h_mem_hyp_2912 f.1).2.2 f.mvpolyPolyIdealDef_196
    obtain ⟨R, h1, h2, h3⟩ := witt_subspace_prop_of_witt_prime_lem 𝓜 𝒜 hA κ hκ p M hfr witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_25648 (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff matrix_linear_eq_lem_7668.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff matrix_linear_eq_lem_7668.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, h_ne_zero_hyp_604, ?_, hR⟩
  refine supp_iff_lem_50.2 fun e he => (supp_iff_lem_50.1 h_step_hyp_24324 e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith
