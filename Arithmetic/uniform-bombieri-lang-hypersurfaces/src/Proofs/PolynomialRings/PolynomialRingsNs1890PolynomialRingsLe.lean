import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20
import Proofs.PolynomialRings.GCoeffSumMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs1890

open MvPolynomial AbelianHeightsNs446.G AbelianHeightsNs446.E

lemma polynomial_rings_le_lem_382 (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 77 ≤ 2 ^ δ := by
  have hL : 10 ≤ Nat.log 2 δ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hδ)
  have hlt : δ < 2 ^ (Nat.log 2 δ).succ := Nat.lt_pow_succ_log_self (by norm_num) δ
  have hle : 2 ^ Nat.log 2 δ ≤ δ := Nat.pow_log_le_self 2 (by omega)
  have key : ∀ L : ℕ, 10 ≤ L → 77 * (L + 1) ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  calc δ ^ 77 ≤ (2 ^ (Nat.log 2 δ).succ) ^ 77 := Nat.pow_le_pow_left hlt.le 77
    _ = 2 ^ (77 * (Nat.log 2 δ + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 ^ Nat.log 2 δ) := Nat.pow_le_pow_right (by norm_num) (key _ hL)
    _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hle

lemma polynomial_rings_le_lem_970 (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 ^ δ := by
  have h1 : δ ^ 14 + 2 ≤ 2 * δ ^ 14 := by
    have : 2 ≤ δ ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  have h2 : δ ^ 62 + 2 ≤ 2 * δ ^ 62 := by
    have : 2 ≤ δ ^ 62 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  calc 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 * ((2 * δ ^ 14) * (2 * δ ^ 62)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = 8 * δ ^ 76 := by ring
    _ ≤ δ * δ ^ 76 := Nat.mul_le_mul_right _ (by omega)
    _ = δ ^ 77 := by ring
    _ ≤ 2 ^ δ := polynomial_rings_le_lem_382 δ hδ

lemma polynomial_rings_le_lem_540 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ ≤ 2 ^ (δ ^ 2) := by
  calc 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ = (2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2))) ^ δ := by
        rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (2 ^ δ) ^ δ := Nat.pow_le_pow_left (polynomial_rings_le_lem_970 δ hδ) δ
    _ = 2 ^ (δ ^ 2) := by rw [← pow_mul, sq]

lemma polynomial_rings_le_lem_1160 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) ≤ 2 ^ (δ ^ 2) := by
  refine le_trans ?_ (polynomial_rings_le_lem_540 δ hδ)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_pow]
  exact Nat.le_self_pow (by omega) _

def CoreArithmeticNs228 {F : Type} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvpolyPolyStruct20) : Prop :=
  z ≤ 10 ∧ (∀ i, (lam i).IsHomogeneous 1 ∧ (mu i).IsHomogeneous 1) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i) ∧
    (∀ i, aeval ξ (lam i) = x i) ∧
    ∀ j : Fin 10, z ≤ j.val → CombinatoricsGraphNs888 j (m j) ∧ (m j).totalDegree ≤ δ ∧ aeval ξ (m j) = 0 ∧
      aeval ξ (pderiv j (m j)) ≠ 0

def ArtinGaloisNs2462 (z A MatrixLinearNs540 : ℕ) (lam mu m : Fin 10 → MvpolyPolyStruct20) : Prop :=
  (∀ i, mvpolyPolySuppDef_6 (lam i) ≤ A ∧ mvpolyPolySuppDef_6 (mu i) ≤ A) ∧ ∀ j : Fin 10, z ≤ j.val → mvpolyPolySuppDef_6 (m j) ≤ MatrixLinearNs540

lemma polynomial_rings_prop_lem_1572 {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → MvpolyPolyStruct20} (h : IsMvpolyPolyPropPred234 x z δ ξ lam mu m) : CoreArithmeticNs228 x z δ ξ lam mu m := by
  obtain ⟨hz, ⟨hl, hm, hi1, norm_le_lem_352⟩, hx, hT, core_arithmetic_eq_lem_15176⟩ := h
  exact ⟨hz, fun i => ⟨(hl i).1, (hm i).1⟩, hi1, norm_le_lem_352, hx, fun j hj =>
    ⟨(hT j hj).1, (hT j hj).2.1, (core_arithmetic_eq_lem_15176 j hj).1, (core_arithmetic_eq_lem_15176 j hj).2⟩⟩

lemma polynomial_rings_prop_lem_1630 {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → MvpolyPolyStruct20} (h : CoreArithmeticNs228 x z δ ξ lam mu m) (hn : ArtinGaloisNs2462 z (2 ^ (δ ^ 2)) (2 ^ (δ ^ 2)) lam mu m) :
    IsMvpolyPolyPropPred234 x z δ ξ lam mu m := by
  obtain ⟨hz, hh, hi1, norm_le_lem_352, hx, hj⟩ := h
  exact ⟨hz, ⟨fun i => ⟨(hh i).1, (hn.1 i).1⟩, fun i => ⟨(hh i).2, (hn.1 i).2⟩, hi1, norm_le_lem_352⟩, hx,
    fun j h_step_hyp_16642 => ⟨(hj j h_step_hyp_16642).1, (hj j h_step_hyp_16642).2.1, hn.2 j h_step_hyp_16642⟩,
    fun j h_step_hyp_16642 => ⟨(hj j h_step_hyp_16642).2.2.1, (hj j h_step_hyp_16642).2.2.2⟩⟩

lemma polynomial_rings_eq_lem_4844 (h1b : IsMvpolyPolyTotDegLePred10) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (IsMvpolyPolyLtPred6 j c) (wittSubspaceDef_454 j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma polynomial_rings_eq_lem_7248 (h1b : IsMvpolyPolyTotDegLePred10) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (wittSubspaceDef_454 j c) (IsMvpolyPolyLtPred6 j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma polynomial_rings_eq_lem_2632 {F : Type} [Field F] (h1b : IsMvpolyPolyTotDegLePred10) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : MvpolyPolyStruct20) :
    aeval (abelianHeightsDef_824 j c ξ) (bind₁ (wittSubspaceDef_454 j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have e : (fun i => aeval (abelianHeightsDef_824 j c ξ) (wittSubspaceDef_454 j c i)) = ξ := by
    funext i
    have e1 : aeval (abelianHeightsDef_824 j c ξ) (wittSubspaceDef_454 j c i) = aeval ξ (bind₁ (IsMvpolyPolyLtPred6 j c) (wittSubspaceDef_454 j c i)) := by
      rw [aeval_bind₁]; rfl
    rw [e1, polynomial_rings_eq_lem_4844 h1b j c b hb i, aeval_X]
  rw [e]

lemma polynomial_rings_prop_lem_1150 (f : Fin 10 → MvpolyPolyStruct20) (hf : ∀ i, (f i).IsHomogeneous 1) (P : MvpolyPolyStruct20) (hP : P.IsHomogeneous 1) :
    (bind₁ f P).IsHomogeneous 1 := by
  have := hP.aeval (g := f) hf
  simpa using this

lemma polynomial_rings_eq_lem_5694 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (wittSubspaceDef_454 j c i).IsHomogeneous 1 := by
  unfold wittSubspaceDef_454
  split_ifs
  · exact (isHomogeneous_X ℤ i).add (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma polynomial_rings_lt_lem_260 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (IsMvpolyPolyLtPred6 j c i).IsHomogeneous 1 := by
  unfold IsMvpolyPolyLtPred6
  split_ifs
  · exact (isHomogeneous_X ℤ i).sub (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma polynomial_rings_prop_lem_530 {F : Type} [Field F] (h1b : IsMvpolyPolyTotDegLePred10) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → MvpolyPolyStruct20} (h : CoreArithmeticNs228 x z δ ξ lam mu m) (ideal_zmod_eventually_lem : Fin 10) (hj0 : ideal_zmod_eventually_lem.val < z)
    (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    CoreArithmeticNs228 x z δ (abelianHeightsDef_824 ideal_zmod_eventually_lem c ξ) (abelianHeightsDef_584 ideal_zmod_eventually_lem c lam) (abelianHeightsDef_480 ideal_zmod_eventually_lem c mu) (abelianHeightsDef_584 ideal_zmod_eventually_lem c m) := by
  obtain ⟨hz, hh, hi1, norm_le_lem_352, hx, hj⟩ := h
  refine ⟨hz, fun i => ⟨polynomial_rings_prop_lem_1150 _ (polynomial_rings_eq_lem_5694 ideal_zmod_eventually_lem c) _ (hh i).1,
    polynomial_rings_prop_lem_1150 _ (fun k => (hh k).2) _ (polynomial_rings_lt_lem_260 ideal_zmod_eventually_lem c i)⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [abelianHeightsDef_480]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (abelianHeightsDef_584 ideal_zmod_eventually_lem c lam) (mu k)) = wittSubspaceDef_454 ideal_zmod_eventually_lem c := by
      funext k
      show bind₁ (fun i' => bind₁ (wittSubspaceDef_454 ideal_zmod_eventually_lem c) (lam i')) (mu k) = _
      rw [← bind₁_bind₁, hi1 k, bind₁_X_right]
    rw [e, polynomial_rings_eq_lem_7248 h1b ideal_zmod_eventually_lem c b hb i]
  · intro i
    simp only [abelianHeightsDef_584]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (abelianHeightsDef_480 ideal_zmod_eventually_lem c mu) (wittSubspaceDef_454 ideal_zmod_eventually_lem c k)) = mu := by
      funext k
      show bind₁ (fun i' => bind₁ mu (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i')) (wittSubspaceDef_454 ideal_zmod_eventually_lem c k) = mu k
      rw [← bind₁_bind₁, polynomial_rings_eq_lem_4844 h1b ideal_zmod_eventually_lem c b hb k, bind₁_X_right]
    rw [e, norm_le_lem_352 i]
  · intro i
    simp only [abelianHeightsDef_584]
    rw [polynomial_rings_eq_lem_2632 h1b ideal_zmod_eventually_lem c b hb, hx i]
  · intro j h_step_hyp_16642
    obtain ⟨hL, hd, h0, hp⟩ := hj j h_step_hyp_16642
    have hlt : ideal_zmod_eventually_lem < j := by rw [Fin.lt_def]; omega
    have E := h1b 10 ideal_zmod_eventually_lem c b hb (m j)
    refine ⟨⟨(E.2.2.2.2.2.2 j hlt).1 hL.1, ?_⟩, ?_, ?_, ?_⟩
    · simp only [abelianHeightsDef_584]; rw [E.1]; exact hL.2
    · simp only [abelianHeightsDef_584]; rw [E.1]; exact hd
    · simp only [abelianHeightsDef_584]; rw [polynomial_rings_eq_lem_2632 h1b ideal_zmod_eventually_lem c b hb, h0]
    · simp only [abelianHeightsDef_584]; rw [(E.2.2.2.2.2.2 j hlt).2, polynomial_rings_eq_lem_2632 h1b ideal_zmod_eventually_lem c b hb]; exact hp

lemma polynomial_rings_eq_lem_3830 (i : Fin 10) : mvpolyPolySuppDef_6 (X i : MvpolyPolyStruct20) = 1 := by
  have := AbelianHeightsNs446.G.ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116 (σ := Fin 10) (Finsupp.single i 1) 1
  simpa [X] using this

lemma polynomial_rings_prop_lem_1820 {F : Type} [Field F] (h1b : IsMvpolyPolyTotDegLePred10) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → MvpolyPolyStruct20} (h : CoreArithmeticNs228 x z δ ξ lam mu m) (A MatrixLinearNs540 : ℕ) (hA : 1 ≤ A)
    (hn : ArtinGaloisNs2462 z A MatrixLinearNs540 lam mu m) (ideal_zmod_eventually_lem : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    ArtinGaloisNs2462 z (A * (b + 1)) (MatrixLinearNs540 * (b + 1) ^ δ) (abelianHeightsDef_584 ideal_zmod_eventually_lem c lam) (abelianHeightsDef_480 ideal_zmod_eventually_lem c mu) (abelianHeightsDef_584 ideal_zmod_eventually_lem c m) := by
  obtain ⟨hz, hh, hi1, norm_le_lem_352, hx, hj⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, fun j h_step_hyp_16642 => ?_⟩
  · simp only [abelianHeightsDef_584]
    have E := (h1b 10 ideal_zmod_eventually_lem c b hb (lam i)).2.2.1
    refine E.trans ?_
    apply Nat.mul_le_mul (hn.1 i).1
    calc (b + 1) ^ (lam i).totalDegree ≤ (b + 1) ^ 1 :=
          Nat.pow_le_pow_right (by omega) (hh i).1.totalDegree_le
      _ = b + 1 := pow_one _
  · simp only [abelianHeightsDef_480]
    have E := (AbelianHeightsNs446.G.supp_coeff_sum_mem_lem_48 (Fin 10) (Fin 10) (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i) mu).1 A hA
      (fun k => (hn.1 k).2)
    refine E.trans ?_
    have hs : mvpolyPolySuppDef_6 (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i) ≤ b + 1 := by
      have E2 := (h1b 10 ideal_zmod_eventually_lem c b hb (X i)).2.2.2.1
      rw [bind₁_X_right, polynomial_rings_eq_lem_3830, totalDegree_X, one_mul, pow_one] at E2
      exact E2
    have IsPolyCoeffNatDegLePred6 : A ^ (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i).totalDegree ≤ A := by
      calc A ^ (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i).totalDegree ≤ A ^ 1 :=
            Nat.pow_le_pow_right hA (polynomial_rings_lt_lem_260 ideal_zmod_eventually_lem c i).totalDegree_le
        _ = A := pow_one _
    calc mvpolyPolySuppDef_6 (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i) * A ^ (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i).totalDegree ≤ (b + 1) * A :=
          Nat.mul_le_mul hs IsPolyCoeffNatDegLePred6
      _ = A * (b + 1) := mul_comm _ _
  · simp only [abelianHeightsDef_584]
    have E := (h1b 10 ideal_zmod_eventually_lem c b hb (m j)).2.2.1
    refine E.trans ?_
    exact Nat.mul_le_mul (hn.2 j h_step_hyp_16642) (Nat.pow_le_pow_right (by omega) (hj j h_step_hyp_16642).2.1)

lemma abs_le_lem_1234 {z A MatrixLinearNs540 A' h_step_hyp_40862 : ℕ} {lam mu m : Fin 10 → MvpolyPolyStruct20} (h : ArtinGaloisNs2462 z A MatrixLinearNs540 lam mu m)
    (hA : A ≤ A') (hB : MatrixLinearNs540 ≤ h_step_hyp_40862) : ArtinGaloisNs2462 z A' h_step_hyp_40862 lam mu m :=
  ⟨fun i => ⟨(h.1 i).1.trans hA, (h.1 i).2.trans hA⟩, fun j hj => (h.2 j hj).trans hB⟩

end AbelianHeightsNs446.X.PolynomialRingsNs1890

namespace AbelianHeightsNs446.X

open MvPolynomial AbelianHeightsNs446.G AbelianHeightsNs446.E

theorem polynomial_rings_eq_lem_3866 (h1b : IsMvpolyPolyTotDegLePred10) : PureShimura := by
  intro F _ _ x z δ ξ lam mu m hδ hS hlm hm mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 c1 c2 hj1 hj2 hc1 norm_le_lem_26
  have hpre := PolynomialRingsNs1890.polynomial_rings_prop_lem_1572 hS
  have core_arithmetic_le_lem_1142 : PolynomialRingsNs1890.ArtinGaloisNs2462 z (2 ^ δ) (2 ^ δ) lam mu m := ⟨hlm, hm⟩
  have hA : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have h_eq_hyp_2452 := PolynomialRingsNs1890.polynomial_rings_prop_lem_530 h1b hpre mvpolyPolyDef_950 hj1 c1 _ hc1
  have hn1 := PolynomialRingsNs1890.polynomial_rings_prop_lem_1820 h1b hpre _ _ hA core_arithmetic_le_lem_1142 mvpolyPolyDef_950 c1 _ hc1
  have hA1 : 1 ≤ 2 ^ δ * (δ ^ 14 + 1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_eq_hyp_7118 := PolynomialRingsNs1890.polynomial_rings_prop_lem_530 h1b h_eq_hyp_2452 core_arithmetic_eq_lem_9840 hj2 c2 _ norm_le_lem_26
  have hn2 := PolynomialRingsNs1890.polynomial_rings_prop_lem_1820 h1b h_eq_hyp_2452 _ _ hA1 hn1 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26
  have mvpoly_poly_le_lem_86 := PolynomialRingsNs1890.polynomial_rings_le_lem_540 δ hδ
  have matrixLinearDef_486 := PolynomialRingsNs1890.polynomial_rings_le_lem_1160 δ hδ
  have hb1 : 1 ≤ (δ ^ 62 + 2) ^ δ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb2 : 1 ≤ δ ^ 62 + 2 := by omega
  refine ⟨PolynomialRingsNs1890.polynomial_rings_prop_lem_1630 h_eq_hyp_2452 (PolynomialRingsNs1890.abs_le_lem_1234 hn1 ?_ ?_),
    PolynomialRingsNs1890.polynomial_rings_prop_lem_1630 h_eq_hyp_7118 (PolynomialRingsNs1890.abs_le_lem_1234 hn2 ?_ ?_)⟩
  · refine le_trans ?_ matrixLinearDef_486
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) = 2 ^ δ * (δ ^ 14 + 2) * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) := Nat.mul_le_mul_left _ hb2
  · refine le_trans ?_ mvpoly_poly_le_lem_86
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) ^ δ = 2 ^ δ * (δ ^ 14 + 2) ^ δ * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ := Nat.mul_le_mul_left _ hb1
  · refine le_trans (le_of_eq ?_) matrixLinearDef_486; ring
  · refine le_trans (le_of_eq ?_) mvpoly_poly_le_lem_86; ring

end AbelianHeightsNs446.X
