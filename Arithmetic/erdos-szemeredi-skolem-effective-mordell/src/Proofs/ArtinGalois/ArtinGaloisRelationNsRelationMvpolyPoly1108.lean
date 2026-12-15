module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphDegreeDegreesMvpolyPolyTot
public import Proofs.PolynomialRings.ArtinGaloisNs1996MatrixLinearIff

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.PolynomialRingsLinearNs Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.CombinatoricsGraphDegreesNs Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.ArtinGaloisNs1996

section WittSubspaceWeightNs6
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ}
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (coreArithmeticDef_926 : γ → k)

def mvpolyPolyDef_1108 (IsHasSumEqPred : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Option (Fin s → σ ⊕ Fin r) → MvPolynomial (Option (Fin s)) k :=
  fun o => Option.elim o (IsMvpolyPolySumNeZeroPred6 𝒮 coreArithmeticDef_926 IsHasSumEqPred I l) fun I' => mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I'

def mvpolyPolyDef_642 (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k := mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {S : Type} [CommRing S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (p : MvPolynomial (Option (Fin s)) k) :
    (optionEquivLeft k (Fin s) p).eval₂ (aeval t).toRingHom ϑ = aeval (core_arithmetic_nonempty_lem t ϑ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases n with
    | none => simp [optionEquivLeft_X_none, core_arithmetic_nonempty_lem]
    | some i => simp [optionEquivLeft_X_some, core_arithmetic_nonempty_lem]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem poly_eq_of_mvpoly_lem_46 (ϑ : MvpolyPolyStruct124 k s) (p : MvPolynomial (Option (Fin s)) k) :
    Polynomial.aeval ϑ (optionEquivLeft k (Fin s) p) = aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) p := by
  have mvpoly_poly_coeff_eq_lem_106 : algebraMap (MvPolynomial (Fin s) k) (MvpolyPolyStruct124 k s) = (aeval IsMvpolyPolyExistsPred306).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => by simp [IsMvpolyPolyExistsPred306])
    simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) (MvpolyPolyStruct124 k s)]
  rw [Polynomial.aeval_def, mvpoly_poly_coeff_eq_lem_106, polynomial_rings_eq_of_mvpoly_poly_lem_666]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem artin_galois_eq_of_mvpoly_poly_lem_194 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    optionEquivLeft k (Fin s) (subst coreArithmeticDef_926 h) =
      h.map (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (coreArithmeticDef_926 g)) X)) := by
  have hc : (optionEquivLeft k (Fin s)).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (coreArithmeticDef_926 g)) (fun i => X (some i)))) =
      Polynomial.C.comp (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (coreArithmeticDef_926 g)) X)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) (fun i => ?_)
    cases i <;> simp [optionEquivLeft_C, optionEquivLeft_X_some]
  have := Polynomial.hom_eval₂ h
    (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (coreArithmeticDef_926 g)) (fun i => X (some i))))
    (optionEquivLeft k (Fin s)).toRingHom (X none)
  simp only [subst]
  rw [show (optionEquivLeft k (Fin s)) _ = (optionEquivLeft k (Fin s)).toRingHom _ from rfl, this, hc]
  simp [optionEquivLeft_X_none, Polynomial.map]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem nat_deg_le_lem_194 : (optionEquivLeft k (Fin s) (subst coreArithmeticDef_926 𝒮.W)).Monic := by
  rw [artin_galois_eq_of_mvpoly_poly_lem_194]
  exact 𝒮.monic.map _

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem poly_nat_deg_le_lem_14 : (optionEquivLeft k (Fin s) (subst coreArithmeticDef_926 𝒮.W)).natDegree ≤ 𝒮.W.natDegree := by
  rw [artin_galois_eq_of_mvpoly_poly_lem_194]
  exact Polynomial.natDegree_map_le

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem mvpoly_poly_inj_eq_lem_4 : AlgebraicIndependent k (IsMvpolyPolyExistsPred306 : Fin s → MvpolyPolyStruct124 k s) := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (MvpolyPolyStruct124 k s)) := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) k)
      (FractionRing (MvPolynomial (Fin s) k)) (MvpolyPolyStruct124 k s), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) k)) (MvpolyPolyStruct124 k s)).injective.comp
      (IsFractionRing.injective _ _)
  have h := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
  have he : (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (MvpolyPolyStruct124 k s)) ∘ X = IsMvpolyPolyExistsPred306 := by
    funext i
    simp [IsMvpolyPolyExistsPred306]
  rwa [he] at h

theorem polynomial_rings_le_lem_54 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (b : ℕ) : b ≤ G b ∧ b * b ≤ G b := by
  have h1 : 1 ≤ a + b + 2 := by omega
  have h2 : 2 ≤ (a + 10) ^ 2 := by nlinarith
  have hsq : b * b ≤ (a + b + 2) ^ 2 := by nlinarith
  have hp : (a + b + 2) ^ 2 ≤ coreArithmeticDef_1626 a b := Nat.pow_le_pow_right h1 h2
  refine ⟨?_, hsq.trans (hp.trans (hG.2 b))⟩
  have : b ≤ (a + b + 2) ^ 2 := by nlinarith
  exact this.trans (hp.trans (hG.2 b))

theorem artin_galois_le_lem_3438 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') (g : ℕ) : g * G (coreArithmeticDef_1626 a g) ≤ G' g := by
  have hF := hS.1
  have hmono : Monotone fun n => G^[n] g := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (polynomial_rings_le_lem_54 hF _).1
  have h1 : coreArithmeticDef_1626 a g ≤ G g := hF.2 g
  have h2 : G (coreArithmeticDef_1626 a g) ≤ G (G g) := hF.1 h1
  have h3 : g ≤ G (G g) := (polynomial_rings_le_lem_54 hF g).1.trans (polynomial_rings_le_lem_54 hF (G g)).1
  have h4 : G (G g) * G (G g) ≤ G (G (G g)) := (polynomial_rings_le_lem_54 hF _).2
  have h5 : G (G (G g)) ≤ G' g := by
    have : G^[3] g ≤ G^[9] g := hmono (by norm_num)
    exact this.trans (hS.2 g)
  calc g * G (coreArithmeticDef_1626 a g) ≤ G (G g) * G (G g) := Nat.mul_le_mul h3 h2
    _ ≤ G' g := h4.trans h5

theorem tot_deg_le_of_mvpoly_poly_lem_326 {ι R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f p)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem artin_galois_prop_lem_1850 {Ω : Type} [Field Ω] [CharZero Ω] {κ : IntermediateField ℚ Ω} (h : κ.FG) :
    (⊤ : IntermediateField ℚ κ).FG :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr h)

end WittSubspaceWeightNs6

section Relation
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (coreArithmeticDef_926 : γ → k)

theorem artin_galois_prop_of_mvpoly_poly_lem_316 {a : ℕ} {G : ℕ → ℕ} (h_step_hyp_31798 : MatrixLinearNs604 a G) (hLog : MatrixLinearNs2526.PolynomialRingsStruct376)
    (h_step_hyp_15350 : MatrixLinearNs2526.PolynomialRingsStruct130) (h_step_hyp_15928 : MatrixLinearNs2526.PolynomialRingsStruct226) (h_step_hyp_21262 : PolynomialRingsNs1412)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ}
    {g : ℕ} (hg : 𝒮.PolynomialRingsNs10 ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a) (ϑ : MvpolyPolyStruct124 k s)
    (hW : aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (subst coreArithmeticDef_926 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) ≠ 0) (l : σ ⊕ Fin r) :
    ∃ q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), q.Monic ∧ q.natDegree ≤ G (coreArithmeticDef_1626 a g) ∧
      (∀ n, (q.coeff n).totalDegree ≤ G (coreArithmeticDef_1626 a g)) ∧
      q.eval₂ (aeval fun i => aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 (fun x => D (coreArithmeticDef_926 x)) I l (some i)) /
          aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I)).toRingHom
        (aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 (fun x => D (coreArithmeticDef_926 x)) I l none) /
          aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I)) = 0 := by
  set pt := core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ
  set f : Option (Fin s → σ ⊕ Fin r) → MvpolyPolyStruct124 k s :=
    fun o => aeval pt (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 (fun x => D (coreArithmeticDef_926 x)) I l o) / aeval pt (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) with hf
  have hsa : s ≤ a := by omega
  have h_prod_ne_zero_hyp_6 : subst coreArithmeticDef_926 𝒮.W ≠ 0 := by
    intro h0
    have := (nat_deg_le_lem_194 𝒮 coreArithmeticDef_926).ne_zero
    rw [h0, map_zero] at this
    exact this rfl
  have IsPolyCoeffNatDegLePred6 := fun I' => tot_deg_le_of_mvpoly_poly_lem_278 𝒮 coreArithmeticDef_926 hg hs ha (fun x => D (coreArithmeticDef_926 x)) I' l
  have hP : aeval pt (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ≠ 0 := by
    intro h0; apply hd; simp [mvpolyPolyDef_642, h0]
  have hnum : ∀ o, (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 (fun x => D (coreArithmeticDef_926 x)) I l o).totalDegree ≤ coreArithmeticDef_1626 a g ∧
      aeval pt (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) * f o = aeval pt (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 (fun x => D (coreArithmeticDef_926 x)) I l o) := by
    intro o
    refine ⟨?_, mul_div_cancel₀ _ hd⟩
    cases o with
    | none => exact (IsPolyCoeffNatDegLePred6 I).2.2
    | some I' => exact (IsPolyCoeffNatDegLePred6 I').2.1
  have h_eq_hyp_4880 : (f ∘ some) = fun I' => aeval pt (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I') / aeval pt (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) := by
    funext I'
    simp only [Function.comp, hf, mvpolyPolyDef_1108, mvpolyPolyDef_642, Option.elim, map_mul]
    exact mul_div_mul_left _ _ hP
  have hint := polynomial_rings_eq_lem_3794 𝒮 coreArithmeticDef_926 hLog h_step_hyp_15350 h_step_hyp_15928 h_step_hyp_21262 hfg D ϑ hW I hd l
  obtain ⟨q, hq, h_step_hyp_9328, hqc, h_step_hyp_14030⟩ := h_step_hyp_31798 (coreArithmeticDef_1626 a g) s k (MvpolyPolyStruct124 k s) (Fin s → σ ⊕ Fin r) pt (subst coreArithmeticDef_926 𝒮.W)
    (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 (fun x => D (coreArithmeticDef_926 x)) I l) f hsa h_prod_ne_zero_hyp_6 (IsPolyCoeffNatDegLePred6 I).1 hW (IsPolyCoeffNatDegLePred6 I).2.1 hd hnum
    (mvpoly_poly_inj_eq_lem_4 (k := k)) (by rw [h_eq_hyp_4880]; exact hint)
  exact ⟨q, hq, h_step_hyp_9328, hqc, h_step_hyp_14030⟩

theorem mvpoly_poly_nat_deg_eq_lem_30 {a : ℕ} {G G' : ℕ → ℕ} (h_step_hyp_55878 : CoreArithmeticNs24 a G G') (h_step_hyp_31798 : MatrixLinearNs604 a G)
    (hLog : MatrixLinearNs2526.PolynomialRingsStruct376) (h_step_hyp_15350 : MatrixLinearNs2526.PolynomialRingsStruct130) (h_step_hyp_15928 : MatrixLinearNs2526.PolynomialRingsStruct226)
    (h_step_hyp_21262 : PolynomialRingsNs1412) (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k)
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (hg : 𝒮.PolynomialRingsNs10 ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a)
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    ∃ Q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), Q.Monic ∧ Q.natDegree = G' g ∧
      (∀ n, (Q.coeff n).totalDegree ≤ G' g) ∧ ∀ ϑ : MvpolyPolyStruct124 k s,
        aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (subst coreArithmeticDef_926 𝒮.W) = 0 → aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) ≠ 0 →
        Q.eval₂ (aeval fun i => aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 (fun x => D (coreArithmeticDef_926 x)) I l (some i)) /
            aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I)).toRingHom
          (aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 (fun x => D (coreArithmeticDef_926 x)) I l none) /
            aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I)) = 0 := by
  classical
  set IsComplexAnalyticEqPred180 := optionEquivLeft k (Fin s) (subst coreArithmeticDef_926 𝒮.W)
  set roots := (IsComplexAnalyticEqPred180.map (algebraMap (MvPolynomial (Fin s) k) (MvpolyPolyStruct124 k s))).roots.toFinset
  have coeff_ne_zero_of_val_lem : IsComplexAnalyticEqPred180.map (algebraMap (MvPolynomial (Fin s) k) (MvpolyPolyStruct124 k s)) ≠ 0 :=
    ((nat_deg_le_lem_194 𝒮 coreArithmeticDef_926).map _).ne_zero
  have hmem : ∀ ϑ, ϑ ∈ roots ↔ aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (subst coreArithmeticDef_926 𝒮.W) = 0 := by
    intro ϑ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots coeff_ne_zero_of_val_lem, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, poly_eq_of_mvpoly_lem_46]
  have hcard : roots.card ≤ g :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((poly_nat_deg_le_lem_14 𝒮 coreArithmeticDef_926).trans hg.2.1.1)))
  let good : MvpolyPolyStruct124 k s → Prop := fun ϑ =>
    aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (subst coreArithmeticDef_926 𝒮.W) = 0 ∧ aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) ≠ 0
  let primeDef_270 : MvpolyPolyStruct124 k s → Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k) := fun ϑ =>
    if h : good ϑ then Classical.choose
      (artin_galois_prop_of_mvpoly_poly_lem_316 𝒮 coreArithmeticDef_926 h_step_hyp_31798 hLog h_step_hyp_15350 h_step_hyp_15928 h_step_hyp_21262 hfg D hg hs ha ϑ h.1 I h.2 l) else 1
  have hq : ∀ ϑ, (primeDef_270 ϑ).Monic ∧ (primeDef_270 ϑ).natDegree ≤ G (coreArithmeticDef_1626 a g) ∧
      ∀ n, ((primeDef_270 ϑ).coeff n).totalDegree ≤ G (coreArithmeticDef_1626 a g) := by
    intro ϑ
    by_cases h : good ϑ
    · have := Classical.choose_spec
        (artin_galois_prop_of_mvpoly_poly_lem_316 𝒮 coreArithmeticDef_926 h_step_hyp_31798 hLog h_step_hyp_15350 h_step_hyp_15928 h_step_hyp_21262 hfg D hg hs ha ϑ h.1 I h.2 l)
      simp only [primeDef_270, dite_eq_left h]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · simp only [primeDef_270, dite_eq_right h]
      refine ⟨Polynomial.monic_one, by simp, fun n => ?_⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  set Q₀ := ∏ ϑ ∈ roots, primeDef_270 ϑ
  have h_step_hyp_43780 : Q₀.Monic := Polynomial.monic_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1
  have hbound : roots.card * G (coreArithmeticDef_1626 a g) ≤ G' g :=
    (Nat.mul_le_mul_right _ hcard).trans (artin_galois_le_lem_3438 h_step_hyp_55878 g)
  have h_nat_deg_le_hyp_10 : Q₀.natDegree ≤ G' g := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1]
    refine (Finset.sum_le_sum fun ϑ _ => (hq ϑ).2.1).trans ?_
    simpa using hbound
  have h_step_hyp_14082 : ∀ n, (Q₀.coeff n).totalDegree ≤ G' g := by
    intro n
    refine (coeff_tot_deg_le_of_mvpoly_poly_lem_44 roots primeDef_270 (fun _ => G (coreArithmeticDef_1626 a g)) (fun ϑ _ => (hq ϑ).2.2) n).trans ?_
    simpa using hbound
  obtain ⟨h_eq_hyp_5318, h_nat_deg_hyp_20⟩ := poly_nat_deg_eq_of_mvpoly_lem h_step_hyp_43780 h_nat_deg_le_hyp_10
  refine ⟨Q₀ * Polynomial.X ^ (G' g - Q₀.natDegree), h_eq_hyp_5318, h_nat_deg_hyp_20,
    poly_coeff_le_of_mvpoly_lem_12 h_step_hyp_14082 _, fun ϑ hW hd => ?_⟩
  have h_step_hyp_58940 : good ϑ := ⟨hW, hd⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ϑ ∈ roots := (hmem ϑ).2 hW
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero witt_subspace_prop_of_mvpoly_poly_lem_138 ?_) _
  have := Classical.choose_spec
    (artin_galois_prop_of_mvpoly_poly_lem_316 𝒮 coreArithmeticDef_926 h_step_hyp_31798 hLog h_step_hyp_15350 h_step_hyp_15928 h_step_hyp_21262 hfg D hg hs ha ϑ h_step_hyp_58940.1 I h_step_hyp_58940.2 l)
  simp only [primeDef_270, dite_eq_left h_step_hyp_58940]
  exact this.2.2.2

end Relation

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs

namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 ArtinGaloisRelationNs
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.PolynomialRingsLinearNs Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.CombinatoricsGraphDegreesNs Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.ArtinGaloisNs1996

theorem artin_galois_eq_lem_3360 : IsArtinGaloisEqPred1616 := by
  intro hLog h_step_hyp_15350 h_step_hyp_15928 h_step_hyp_21262 h_step_hyp_9902 a G G' h_step_hyp_55878 h_step_hyp_31798 γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ c κ hc D hκ hs ha hg
  classical
  set coreArithmeticDef_926 : γ → κ := fun x => ⟨c x, hc x⟩ with h_eq_hyp_9468
  set IsHasSumEqPred : γ → κ := fun x => D (coreArithmeticDef_926 x) with hdk
  have hfg : (⊤ : IntermediateField ℚ κ).FG := artin_galois_prop_lem_1850 hκ
  choose Q h_eq_hyp_5318 h_nat_deg_hyp_20 matrix_linear_eq_lem_12664 hQe using
    fun I l => mvpoly_poly_nat_deg_eq_lem_30 𝒮 coreArithmeticDef_926 h_step_hyp_55878 h_step_hyp_31798 hLog h_step_hyp_15350 h_step_hyp_15928 h_step_hyp_21262 hfg D hg hs ha I l
  refine ⟨fun I l k => MvPolynomial.map (algebraMap κ Ω) ((Q I l).coeff k),
    fun I l k => (tot_deg_le_of_mvpoly_poly_lem_326 _ _).trans (matrix_linear_eq_lem_12664 I l k), ?_⟩
  intro S' _ _ t ϑ
  intro c' hreg I y artin_galois_exists_of_submodule_matrix_lem v core_arithmetic_eq_lem_15176 l
  have he : ∀ h, mvpolyPolyDef_1352 c' t ϑ h = aeval (core_arithmetic_nonempty_lem t ϑ) (subst coreArithmeticDef_926 h) := fun h => matrix_linear_eq_of_mvpoly_poly_lem_506 coreArithmeticDef_926 t ϑ h
  have hB : mvpolyPolyDef_1352 c' t ϑ 𝒮.B ≠ 0 := fun h0 => hreg.2.2 l (by simp [MatrixLinearNs598.artinGaloisDef_50, h0])
  have hA : ∀ l', mvpolyPolyDef_1352 c' t ϑ (𝒮.A l') ≠ 0 := fun l' h0 => hreg.2.2 l' (by simp [MatrixLinearNs598.artinGaloisDef_50, h0])
  have hP : aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ≠ 0 := by
    simp only [mvpolyPolyDerivDef_64, map_mul, map_prod, ← he]
    exact mul_ne_zero (mul_ne_zero hreg.2.1 hB) (Finset.prod_ne_zero_iff.mpr fun l' _ => hA l')
  have h_step_hyp_22058 : ∀ I', 𝒮.mvpolyPolyMvpolyDef c' t ϑ I' * aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ^ s = aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I') :=
    fun I' => matrix_linear_eq_lem_11630 𝒮 coreArithmeticDef_926 t ϑ hP I'
  have hμ : aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) ≠ 0 := by
    rw [← h_step_hyp_22058 I]
    exact mul_ne_zero artin_galois_exists_of_submodule_matrix_lem (pow_ne_zero _ hP)
  have hd : aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) ≠ 0 := by
    simp only [mvpolyPolyDef_642, map_mul]
    exact mul_ne_zero hP hμ
  have h_step_hyp_914 : v l = aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 IsHasSumEqPred I l none) / aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) :=
    eq_div_of_mul_eq hd (matrix_linear_eq_lem_8660 𝒮 coreArithmeticDef_926 t ϑ IsHasSumEqPred hP I y core_arithmetic_eq_lem_15176 l)
  have h_eq_hyp_4880 : (fun I' => 𝒮.mvpolyPolyMvpolyDef c' t ϑ I' / 𝒮.mvpolyPolyMvpolyDef c' t ϑ I) =
      fun I' => aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 IsHasSumEqPred I l (some I')) / aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) := by
    funext I'
    simp only [mvpolyPolyDef_1108, mvpolyPolyDef_642, Option.elim, map_mul]
    rw [mul_div_mul_left _ _ hP, ← h_step_hyp_22058 I', ← h_step_hyp_22058 I, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
  set F := mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I * IsMvpolyPolySuppNeZeroPred (Q I l) (G' g) (G' g) (mvpolyPolyDef_1108 𝒮 coreArithmeticDef_926 IsHasSumEqPred I l) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) with hF
  have hgen : ∀ θ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)),
      Polynomial.aeval θ (optionEquivLeft κ (Fin s) (subst coreArithmeticDef_926 𝒮.W)) = 0 →
        Polynomial.aeval θ (optionEquivLeft κ (Fin s) F) = 0 := by
    intro θ hθ
    rw [poly_eq_of_mvpoly_lem_46] at hθ ⊢
    by_cases h0 : aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 θ) (mvpolyPolyDef_642 𝒮 coreArithmeticDef_926 I) = 0
    · simp [F, h0]
    · rw [hF, map_mul, matrix_linear_eq_of_mvpoly_poly_lem_522 _ (Q I l) _ _ (h_nat_deg_hyp_20 I l).le (matrix_linear_eq_lem_12664 I l) _ _ h0, hQe I l θ hθ h0]
      simp
  have hspec := h_step_hyp_9902 κ s _ _ (nat_deg_le_lem_194 𝒮 coreArithmeticDef_926) hgen S' t ϑ
    (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_666, ← he]; exact hreg.1)
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_666, hF, map_mul, matrix_linear_eq_of_mvpoly_poly_lem_522 _ (Q I l) _ _ (h_nat_deg_hyp_20 I l).le (matrix_linear_eq_lem_12664 I l) _ _ hd] at hspec
  have witt_subspace_eq_zero_lem_174 := (mul_eq_zero.mp ((mul_eq_zero.mp hspec).resolve_left hd)).resolve_left (pow_ne_zero _ hd)
  rw [coeff_prop_of_mvpoly_poly_lem_62 _ (h_eq_hyp_5318 I l) (h_nat_deg_hyp_20 I l), ← h_eq_hyp_4880, ← h_step_hyp_914] at witt_subspace_eq_zero_lem_174
  simpa [MvPolynomial.aeval_map_algebraMap] using witt_subspace_eq_zero_lem_174

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
