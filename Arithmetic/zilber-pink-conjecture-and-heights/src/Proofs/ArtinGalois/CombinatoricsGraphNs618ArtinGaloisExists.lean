module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeZmodPrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ArtinGaloisNs3000

open Classical in
theorem artin_galois_exists_of_prime_inj_lem {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] {k : ℕ} (κ : K) (hκ : κ ≠ 0) (c : Fin k → K) (hc : Function.Injective c)
    (z : Fin k → M.F) :
    convexMeasureDef_844 p (Finset.univ.image fun j => ((κ * c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((κ * c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) =
      convexMeasureDef_844 p (Finset.univ.image fun j => ((c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) := by
  let γ : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![κ, 0; 0, 1] (by simp [Matrix.det_fin_two, hκ])
  have h_step_hyp_26646 : (γ : Matrix (Fin 2) (Fin 2) K) = !![κ, 0; 0, 1] := rfl
  have hγ : ∀ y : K, γ • (y : OnePoint K) = ((κ * y : K) : OnePoint K) := by
    intro y
    rw [OnePoint.smul_some_eq_ite, h_step_hyp_26646]
    simp
  have key := convex_measure_eq_lem_5206 (p := p) (N := Finset.univ.image fun j => ((c j : K) : OnePoint K))
    (z := fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0)
    (s := ((0 : K) : OnePoint K)) γ
  rw [← key, hγ, mul_zero]
  have hN : (Finset.univ.image fun j => ((c j : K) : OnePoint K)).image (γ • ·) =
      Finset.univ.image fun j => ((κ * c j : K) : OnePoint K) := by
    rw [Finset.image_image]
    congr 1
    funext j
    exact hγ (c j)
  rw [hN]
  apply convex_measure_eq_zero_lem_892
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
  have hinv : γ⁻¹ • ((κ * c j : K) : OnePoint K) = ((c j : K) : OnePoint K) := by
    rw [← hγ, inv_smul_smul]
  simp only [hinv]
  have h1 : ∃ j', ((κ * c j' : K) : OnePoint K) = ((κ * c j : K) : OnePoint K) := ⟨j, rfl⟩
  have h2 : ∃ j', ((c j' : K) : OnePoint K) = ((c j : K) : OnePoint K) := ⟨j, rfl⟩
  rw [dif_pos h1, dif_pos h2]
  have e1 : h1.choose = j := by
    have := h1.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc (mul_left_cancel₀ hκ this)
  have e2 : h2.choose = j := by
    have := h2.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc this
  rw [e1, e2]

end ArtinGaloisNs3000

namespace CombinatoricsGraphNs232.ArtinGaloisNs2816
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}
  (T : w.ArtinGaloisNs2816 ω Y ζ)
variable {H' k : ℕ} {G : Subgroup convexMeasureDef_312} [Fintype G]

theorem artin_galois_eq_of_prime_zmod_lem_40 {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E 0) (E 1))) :
    w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![a, c] E =
      (w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P h7) n a (E 0)) ⊞₂ (w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P h7) n c (T.primeZmodPrimeDef_2 P n (E 1))) := by
  have hu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.ackermannBound P n * (T.complexAnalyticDef_2 P n)⁻¹)) := by
    apply IsUnit.map
    refine (T.zmod_eq_lem_1082 hIn hP hn).1.mul ?_
    have h := T.artin_galois_mem_lem_932 (n := n) hIn hP
    exact isUnit_iff_exists_inv.2 ⟨T.complexAnalyticDef_2 P n, by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ h⟩
  obtain ⟨u, hu'⟩ := hu
  have h2 : T.primeZmodPrimeDef_2 P n (E 1) = fun o => (u : ZMod ((P : ℕ) ^ n)) * E 1 o := by
    funext o
    simp only [AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2816.primeZmodPrimeDef_2, hu']
  rw [h2, AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_574 (w.sys P h7) hc u (MatrixLinearNs1134.snd hE)]
  simp only [AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, ConvexMeasureNs878.convex_measure_eq_lem_4176, AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  first | done | rfl

theorem artin_galois_prop_of_prime_card_lem_8 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))
    {n : ℕ} (hIn : w.ArtinGaloisNs846 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : ConvexMeasureNs1910 n om)
    {E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E 0) (E 1))) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0))
    (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (h_step_hyp_7268 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_mem_hyp_2456 : ∀ b : Bool × (w.D → Fin H'), T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) ≠ 0) (x : Fin k → (Bool × (w.D → Fin H')) × G)
    (h_step_hyp_58940 : (T.logSqrtCardDef (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 x).CoreArithmeticNs3170 P) :
    (T.logSqrtCardDef (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 x).IsPrimeExistsPred186 P (w.A.res P)
        (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] E) =
      (w.core P).convexMeasureDef_4 (((k : ℝ) * t).toNNReal⁻¹ •
        (IsConvexMeasureExistsPred76 (P : ℕ) (GeneralPosition.primeDef_26 (P : ℕ) (T.idealIdealDef P n ∘ w.IsAbsEventuallyPred10 β) G)
          (GeneralPosition.zmodDef_300 (w.sys P h7) n om (E 0) (T.primeZmodPrimeDef_2 P n (E 1)) t e (w.artinGaloisDef_768 Y N') G (T.ConvexMeasureSitesNs β N' ∘ w.IsAbsEventuallyPred10 β))
          (T.artinGaloisDef_694 β hk x)).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 (P : ℕ)) : OnePoint (AlgClosureLoc6 (P : ℕ)))) := by
  set D := T.logSqrtCardDef (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 x with h_step_hyp_8568
  set x' := T.artinGaloisDef_694 β hk x with hx'
  have h_step_hyp_36616 : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  set c : Fin k → ℤ := fun j => T.idealIdealDef P n (w.IsAbsEventuallyPred10 β (x' j).1) with hc
  set h_step_hyp_37856 : PrimeZmodPrimeStruct P := (((T.ackermannBound P n).val : ℕ) : PrimeZmodPrimeStruct P) with h_step_hyp_34100
  have h_ne_zero_hyp_186 : ∀ j, D.submoduleZmodDef_2 j = !![1, -T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β (x' j).1); 0, 1] := fun j => rfl
  have coreArithmeticDef_2740 : ∀ j, D.coreArithmeticDef_22 P j = ((h_step_hyp_37856 * ((c j : ℤ) : PrimeZmodPrimeStruct P) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
    intro j
    simp [ConvexMeasureNs228.coreArithmeticDef_22, h_ne_zero_hyp_186, CombinatoricsGraphNs232.galoisPrimeDef, h_step_hyp_36616, T.artin_galois_eq_lem_1390 hIn hP hn, h_step_hyp_34100, hc]
  have h_le_hyp_5262 : h_step_hyp_37856 ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.zmod_eq_lem_1082 hIn hP hn).1
    have hcop := ZMod.val_coe_unit_coprime u
    rw [hu] at hcop
    intro h0
    rw [h_step_hyp_34100, CharP.cast_eq_zero_iff (PrimeZmodPrimeStruct P) (P : ℕ)] at h0
    have h_step_hyp_54798 : Nat.Coprime (T.ackermannBound P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    exact P.2.ne_one (Nat.Coprime.eq_one_of_dvd h_step_hyp_54798.symm h0)
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply h_step_hyp_58940.1
    rw [coreArithmeticDef_2740 a, coreArithmeticDef_2740 b]
    exact congrArg (fun y : PrimeZmodPrimeStruct P => ((h_step_hyp_37856 * y : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) hab
  have h_mem_hyp_1784 : ∀ j, GeneralPosition.primeDef_26 (P : ℕ) (T.idealIdealDef P n ∘ w.IsAbsEventuallyPred10 β) G (x' j) =
      (((c j : ℤ) : AlgClosureLoc6 (P : ℕ)) : OnePoint (AlgClosureLoc6 (P : ℕ))) := by
    intro j
    simp [GeneralPosition.primeDef_26, linear_recurrence_le_lem, hc]
  have hu := T.artin_galois_eq_of_prime_zmod_lem_40 h7 hIn hP hn hom hom hE
  have h_norm_le_hyp_48 : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have h_step_hyp_7462 : ∀ j, (w.A.res P).F (D.val_fld_3394 j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : convexMeasureDef_312) • convexMeasureDef_424 (w.A.res P) (w.artinGaloisDef_768 Y N')) := by
    intro j
    show (w.A.res P).F (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N')).tensorLiouvilleDef_6 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : convexMeasureDef_312).1) = _
    obtain ⟨I, hI⟩ := convex_measure_eq_lem_3806 (w.artinGaloisDef_768 Y N')
    have hps : ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N')).tensorLiouvilleDef_6 ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).CombinatoricsGraphNs34 := ⟨I, hI.tensorLiouvilleDef_6 h_norm_le_hyp_48⟩
    rw [← ConvexMeasureNs210.convex_measure_eq_zero_lem_816 _ _ hps, ConvexMeasureNs210.scale _ _ _ hθ.ne' ⟨I, hI⟩, ConvexMeasureNs210.convex_measure_eq_lem_4068,
      ConvexMeasureNs210.convex_measure_eq_lem_14]
    rfl
  have det_exists_lem_30 : ∀ l, Setoid.ker (T.ConvexMeasureSitesNs β N' l) = Setoid.ker (T.IsFinrankExistsPred28 β N' l) := by
    intro l
    exact Setoid.ext fun a b => by rw [Setoid.ker_def, Setoid.ker_def]; exact (galoisDef L).injective.eq_iff
  have h_step_hyp_45158 : ∀ l, (w.core P).convexMeasureDef_4 (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' (T.ConvexMeasureSitesNs β N' l)) =
      (w.A.res P).F (ConvexMeasureNs406.F (Setoid.ker (T.IsFinrankExistsPred28 β N' l))) := by
    intro l
    have h := Core.convex_measure_iff_lem_276 (w.core P) (T.artin_galois_eq_lem_7934 β (N' := N') l)
    unfold IsMvpolyPolyIdealEqZeroPred12 at h ⊢
    rw [det_exists_lem_30]
    exact h
  have hpj : ∀ j, D.coreArithmeticDef_2316 j = ConvexMeasureNs406.F (Setoid.ker (T.IsFinrankExistsPred28 β N' (w.IsAbsEventuallyPred10 β (x' j).1))) := fun j => rfl
  have val_fld_5684 : (fun j => t.toNNReal • ((w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] E ⊞₂ (w.A.res P).F (D.coreArithmeticDef_2316 j)) ⊞₂
      (w.A.res P).F (D.val_fld_3394 j))) = fun j => (w.core P).convexMeasureDef_4
        (GeneralPosition.zmodDef_300 (w.sys P h7) n om (E 0) (T.primeZmodPrimeDef_2 P n (E 1)) t e (w.artinGaloisDef_768 Y N') G (T.ConvexMeasureSitesNs β N' ∘ w.IsAbsEventuallyPred10 β)
          (x' j)) := by
    funext j
    rw [h_step_hyp_7462 j, hu, hpj j, ← h_step_hyp_45158]
    simp only [GeneralPosition.zmodDef_300, zmodZmodDef_212, Core.convex_measure_eq_zero_lem_566, Core.convex_measure_eq_lem_510, Core.convex_measure_eq_lem_3386, abs_mem_lem_372, Function.comp]
    rfl
  have h_step_hyp_16658 : D.coreArithmeticDef_22 P = fun j => ((h_step_hyp_37856 * ((c j : ℤ) : PrimeZmodPrimeStruct P) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := funext coreArithmeticDef_2740
  unfold ConvexMeasureNs228.IsPrimeExistsPred186 IsConvexMeasureExistsPred76
  rw [convex_measure_eq_lem_6696, Core.convex_measure_eq_zero_lem_566]
  congr 1
  rw [h_step_hyp_16658]
  refine (ArtinGaloisNs3000.artin_galois_exists_of_prime_inj_lem (P : ℕ) h_step_hyp_37856 h_le_hyp_5262 (fun j => ((c j : ℤ) : PrimeZmodPrimeStruct P)) hinj
    (fun j => t.toNNReal • ((w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] E ⊞₂ (w.A.res P).F (D.coreArithmeticDef_2316 j)) ⊞₂
      (w.A.res P).F (D.val_fld_3394 j)))).trans ?_
  refine (AnalyticZeroFree.convex_measure_exists_lem_300 (P : ℕ) (fun j => (((c j : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) c (fun j => rfl)
    (fun j => t.toNNReal • ((w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] E ⊞₂ (w.A.res P).F (D.coreArithmeticDef_2316 j)) ⊞₂
      (w.A.res P).F (D.val_fld_3394 j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).convexMeasureDef_4 (AnalyticZeroFree.convex_measure_exists_lem_300 (P : ℕ)
    (fun j => GeneralPosition.primeDef_26 (P : ℕ) (T.idealIdealDef P n ∘ w.IsAbsEventuallyPred10 β) G (x' j)) c h_mem_hyp_1784 fun j =>
      GeneralPosition.zmodDef_300 (w.sys P h7) n om (E 0) (T.primeZmodPrimeDef_2 P n (E 1)) t e (w.artinGaloisDef_768 Y N') G (T.ConvexMeasureSitesNs β N' ∘ w.IsAbsEventuallyPred10 β)
        (x' j))).symm
  rw [convex_measure_eq_of_inj_zmod_lem_4 (w.core P) c hinj]
  exact congrArg (fun z => IsConvexMeasureExistsPred82 (P : ℕ) c z 0) val_fld_5684

end CombinatoricsGraphNs232.ArtinGaloisNs2816

end AnalyticZeroFree.Field.Quantitative
