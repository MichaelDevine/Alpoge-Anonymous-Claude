module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum290
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1760
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLe
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe1272
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart50
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)
variable {H' k : ℕ} {G : Subgroup convexMeasureDef_312} [Fintype G]

def IsArtinGaloisLePred16 (hk : k ≤ H') (i : Fin k) : w.D → Fin H' := fun _ => ⟨i, lt_of_lt_of_le i.2 hk⟩

def IsMatrixLePred34 (hk : k ≤ H') : Fin k → (Bool × (w.D → Fin H')) × G := fun i => ((false, w.IsArtinGaloisLePred16 hk i), 1)

theorem artin_galois_le_lem_3136 {Y : ℕ} (hY : 1 ≤ Y) {a : 𝓞 L} (ha : NumberField.house (a : L) ≤ (Y : ℝ) ^ 2) (i j : Fin 2) :
    NumberField.house (((!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : 𝓞 L) : L) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hY
  have matrix_linear_le_lem_796 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
  have witt_subspace_eq_zero_lem_174 : NumberField.house (0 : L) = 0 := by simp [NumberField.house]
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by simp [NumberField.house]
  fin_cases i <;> fin_cases j <;> simp [matrix_linear_le_lem_796, witt_subspace_eq_zero_lem_174, hneg] <;> push_cast <;> linarith

end CombinatoricsGraphNs232

namespace CombinatoricsGraphNs232.ArtinGaloisNs2816
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ}
  (T : w.ArtinGaloisNs2816 ω Y ζ)
variable {H' k : ℕ} {G : Subgroup convexMeasureDef_312} [Fintype G]

open Classical in
def artinGaloisDef_694 (β : L ≃ₐ[ℚ] L) (hk : k ≤ H') (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Fin k → (Bool × (w.D → Fin H')) × G :=
  if Function.Injective (fun i => T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β (x i).1)) then x else w.IsMatrixLePred34 hk

theorem inj_eq_of_card_lem_2 (β : L ≃ₐ[ℚ] L) (hD : 0 < Fintype.card w.D) (hk : k ≤ H')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Function.Injective (fun i => T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β (T.artinGaloisDef_694 β hk x i).1)) := by
  unfold artinGaloisDef_694
  split_ifs with h
  · exact h
  · intro i j hij
    have hs : ∑ c, w.matrix_linear_eq_of_mvpoly_poly_lem β c ≠ 0 := by
      intro h0
      obtain ⟨c⟩ : Nonempty w.D := Fintype.card_pos_iff.mp hD
      have := Fintype.linearIndependent_iff.mp (w.matrix_linear_eq_of_mvpoly_poly_lem β).linearIndependent (fun _ => (1 : ℤ)) (by simpa using h0) c
      exact one_ne_zero this
    have hm : (T.m₀ : 𝓞 L) ≠ 0 := by exact_mod_cast T.val_fld_2620.ne'
    simp only [IsMatrixLePred34, IsArtinGaloisLePred16, IsAbsEventuallyPred10, sumDef_290, ArtinGaloisNs2816.coreArithmeticDef_22, Bool.false_eq_true, ite_false] at hij
    rw [← Finset.smul_sum, ← Finset.smul_sum] at hij
    have h2 := smul_left_injective ℤ hs (mul_left_cancel₀ hm hij)
    exact Fin.ext (by omega)

theorem artin_galois_eq_lem_7934 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : Loc (T.IsFinrankExistsPred28 β N' l) := by
  obtain ⟨I₀, h₀⟩ := T.artin_galois_eq_lem_5080 β (N' := N') 0
  obtain ⟨I₁, h₁⟩ := T.artin_galois_eq_lem_5080 β (N' := N') 1
  refine ⟨I₀ ∪ I₁, fun x y hxy => ?_⟩
  have e0 : T.U β N' x = T.U β N' y := by
    simpa [ArtinGaloisNs2816.V] using h₀ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi))
  have e1 : T.U' β N' x - T.U β N' x = T.U' β N' y - T.U β N' y := by
    simpa [ArtinGaloisNs2816.V] using h₁ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi))
  have e2 : T.U' β N' x = T.U' β N' y := by linear_combination e1 + e0
  unfold ArtinGaloisNs2816.IsFinrankExistsPred28 ArtinGaloisNs2816.IsArtinGaloisLtPred22
  rw [e0, e2]

theorem log_sqrt_card_le_lem_16 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    norm_integral_eq_of_measurable_lem (w.W.F (ConvexMeasureNs406.F (Setoid.ker (T.IsFinrankExistsPred28 β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs342.log_sqrt_card_le_lem_10 T β hY hN l

theorem log_sqrt_card_le_lem_14 {N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (g : convexMeasureDef_312) :
    norm_integral_eq_of_measurable_lem (w.W.F (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N')).tensorLiouvilleDef_6 θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs342.log_sqrt_card_le_lem_20 w hY hN hθ hθ₁ g

theorem artin_galois_prop_lem_668 {N' : ℕ} {θ : ℝ≥0} (hθ : 0 < θ) (g : convexMeasureDef_312) :
    (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N')).tensorLiouvilleDef_6 θ).move g.1).CombinatoricsGraphNs34 := by
  exact AnalyticZeroFree.MatrixLinearNs2032.matrix_linear_prop_lem_1328 Y (w.cardDef_12 Y N') hθ g

def logSqrtCardDef (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (h_step_hyp_7268 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_mem_hyp_2456 : ∀ b : Bool × (w.D → Fin H'), T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) ≠ 0)
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    ConvexMeasureNs228 w (Y ^ 2) t (k * t) (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  submoduleZmodDef_2 i := !![1, -T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β (T.artinGaloisDef_694 β hk x i).1); 0, 1]
  det_eq i := by simp [Matrix.det_fin_two]
  IsMatrixLePred24 i j hij h := hij (T.inj_eq_of_card_lem_2 β hD hk x (by simpa [eq_comm] using h))
  inf_place_exp_le_lem_6 v i j := CombinatoricsGraphNs232.artin_galois_le_lem_3136 (L := L) (by omega) (h_step_hyp_7268 _) i j
  prop_fld_1626 := rfl
  coreArithmeticDef_2316 i := ConvexMeasureNs406.F (Setoid.ker (T.IsFinrankExistsPred28 β N' (w.IsAbsEventuallyPred10 β (T.artinGaloisDef_694 β hk x i).1)))
  val_fld_3394 i := ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (w.artinGaloisDef_768 Y N')).tensorLiouvilleDef_6 θ).move ((T.artinGaloisDef_694 β hk x i).2 : convexMeasureDef_312).1
  plus i := ⟨convex_measure_eq_lem_3392 (T.artin_galois_eq_lem_7934 β _), ArtinGaloisNs2816.artin_galois_prop_lem_668 (w := w) (Y := Y) (N' := N') hθ _⟩
  abs_le_lem_2132 i := ⟨T.log_sqrt_card_le_lem_16 β hY hN _, ArtinGaloisNs2816.log_sqrt_card_le_lem_14 (w := w) (N' := N') hY hN hθ hθ₁ _⟩
  read i := by simpa using h_mem_hyp_2456 _

theorem artin_galois_le_of_card_lem_10 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.artinGaloisDef_1328) (hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S ≤ w.cardDef_120 Y)
    (h2 : 2 * w.artinGaloisDef_1328 * w.cardDef_120 Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.artinGaloisDef_842 Y S))) :
    NumberField.house ((T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  exact AnalyticZeroFree.Field.Quantitative.MatrixLinearNs2032.artin_galois_le_of_card_lem_12 T β hc1 hd hζ hS h3 h2 b

theorem artin_galois_ne_zero_of_card_lem (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.artinGaloisDef_1328) (hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328)
    (hS : 100 ≤ S) (hc : w.artinGaloisDef_1328 ^ 10 ≤ S) (h3 : 3 * w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_842 Y S ≤ w.cardDef_120 Y)
    (b : Bool × (w.D → Fin (w.artinGaloisDef_842 Y S))) :
    T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) ≠ 0 := by
  exact AnalyticZeroFree.Field.Quantitative.MatrixLinearNs2032.artin_galois_ne_zero_of_card_lem_2 T β hc1 hd hS hc h3 b

theorem artin_galois_prop_of_prime_card_lem_6 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (h_step_hyp_7268 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_mem_hyp_2456 : ∀ b : Bool × (w.D → Fin H'), T.coreArithmeticDef_22 (w.IsAbsEventuallyPred10 β b) ≠ 0) {P : Nat.Primes} {n : ℕ} (hIn : w.ArtinGaloisNs846 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.idealIdealDef P n (w.IsAbsEventuallyPred10 β b) : ℤ) : ZMod P) ∉ N'')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    (T.logSqrtCardDef β N' t θ hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 x).CoreArithmeticNs3170 P ↔
      IsInjMemPred4 (GeneralPosition.primeDef_26 (P : ℕ) (T.idealIdealDef P n ∘ w.IsAbsEventuallyPred10 β) G) (GeneralPosition.IsAbsZmodPrimeExistsPred (P : ℕ) N'') (T.artinGaloisDef_694 β hk x) := by
  exact AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1652.artin_galois_iff_of_prime_zmod_lem (G := G) T β (T.logSqrtCardDef β N' t θ hY hN hD hk hθ hθ₁ h_step_hyp_7268 h_mem_hyp_2456 x)
    (T.artinGaloisDef_694 β hk x) (fun _ => rfl) hIn hP hn hoff

theorem artin_galois_eq_of_prime_zmod_lem_62 (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n : ℕ} (hk : k ≤ H') {N'' : Finset (ZMod P)}
    {x : Fin k → (Bool × (w.D → Fin H')) × G}
    (hx : IsInjMemPred4 (GeneralPosition.primeDef_26 (P : ℕ) (T.idealIdealDef P n ∘ w.IsAbsEventuallyPred10 β) G) (GeneralPosition.IsAbsZmodPrimeExistsPred (P : ℕ) N'') x) :
    T.artinGaloisDef_694 β hk x = x := by
  unfold artinGaloisDef_694
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, GeneralPosition.primeDef_26, ArtinGaloisNs2816.idealIdealDef, hij]

end CombinatoricsGraphNs232.ArtinGaloisNs2816

end AnalyticZeroFree.Field.Quantitative
