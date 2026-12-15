module

public import Proofs.TensorLiouville.CoreArithmeticNs662WittSubspaceNs138Part2

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset matrixDef_658} {j : ℕ} {L : ℝ}

def absDef_378 (x : κ → ConvexMeasureNs406 matrixDef_658) (I : Finset matrixDef_658) (E : Finset ℝ) (j : ℕ) : AbsStruct4 κ E (CMFieldProperties I j)
  | none => ⊥
  | some q => Setoid.ker (CMFieldProperties.convexMeasureDef_462 (x q.1 q.2))

def IsCoreArithmeticIffPred48 (R : AbsStruct4 κ E Ω) (x' : ConvexMeasureNs406 matrixDef_658) (I : Finset matrixDef_658) (j : ℕ) :
    AbsStruct4 κ E (Ω × CMFieldProperties I j) := fun q =>
  (R q).prod (absDef_378 (fun _ => x') I E j q)

theorem log_card_le_lem_232 (hj : #I ≤ j) :
    MatrixLinearNs596 I j * absDef_16 j ^ 2 ≤ 2 * Real.log (Fintype.card (MatrixLinearStruct4 I)) := by
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  have hc : Fintype.card (CMFieldProperties I j) ≤ Fintype.card (MatrixLinearStruct4 I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : CMFieldProperties I j => ω.1) fun _ _ h => Subtype.ext h).trans_eq
      (by simp)
  have hL : MatrixLinearNs596 I j ≤ ((2 ^ j : ℕ) : ℝ) * Real.log (Fintype.card (MatrixLinearStruct4 I)) := by
    rw [MatrixLinearNs596, ← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
  rw [absDef_16, Real.sq_sqrt (by positivity)]
  push_cast at hL
  calc MatrixLinearNs596 I j * (2 / 2 ^ j) ≤ 2 ^ j * Real.log (Fintype.card (MatrixLinearStruct4 I)) * (2 / 2 ^ j) := by gcongr
    _ = _ := by field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : ConvexMeasureNs406 matrixDef_658}

theorem tendsto_log_le_lem (he : WittSubspaceNs138 E n e) (hx : x'.Chain2) (hE : CombinatoricsGraphNs1042 x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : CMFieldProperties I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', absDef_378 (fun _ => x') I E j q ω ω' ↔
        ∀ k, absDef_532 q ∈ IsAbsLePred180 E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * absDef_16 j / 2 * Real.log (N k) = integralDef_22 x' I j := by
  obtain ⟨⟨I', hI⟩, h0⟩ := hx
  set Y : Fin (n + 2) → ConvexMeasureNs106 matrixDef_658 := Fin.snoc (fun k => x' (e k)) ⊤
  have h_log_le_hyp_598 : Monotone Y := by
    intro a b hab
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        simpa [Y] using hI.mono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, fr, hN, hfr⟩ := zmod_eq_of_lin_indep_lem_2 hj Y h_log_le_hyp_598
    (by rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl]; simp [Y, he.zero, h0 0 le_rfl])
    (by simp [Y])
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a⟩) ω ω'
    · change (⊥ : Setoid (CMFieldProperties I j)) ω ω' ↔ _
      simp only [Setoid.bot_def]
      rw [← fr.injective.eq_iff, funext_iff]
      simp [absDef_532, tensor_liouville_iff_lem_12]
    · obtain ⟨α, -, hα⟩ := mem_image.1 (show (a : ℝ) ∈ univ.image fun α : Fin n => e α.succ by
        rw [he.image]; exact a.2)
      have h := hfr α.succ.castSucc ω ω'
      simp only [Y, Fin.snoc_castSucc] at h
      change CMFieldProperties.convexMeasureDef_462 (x' a) ω = CMFieldProperties.convexMeasureDef_462 (x' a) ω' ↔ _
      rw [← hα, h]
      simp only [absDef_532, tensor_liouville_iff_lem_56, ← hα, Fin.castSucc_le_castSucc_iff, he.mono.le_iff_le]
  · have h := he.abel (fun m => logDef_70 (Y m) I j) (by simp [Y, combinatorics_graph_eq_zero_lem_554])
    rw [combinatorics_graph_prop_of_sum_lem_8 ⟨I', hI⟩ e he.mono he.zero (by rw [he.image]; exact hE)]
    simp only [hN, Y, Fin.snoc_castSucc] at h ⊢
    rw [← h, mul_sum]; exact sum_congr rfl fun k _ => by ring

theorem CoreArithmeticNs104.log_card_le_lem_274 (C : CoreArithmeticNs104 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω]
    (R : AbsStruct4 κ E Ω) (hC : TensorLiouvilleNs148 C.φ j L) (he : WittSubspaceNs138 E n e) (hL : 0 < L) (hx : x'.Chain2)
    (hE : CombinatoricsGraphNs1042 x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.coreArithmeticDef_44 (IsCoreArithmeticIffPred48 R x' I j) β = C.coreArithmeticDef_44 R fun i => β i + γ) ∧
      L * MatrixLinearNs596 I j + integralDef_22 x' I j ≤ γ ∧
      γ ≤ L * MatrixLinearNs596 I j + integralDef_22 x' I j +
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixLinearStruct4 I)) / L := by
  obtain ⟨N, fr, hfr, hsum⟩ := tendsto_log_le_lem (κ := κ) he hx hE hj
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  have : Nonempty (∀ k, Fin (N k)) := ⟨fr (Classical.arbitrary _)⟩
  have hN (k) : 0 < N k := Fin.pos_iff_nonempty.2 ⟨fr (Classical.arbitrary _) k⟩
  have diff_on_diff_exists_lem_8 (k) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have h_step_hyp_2850 : MatrixLinearNs596 I j = ∑ k, Real.log (N k) := by
    rw [MatrixLinearNs596, Fintype.card_congr fr, Fintype.card_pi]
    push_cast [Fintype.card_fin]
    exact Real.log_prod fun k _ => Nat.cast_ne_zero.2 (hN k).ne'
  have hL' := hL.le
  refine ⟨∑ k, C.φ.g (IsAbsLePred180 E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · rw [← C.core_arithmetic_eq_lem_19246 ((Equiv.refl Ω).prodCongr fr.symm)
      (R' := fun q => (IsCoreArithmeticIffPred48 R x' I j q).comap ((Equiv.refl Ω).prodCongr fr.symm))
      (fun _ _ _ => Iff.rfl)]
    refine C.log_sum_eq_lem_22 R N hN _ (fun _ => tensor_liouville_iff_lem_12 _) (fun p ⟨ω, u⟩ ⟨ω', u'⟩ => ?_) β
    change R p ω ω' ∧ absDef_378 (fun _ => x') I E j p (fr.symm u) (fr.symm u') ↔ _
    simp [hfr]
  · rw [h_step_hyp_2850, ← hsum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hC.tensor_liouville_le_lem_142 he hL k).1 (diff_on_diff_exists_lem_8 k); linarith
  · have h1 : ∑ k, C.φ.g (IsAbsLePred180 E (e k)) * Real.log (N k) ≤
        L * MatrixLinearNs596 I j + integralDef_22 x' I j + (e (Fin.last n) * absDef_16 j) ^ 2 / (4 * L) * MatrixLinearNs596 I j := by
      rw [h_step_hyp_2850, ← hsum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        have := mul_le_mul_of_nonneg_right (hC.tensor_liouville_le_lem_142 he hL k).2 (diff_on_diff_exists_lem_8 k); linarith
    refine h1.trans ?_
    gcongr _ + ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
    nlinarith [mul_le_mul_of_nonneg_left (log_card_le_lem_232 hj)
        (mul_nonneg (sq_nonneg (e (Fin.last n))) hL'),
      mul_nonneg (mul_nonneg (sq_nonneg (e (Fin.last n))) hL')
        (Real.log_natCast_nonneg (Fintype.card (MatrixLinearStruct4 I)))]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
