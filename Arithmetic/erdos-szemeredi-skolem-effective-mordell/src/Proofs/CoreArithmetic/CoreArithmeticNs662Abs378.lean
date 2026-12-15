module

public import Proofs.TensorLiouville.CoreArithmeticNs662WittSubspaceNs138

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset matrixDef_658} {j : ℕ} {L : ℝ}

def absDef_378 (x : κ → ConvexMeasureNs406 matrixDef_658) (I : Finset matrixDef_658) (E : Finset ℝ) (j : ℕ) : AbsStruct4 κ E (CMFieldProperties I j)
  | none => ⊥
  | some q => Setoid.ker (CMFieldProperties.convexMeasureDef_462 (x q.1 q.2))

def IsCoreArithmeticIffPred48 (R : AbsStruct4 κ E Ω) (x' : ConvexMeasureNs406 matrixDef_658) (I : Finset matrixDef_658) (j : ℕ) : AbsStruct4 κ E (Ω × CMFieldProperties I j) := fun q =>
  (R q).prod (absDef_378 (fun _ => x') I E j q)

theorem core_arithmetic_iff_lem_164 {R : AbsStruct4 κ E Ω} {x' : ConvexMeasureNs406 matrixDef_658} {q} {a b : Ω × CMFieldProperties I j} :
    IsCoreArithmeticIffPred48 R x' I j q a b ↔ R q a.1 b.1 ∧ absDef_378 (fun _ => x') I E j q a.2 b.2 := Iff.rfl

theorem log_card_le_lem_232 (hj : #I ≤ j) : MatrixLinearNs596 I j * absDef_16 j ^ 2 ≤ 2 * Real.log (Fintype.card (MatrixLinearStruct4 I)) := by
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  have h1 : Fintype.card (CMFieldProperties I j) ≤ Fintype.card (MatrixLinearStruct4 I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : CMFieldProperties I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2 : MatrixLinearNs596 I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixLinearStruct4 I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [absDef_16, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : ConvexMeasureNs406 matrixDef_658}

theorem tendsto_log_le_lem (he : WittSubspaceNs138 E n e) (hx : x'.Chain2) (hE : CombinatoricsGraphNs1042 x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : CMFieldProperties I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', absDef_378 (fun _ => x') I E j q ω ω' ↔
        ∀ k, absDef_532 q ∈ IsAbsLePred180 E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * absDef_16 j / 2 * Real.log (N k) = integralDef_22 x' I j := by
  have hmono : Monotone x' := hx.1.elim fun _ h => h.mono
  set Y : Fin (n + 2) → ConvexMeasureNs106 matrixDef_658 := Fin.snoc (α := fun _ => ConvexMeasureNs106 matrixDef_658) (fun k => x' (e k)) ⊤ with hY
  have hc (k : Fin (n + 1)) : Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl : Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have h_mono_hyp_24 : Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0 : Y 0 ≤ coreArithmeticDef_826 I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := zmod_eq_of_lin_indep_lem_2 hj Y h_mono_hyp_24 h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (tensor_liouville_iff_lem_12 _))⟩
    · obtain ⟨α, rfl⟩ := he.lin_indep_matrix_det_exists_lem ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (tensor_liouville_iff_lem_56 (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => logDef_70 (Y m) I j) (by rw [hl, combinatorics_graph_eq_zero_lem_554])
    rw [combinatorics_graph_prop_of_sum_lem_8 hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem CoreArithmeticNs104.log_card_le_lem_274 (C : CoreArithmeticNs104 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R : AbsStruct4 κ E Ω)
    (hC : TensorLiouvilleNs148 C.φ j L) (he : WittSubspaceNs138 E n e) (hL : 0 < L) (hx : x'.Chain2) (hE : CombinatoricsGraphNs1042 x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.coreArithmeticDef_44 (IsCoreArithmeticIffPred48 R x' I j) β = C.coreArithmeticDef_44 R fun i => β i + γ) ∧ L * MatrixLinearNs596 I j + integralDef_22 x' I j ≤ γ ∧
      γ ≤ L * MatrixLinearNs596 I j + integralDef_22 x' I j + e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixLinearStruct4 I)) / L := by
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj
  obtain ⟨N, fr, hfr, hA⟩ := tendsto_log_le_lem (κ := κ) he hx hE hj
  have hN (k : Fin (n + 1)) : 0 < N k := (fr (Classical.arbitrary _) k).pos
  have diff_on_diff_exists_lem_8 (k : Fin (n + 1)) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ : MatrixLinearNs596 I j = ∑ k, Real.log (N k) := by
    rw [MatrixLinearNs596, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (IsAbsLePred180 E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.core_arithmetic_eq_lem_19246 (R' := fun q => (IsCoreArithmeticIffPred48 R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.log_sum_eq_lem_22 R N hN _ (fun _ => tensor_liouville_iff_lem_12 _) (fun q a b => core_arithmetic_iff_lem_164.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.tensor_liouville_le_lem_142 he hL k).1 (diff_on_diff_exists_lem_8 k)]
  · have h1 : ∑ k, C.φ.g (IsAbsLePred180 E (e k)) * Real.log (N k) ≤
        L * MatrixLinearNs596 I j + integralDef_22 x' I j + (e (Fin.last n) * absDef_16 j) ^ 2 / (4 * L) * MatrixLinearNs596 I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.tensor_liouville_le_lem_142 he hL k).2 (diff_on_diff_exists_lem_8 k)]
    have h2 := mul_le_mul_of_nonneg_left (log_card_le_lem_232 hj)
      (by positivity : 0 ≤ e (Fin.last n) ^ 2 / (4 * L))
    have h3 : 0 ≤ e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixLinearStruct4 I)) / L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4 : e (Fin.last n) ^ 2 / (4 * L) * (2 * Real.log (Fintype.card (MatrixLinearStruct4 I))) =
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (MatrixLinearStruct4 I)) / L / 2 := by
      field_simp
      ring
    have h5 : (e (Fin.last n) * absDef_16 j) ^ 2 / (4 * L) * MatrixLinearNs596 I j =
        e (Fin.last n) ^ 2 / (4 * L) * (MatrixLinearNs596 I j * absDef_16 j ^ 2) := by ring
    linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
