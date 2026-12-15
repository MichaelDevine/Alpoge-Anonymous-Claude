import Proofs.CoreArithmetic.CoreArithmeticNs1992CoreArithmetic612

noncomputable section

namespace Arithmetic2.EffectiveForm.CoreArithmeticNs1992

open MvPolynomial V.SchemeSetting SearchHeights Encodable

@[reducible] def SchemesCurvesNs116 (x : ℕ → ℂ) (t : ℂ) : Prop := Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

theorem artin_galois_mem_lem_24 (C : IsMvpolyPolyDerivIffPred) (p q : SearchProcedure) (u : ℕ → ℂ) : (p.mul q).val u = p.val u * q.val u := by
  have h1 := (C (p.mul q) q).2.2.2.2.2.1 ℂ u
  have h2 := (C p q).2.2.1
  have h3 := (C p q).2.2.2.2.2.1 ℂ u
  have h4 := (C q p).2.2.2.2.2.1 ℂ u
  rw [h1, h2, map_mul, ← h3, ← h4]

def artinGaloisDef_976 (l : List SearchProcedure) : SearchProcedure := l.foldr SearchProcedure.mul [(false, [])]

theorem prod_mem_lem_162 (C : IsMvpolyPolyDerivIffPred) (l : List SearchProcedure) (u : ℕ → ℂ) :
    (artinGaloisDef_976 l).val u = (l.map fun p => p.val u).prod := by
  induction l with
  | nil => simp [artinGaloisDef_976, SearchProcedure.val]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact artin_galois_mem_lem_24 C p _ u

theorem artin_galois_iff_lem_520 (C : IsMvpolyPolyDerivIffPred) {u u' : ℕ → ℂ} (h : CombinatoricsGraphNs772 u u') (p : SearchProcedure) : p.val u = 0 ↔ p.val u' = 0 := by
  rw [(C p p).2.2.2.2.2.1 ℂ u, (C p p).2.2.2.2.2.1 ℂ u']
  exact h _

theorem artin_galois_ne_zero_lem_656 (core_arithmetic_le_lem_1384 : IsConvexMeasureIffPred20) {p : SearchProcedure} {x : ℕ → ℂ} {t : ℂ} (ht : SchemesCurvesNs116 x t)
    (hp : ∃ t', p.val (computable_eq_lem_6 t' x) ≠ 0) : p.val (computable_eq_lem_6 t x) ≠ 0 :=
  fun h => ht ((core_arithmetic_le_lem_1384.relation x t).2 ⟨p, h, hp⟩)

theorem transfer (core_arithmetic_le_lem_1384 : IsConvexMeasureIffPred20) (C : IsMvpolyPolyDerivIffPred) {x x' : ℕ → ℂ} (hs : CombinatoricsGraphNs772 x x') {p : SearchProcedure}
    (hp : ∃ t, p.val (computable_eq_lem_6 t x) ≠ 0) : ∃ t, p.val (computable_eq_lem_6 t x') ≠ 0 := by
  obtain ⟨t, -, ht⟩ := core_arithmetic_le_lem_1384.avoid ℕ x ∅ Set.countable_empty
  obtain ⟨t', -, ht'⟩ := core_arithmetic_le_lem_1384.avoid ℕ x' ∅ Set.countable_empty
  exact ⟨t', fun h => artin_galois_ne_zero_lem_656 core_arithmetic_le_lem_1384 ht hp ((artin_galois_iff_lem_520 C (core_arithmetic_le_lem_1384.free x x' t t' hs ht ht') p).2 h)⟩

theorem matrix_linear_prop_of_matrix_lem (T : PolynomialRingsNs54) (core_arithmetic_le_lem_1384 : IsConvexMeasureIffPred20) (hK : IsArtinGaloisExistsPred18) (G : List SearchProcedure) (x : ℕ → ℂ) (t₁ : ℂ)
    (ht₁ : SchemesCurvesNs116 x t₁) (hG : ¬IsLinearRecurrenceExistsPred2 G (computable_eq_lem_6 t₁ x)) :
    ∃ p : SearchProcedure, (∃ t, p.val (computable_eq_lem_6 t x) ≠ 0) ∧ ∀ t, IsLinearRecurrenceExistsPred2 G (computable_eq_lem_6 t x) → p.val (computable_eq_lem_6 t x) = 0 := by
  classical
  by_contra hno
  push Not at hno
  have C := T.code
  obtain ⟨MatrixLinearNs332, -, IsConvexMeasureExistsPred82⟩ := (mvpoly_poly_eq_lem_20 T (core_arithmetic_eq_of_computable_lem_88 T (c := fun q : SearchProcedure => q) Computable.id)).1
  obtain ⟨h_step_hyp_63172, -, h_step_hyp_28710⟩ := (mvpoly_poly_eq_lem_20 T (core_arithmetic_eq_of_computable_lem_88 T (c := fun q : SearchProcedure => q) Computable.id)).2
  obtain ⟨PolynomialRingsNs856, -, h_eq_zero_hyp_4⟩ := (mvpoly_poly_eq_lem_20 T (core_arithmetic_eq_of_computable_lem_84 T (c := fun q : SearchProcedure => q) Computable.id)).2
  let nz : SearchProcedure → Prop := fun p => ∃ t, p.val (computable_eq_lem_6 t x) ≠ 0
  let F : SearchProcedure ⊕ SearchProcedure ⊕ Unit → List SearchProcedure := Sum.elim (fun q => if q.val x = 0 then MatrixLinearNs332 q else h_step_hyp_63172 q)
    (Sum.elim (fun p => if nz p then PolynomialRingsNs856 p else []) fun _ => G)
  let E' : ℕ → List SearchProcedure := fun i => (decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) i).elim [] F
  have h_exp_le_hyp_114 : ∀ s, E' (encode s) = F s := fun s => by
    show Option.elim (decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) (encode s)) [] F = F s
    rw [encodek]
    rfl
  have triv : ∀ u, IsLinearRecurrenceExistsPred2 [] u := fun u => ⟨u, by simp⟩
  have matrix_eq_lem_1888 : ∀ N, ∃ u, ∀ i ≤ N, IsLinearRecurrenceExistsPred2 (E' i) u := by
    intro N
    let Ps : List SearchProcedure := ((List.range (N + 1)).filterMap fun i =>
      (decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) i).bind fun s => s.elim (fun _ => none) (Sum.elim some fun _ => none)).filter
        fun p => decide (nz p)
    have hPs : ∀ p ∈ Ps, nz p := fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
    obtain ⟨t₀, -, ht₀⟩ := core_arithmetic_le_lem_1384.avoid ℕ x ∅ Set.countable_empty
    have hnz : nz (artinGaloisDef_976 Ps) := ⟨t₀, by
      rw [prod_mem_lem_162 C]
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨p, hp, hp0⟩ := List.mem_map.1 h0
      exact artin_galois_ne_zero_lem_656 core_arithmetic_le_lem_1384 ht₀ (hPs p hp) hp0⟩
    obtain ⟨t, h_le_hyp_1668, h_step_hyp_29500⟩ := hno _ hnz
    rw [prod_mem_lem_162 C] at h_step_hyp_29500
    refine ⟨computable_eq_lem_6 t x, fun i hi => ?_⟩
    cases hd : decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      exact triv _
    | some s =>
      have e : E' i = F s := by
        show Option.elim (decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      rcases s with q | p | _
      · by_cases hq : q.val x = 0
        · show IsLinearRecurrenceExistsPred2 (if q.val x = 0 then MatrixLinearNs332 q else h_step_hyp_63172 q) _
          rw [ite_eq_left hq]
          exact (IsConvexMeasureExistsPred82 q _).1 hq
        · show IsLinearRecurrenceExistsPred2 (if q.val x = 0 then MatrixLinearNs332 q else h_step_hyp_63172 q) _
          rw [ite_eq_right hq]
          exact (h_step_hyp_28710 q _).1 hq
      · by_cases hp : nz p
        · show IsLinearRecurrenceExistsPred2 (if nz p then PolynomialRingsNs856 p else []) _
          rw [ite_eq_left hp]
          refine (h_eq_zero_hyp_4 p _).1 fun h0 => h_step_hyp_29500 (List.prod_eq_zero (List.mem_map.2 ⟨p, ?_, h0⟩))
          exact List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
            by rw [hd]; rfl⟩, decide_eq_true hp⟩
        · show IsLinearRecurrenceExistsPred2 (if nz p then PolynomialRingsNs856 p else []) _
          rw [ite_eq_right hp]
          exact triv _
      · exact h_le_hyp_1668
  obtain ⟨u, hu⟩ := hK E' matrix_eq_lem_1888
  have h_step_hyp_50286 : CombinatoricsGraphNs772 x fun i => u (i + 1) := by
    intro P
    obtain ⟨r, hr, -⟩ := (C [] []).2.2.2.2.2.2 P
    have e1 : aeval x P = r.val x := by rw [← hr, (C r r).2.2.2.2.2.1 ℂ x]
    have e2 : aeval (fun i => u (i + 1)) P = r.val fun i => u (i + 1) := by
      rw [← hr, (C r r).2.2.2.2.2.1 ℂ (fun i => u (i + 1))]
    rw [e1, e2]
    have hF := hu (encode (Sum.inl r : SearchProcedure ⊕ SearchProcedure ⊕ Unit))
    rw [h_exp_le_hyp_114] at hF
    change IsLinearRecurrenceExistsPred2 (if r.val x = 0 then MatrixLinearNs332 r else h_step_hyp_63172 r) u at hF
    by_cases hr0 : r.val x = 0
    · rw [ite_eq_left hr0] at hF
      exact ⟨fun _ => (IsConvexMeasureExistsPred82 r u).2 hF, fun _ => hr0⟩
    · rw [ite_eq_right hr0] at hF
      exact ⟨fun h => absurd h hr0, fun h => absurd h ((h_step_hyp_28710 r u).2 hF)⟩
  have ht' : SchemesCurvesNs116 (fun i => u (i + 1)) (u 0) := by
    intro halg
    obtain ⟨p, hp0, hp⟩ := (core_arithmetic_le_lem_1384.relation _ _).1 halg
    have h_step_hyp_47488 : nz p := transfer core_arithmetic_le_lem_1384 C (fun P => (h_step_hyp_50286 P).symm) hp
    have hF := hu (encode (Sum.inr (Sum.inl p) : SearchProcedure ⊕ SearchProcedure ⊕ Unit))
    rw [h_exp_le_hyp_114] at hF
    change IsLinearRecurrenceExistsPred2 (if nz p then PolynomialRingsNs856 p else []) u at hF
    rw [ite_eq_left h_step_hyp_47488] at hF
    rw [core_arithmetic_exists_lem_254] at hp0
    exact (h_eq_zero_hyp_4 p u).2 hF hp0
  have h_coeff_eq_hyp_48 : IsLinearRecurrenceExistsPred2 G (computable_eq_lem_6 (u 0) fun i => u (i + 1)) := by
    rw [core_arithmetic_exists_lem_254]
    have hF := hu (encode (Sum.inr (Sum.inr ()) : SearchProcedure ⊕ SearchProcedure ⊕ Unit))
    rwa [h_exp_le_hyp_114] at hF
  exact hG (core_arithmetic_le_lem_1384.shadow G _ _ (core_arithmetic_le_lem_1384.free _ x _ _ (fun P => (h_step_hyp_50286 P).symm) ht' ht₁) h_coeff_eq_hyp_48)

end Arithmetic2.EffectiveForm.CoreArithmeticNs1992
