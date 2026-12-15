import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart7

namespace Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem core_arithmetic_eq_of_abs_lem : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (core_arithmetic_eq_of_abs_lem l x hx).trans (Nat.le_add_left _ _)

theorem core_arithmetic_le_of_abs_lem {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (core_arithmetic_le_of_abs_lem c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem core_arithmetic_prop_of_abs_lem_18 {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (core_arithmetic_prop_of_abs_lem_18 g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem core_arithmetic_le_lem_6760 : IsCoreArithmeticEqPred380 := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have h_mem_hyp_3504 : ∀ r ∈ T.rules, (up T s true r.S).CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have h_mem_hyp_1366 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have h_mem_hyp_1714 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have h_mem_hyp_2642 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have core_arithmetic_eq_lem_7230 : ∀ x ∈ IsCombinatoricsGraphIffPred16 T s, x.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h_mem_hyp_3504 r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_mem_hyp_3504 r hr, h_mem_hyp_1366 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_mem_hyp_3504 r hr, h_mem_hyp_1714 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_mem_hyp_3504 r hr, h_mem_hyp_2642 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have mvpoly_poly_ideal_exists_lem_42 : ∀ (b : Bool) x, absDef_456 (up T s b x) ≤ c * absDef_456 x := fun b x => hW T s m h b x
  have h_eq_hyp_6812 : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          absDef_456).sum ≤ c * (3 * absDef_456 (r.K T.o)) := by
    intro r hr
    have hS1 : absDef_456 (up T s true r.S) ≤ c := by simpa [WittSubspaceNs74.S, absDef_456] using mvpoly_poly_ideal_exists_lem_42 true r.S
    have hK := mvpoly_poly_ideal_exists_lem_42 false (r.K T.o)
    have matrix_linear_eq_lem_8968 : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          absDef_456).sum ≤ (r.pl.map fun f => c * (absDef_456 f.P + 1 + 1 + 1)).sum := by
      refine core_arithmetic_prop_of_abs_lem_18 _ _ _ r.pl fun f _ => ?_
      have h1 := mvpoly_poly_ideal_exists_lem_42 false f.P
      have h2 : absDef_456 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [absDef_456] using mvpoly_poly_ideal_exists_lem_42 true (.atom (.t r.z {f.ϖ} r.θ))
      show absDef_456 (up T s true r.S) + absDef_456 (up T s false f.P) +
        (absDef_456 (up T s true r.S) + absDef_456 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have log_height_finrank_log_le_lem_8 := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => absDef_456 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (absDef_456 f.P + 1)).sum :=
      core_arithmetic_le_of_abs_lem _ _ r.pl fun f _ => by
        have := PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.abs_exists_lem_324 f.P
        omega
    rw [List.sum_map_mul_left] at matrix_linear_eq_lem_8968 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * absDef_456 (r.K T.o) = c + c * (r.pl.map fun f => absDef_456 f.P + 1).sum := by rw [log_height_finrank_log_le_lem_8]; ring
    have e0 : absDef_456 (up T s true r.S ⊓ up T s false (r.K T.o)) =
        absDef_456 (up T s true r.S) + absDef_456 (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have h_le_hyp_7034 : ((IsCombinatoricsGraphIffPred16 T s).map absDef_456).sum ≤ 35 * m ^ 3 := by
    have h1 := core_arithmetic_prop_of_abs_lem_18 _ absDef_456 (fun r => c * (3 * absDef_456 (r.K T.o))) T.rules h_eq_hyp_6812
    have h2 : (T.rules.map fun r => c * (3 * absDef_456 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => absDef_456 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((IsCombinatoricsGraphIffPred16 T s).map absDef_456).sum ≤ c * 3 * (T.rules.map fun r => absDef_456 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨core_arithmetic_eq_lem_7230 x hx, (core_arithmetic_eq_of_abs_lem _ _ (List.mem_map_of_mem hx)).trans h_le_hyp_7034⟩, h_le_hyp_7034, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ IsCombinatoricsGraphIffPred16 T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

end Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
