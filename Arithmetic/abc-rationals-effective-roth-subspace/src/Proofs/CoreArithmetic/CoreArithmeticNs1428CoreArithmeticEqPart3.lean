import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticStruct68

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1428
open PlacedTensorLiouville Arithmetic2
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_eq_of_abs_lem_6 {ι V : Type} {k k' : ℕ} (h : k ≤ k') :
    ∀ a : Arithmetic2.CoreArithmeticNs2806 ι V, a.ConvexMeasureSitesNs2 k → a.ConvexMeasureSitesNs2 k'
  | .t _ _ _, ⟨hT, h0, hθ⟩ => ⟨hT, h0, hθ.trans (by exact_mod_cast h)⟩
  | .c _ _, ⟨hω, h_step_hyp_25444, h0, hγ⟩ => ⟨hω, h_step_hyp_25444, h0, hγ.trans (by exact_mod_cast h)⟩

private theorem polynomial_rings_eq_lem_950 {α : Type} (x y : ArtinGaloisJoinNs α) : absDef_456 (x ⊓ y) = absDef_456 x + absDef_456 y := rfl

private theorem polynomial_rings_eq_of_abs_lem_10 {α : Type} (x₀ : ArtinGaloisJoinNs α) (l : List (ArtinGaloisJoinNs α)) :
    absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) = (l.map absDef_456).sum + absDef_456 x₀ := by
  induction l with
  | nil => simp [ArtinGaloisJoinNs.coreArithmeticDef_30]
  | cons y l ih =>
    change absDef_456 y + absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem core_arithmetic_eq_lem_10334 {α β : Type} (g : α → List β) (c : β → ℕ) (l : List α) :
    ((l.flatMap g).map c).sum = (l.map fun a => ((g a).map c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem core_arithmetic_le_lem_2202 : IsCoreArithmeticLePred386 := by
  intro T hT k' hk r hr
  have h_le_hyp_14672 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hsize : absDef_456 (r.K T.o) ≤ T.k :=
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size
  have h_eq_hyp_7420 : (r.K T.o).CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 T.k) := hK.mono fun _ ha => ha.1
  rw [WittSubspaceNs74.K, ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem] at h_eq_hyp_7420
  obtain ⟨⟨-, -, h_le_hyp_8336, hγ⟩, h_eq_hyp_3012⟩ := h_eq_hyp_7420
  have h_step_hyp_29076 := hsize
  rw [WittSubspaceNs74.K, polynomial_rings_eq_of_abs_lem_10] at h_step_hyp_29076
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  refine ⟨hS.mono (core_arithmetic_eq_of_abs_lem_6 hk), hK.mono fun a ha => core_arithmetic_eq_of_abs_lem_6 hk a ha.1, hsize, h_le_hyp_8336,
    hγ, ?_, fun f hf => ?_⟩
  · have hlen := List.length_le_sum_of_one_le
      ((r.pl.map
          fun f => f.P ⊓ ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ))).map absDef_456)
      (by simp [MatrixLinearNs1650.ConvexMeasureNs1770.abs_exists_lem_324])
    simp only [List.length_map] at hlen
    omega
  · have hmem := List.mem_map_of_mem (f := fun f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V =>
      f.P ⊓ ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ))) hf
    obtain ⟨hP, -, -, h_step_hyp_43048⟩ := h_eq_hyp_3012 _ hmem
    have h_step_hyp_114 := List.le_sum_of_mem (List.mem_map_of_mem (f := absDef_456) hmem)
    rw [polynomial_rings_eq_lem_950] at h_step_hyp_114
    exact ⟨(hg f hf).2, by linarith, hP.mono (core_arithmetic_eq_of_abs_lem_6 hk), by omega,
      ⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans h_le_hyp_14672⟩⟩

theorem core_arithmetic_mem_lem_170 : IsCoreArithmeticEqPred1536 := by
  intro hW h_step_hyp_12804 h_step_hyp_58584 hR hQ T s m h
  have core_arithmetic_eq_lem_7230 : ∀ x ∈ coreArithmeticDef_1182 T s, x.CoreArithmeticNs186 (CoreArithmeticNs1098.MatrixLinearNs106 T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    have hS : (coreArithmeticDef_440 T s true r.S).CoreArithmeticNs186 (CoreArithmeticNs1098.MatrixLinearNs106 T m) :=
      (h_step_hyp_58584 T s m h r.z r.T r.θ (h.val_fld_320.rule r hr).1).mono
          fun _ ha => ha.1
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨f, hf, rfl | rfl⟩
    · exact hS
    · exact ⟨hS, (h_step_hyp_12804 T s m h _ (h.val_fld_320.rule r hr).2.1).mono fun _ ha => ha.1⟩
    · exact ⟨hS, (h_step_hyp_12804 T s m h _ ((hR T h.val_fld_320 r hr).2 f hf).1).mono fun _ ha => ha.1⟩
    · have ht := ((hQ T h.val_fld_320 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
      exact ⟨hS, (h_step_hyp_58584 T s m h r.z {f.ϖ} r.θ ht).mono fun _ ha => ha.1⟩
  set c := 7 * m ^ 2
  have mvpoly_poly_ideal_exists_lem_42 : ∀ b x, absDef_456 (coreArithmeticDef_440 T s b x) ≤ c * absDef_456 x := hW T s m h
  have h_step_hyp_13936 : ∀ b a, absDef_456 (coreArithmeticDef_440 T s b (.atom a)) ≤ c := fun b a => by
    simpa [absDef_456] using mvpoly_poly_ideal_exists_lem_42 b (.atom a)
  have h_le_hyp_7034 : ((coreArithmeticDef_1182 T s).map absDef_456).sum ≤ 35 * m ^ 3 := calc
    ((coreArithmeticDef_1182 T s).map absDef_456).sum ≤ (T.rules.map fun r => c * 3 * absDef_456 (r.K T.o)).sum := by
      rw [coreArithmeticDef_1182, core_arithmetic_eq_lem_10334]
      refine List.sum_le_sum fun r hr => ?_
      have hS : absDef_456 (coreArithmeticDef_440 T s true r.S) ≤ c := h_step_hyp_13936 true _
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, polynomial_rings_eq_lem_950, core_arithmetic_eq_lem_10334]
      calc _ ≤ c + (c + c * absDef_456 (r.K T.o) + (r.pl.map
          fun f => 2 * c * (absDef_456 f.P + 1)).sum) := by
            refine add_le_add hS (add_le_add (add_le_add hS (mvpoly_poly_ideal_exists_lem_42 _ _)) (List.sum_le_sum ?_))
            intro f _
            rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
              List.sum_nil, polynomial_rings_eq_lem_950, polynomial_rings_eq_lem_950]
            have := mvpoly_poly_ideal_exists_lem_42 false f.P
            have := h_step_hyp_13936 true (.t r.z {f.ϖ} r.θ)
            have := Nat.mul_le_mul_left c (MatrixLinearNs1650.ConvexMeasureNs1770.abs_exists_lem_324 f.P)
            linarith
        _ = c * 3 * absDef_456 (r.K T.o) := by
            rw [List.sum_map_mul_left, (hR T h.val_fld_320 r hr).1]
            ring
    _ = c * 3 * (T.rules.map fun r => absDef_456 (r.K T.o)).sum := List.sum_map_mul_left ..
    _ ≤ c * 3 * m := Nat.mul_le_mul_left _ (h.val_fld_320.size.trans h.mvpoly_poly_le_lem_180)
    _ = 21 * m ^ 3 := by simp only [c]; ring
    _ ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  refine ⟨fun x hx => ⟨core_arithmetic_eq_lem_7230 x hx, (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans h_le_hyp_7034⟩,
    h_le_hyp_7034, fun r hr => ?_⟩
  have hmem : ∀ x, x ∈ _ → x ∈ coreArithmeticDef_1182 T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨hmem _ List.mem_cons_self, hmem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun f hf => ⟨hmem _ ?_, hmem _ ?_⟩⟩ <;>
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩))

end ExplicitBounds.CoreArithmeticNs1428
