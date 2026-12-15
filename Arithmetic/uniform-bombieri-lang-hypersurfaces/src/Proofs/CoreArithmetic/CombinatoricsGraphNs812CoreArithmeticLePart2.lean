import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart5

namespace Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem core_arithmetic_le_of_abs_lem_60 {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : Arithmetic2.CoreArithmeticNs2806 ι V), a.ConvexMeasureSitesNs2 k → a.ConvexMeasureSitesNs2 k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))

theorem abs_le_lem_578 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (abs_le_lem_578 l x hx).trans (Nat.le_add_left _ _)

theorem abs_le_lem_1802 {α : Type} : ∀ (x : ArtinGaloisJoinNs α), 1 ≤ absDef_456 x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ absDef_456 x + absDef_456 y
    have := abs_le_lem_1802 x
    omega
  | .inf x y => by
    show 1 ≤ absDef_456 x + absDef_456 y
    have := abs_le_lem_1802 x
    omega

theorem core_arithmetic_eq_of_abs_lem_70 {α : Type} (x₀ : ArtinGaloisJoinNs α) : ∀ (l : List (ArtinGaloisJoinNs α)), ∀ x ∈ l, absDef_456 x ≤ absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show absDef_456 x ≤ absDef_456 y + absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (core_arithmetic_eq_of_abs_lem_70 x₀ l x hx).trans (Nat.le_add_left _ _)

theorem core_arithmetic_le_of_abs_lem_40 {α : Type} (x₀ : ArtinGaloisJoinNs α) : ∀ (l : List (ArtinGaloisJoinNs α)), l.length ≤ absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ absDef_456 y + absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
    have h1 := core_arithmetic_le_of_abs_lem_40 x₀ l
    have h2 := abs_le_lem_1802 y
    omega

theorem core_arithmetic_le_lem_5682 : IsCoreArithmeticLePred384 := by
  intro T hT k' hk r hr
  have h_le_hyp_14672 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have h_eq_hyp_7420 : (r.K T.o).CoreArithmeticNs186 (Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2 T.k) := ArtinGaloisJoinNs.CoreArithmeticNs186.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have h_step_hyp_46300 : (ArtinGaloisJoinNs.coreArithmeticDef_30 (ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ)))).CoreArithmeticNs186 (Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2 T.k) := h_eq_hyp_7420
  have hKs := (ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem _ _ _).1 h_step_hyp_46300
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have log_height_finrank_log_le_lem_8 : absDef_456 (r.K T.o) ≤ T.k :=
    (abs_le_lem_578 _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_30 (ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := log_height_finrank_log_le_lem_8
  refine ⟨ArtinGaloisJoinNs.CoreArithmeticNs186.mono (core_arithmetic_le_of_abs_lem_60 hk) hS, ArtinGaloisJoinNs.CoreArithmeticNs186.mono (core_arithmetic_le_of_abs_lem_60 hk) h_eq_hyp_7420, log_height_finrank_log_le_lem_8, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := core_arithmetic_le_of_abs_lem_40 (ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.CoreArithmeticNs186 (Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2 T.k) ∧
        (ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ)) : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)).CoreArithmeticNs186 (Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2 T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], ArtinGaloisJoinNs.CoreArithmeticNs186.mono (core_arithmetic_le_of_abs_lem_60 hk) hw'.1, ?_, ?_⟩
    · have h1 := core_arithmetic_eq_of_abs_lem_70 (ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.c r.ω r.γ)) _ _ hmem
      have h2 : absDef_456 f.P ≤ absDef_456 (f.P ⊓ ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (absDef_456 f.P) (absDef_456 (ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans h_le_hyp_14672⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))

end Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
