import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic2584Part2
import Proofs.CoreArithmetic.EffectiveAbcEnginePrimeExistsPred244Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1428AbsLe98

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville E
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_le_lem_610 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem core_arithmetic_eq_of_abs_lem : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (core_arithmetic_eq_of_abs_lem l x hx).trans (Nat.le_add_left _ _)

private theorem core_arithmetic_le_of_abs_lem {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (core_arithmetic_le_of_abs_lem c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem core_arithmetic_prop_of_abs_lem_18 {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (core_arithmetic_prop_of_abs_lem_18 g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem core_arithmetic_eq_lem_7828 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

def IsCoreArithmeticLePred246 (T : WittSubspaceNs848) (polynomial_rings_prop_lem_952 : T.V → ℝ) (s : CoreArithmeticNs3364) : List (ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T)) := T.rules.flatMap fun r =>
  CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) :: (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s false f.P, CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T : WittSubspaceNs848} {polynomial_rings_prop_lem_952 : T.V → ℝ} {s : CoreArithmeticNs3364} {m : ℕ}

theorem core_arithmetic_prop_lem_1124 (h : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ polynomial_rings_prop_lem_952 r.z ∧ polynomial_rings_prop_lem_952 r.z ≤ T.k) {r : WittSubspaceNs74 T.ι T.V}
    (hr : r ∈ T.rules) : (CoreArithmeticNs2806.t r.z r.T (polynomial_rings_prop_lem_952 r.z) : CoreArithmeticNs2806 T.ι T.V).ConvexMeasureSitesNs2 T.k :=
  ⟨(show (CoreArithmeticNs2806.t r.z r.T r.θ : CoreArithmeticNs2806 T.ι T.V).ConvexMeasureSitesNs2 T.k from (h.wf.rule r hr).1).1, hl r hr⟩

theorem core_arithmetic_le_lem_500 (h : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ polynomial_rings_prop_lem_952 r.z ∧ polynomial_rings_prop_lem_952 r.z ≤ T.k) :
    (∀ x ∈ IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s, x.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) ∧ absDef_456 x ≤ 35 * m ^ 3) ∧
    ((IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s).map absDef_456).sum ≤ 35 * m ^ 3 ∧ ∀ r ∈ T.rules, CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ∈ IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s ∧
      (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s false (r.K T.o)) ∈ IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s ∧
      ∀ f ∈ r.pl, (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s false f.P) ∈ IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s ∧
        (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s := by
  have hk : T.k ≤ m := h.k
  have h_mem_hyp_3504 : ∀ r ∈ T.rules, (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)).CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) := fun r hr =>
    (ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_1274 T s m (core_arithmetic_eq_lem_13522 h) r.z r.T _ (core_arithmetic_prop_lem_1124 h hl hr)).mono fun _ ha => ha.1
  have h_mem_hyp_1366 : ∀ r ∈ T.rules, (CoreArithmeticNs2322.up T s false (r.K T.o)).CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) := fun r hr =>
    (ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_le_lem_2262 T s m (core_arithmetic_eq_lem_13522 h) _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have h_mem_hyp_1714 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (CoreArithmeticNs2322.up T s false f.P).CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) := fun r hr f hf =>
    (ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_le_lem_2262 T s m (core_arithmetic_eq_lem_13522 h) _ ((ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_2786 T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have h_mem_hyp_2642 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (CoreArithmeticNs2322.up T s true (.atom (.t r.z {f.ϖ} r.θ))).CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) := fun r hr f hf =>
    (ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_1274 T s m (core_arithmetic_eq_lem_13522 h) r.z {f.ϖ} r.θ ((ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_2202 T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have core_arithmetic_eq_lem_7230 : ∀ x ∈ IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s, x.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) := by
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
  have mvpoly_poly_ideal_exists_lem_42 : ∀ (b : Bool) x, absDef_456 (CoreArithmeticNs2322.up T s b x) ≤ c * absDef_456 x := fun b x => ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_2372 T s m (core_arithmetic_eq_lem_13522 h) b x
  have h_eq_hyp_6812 : ∀ r ∈ T.rules,
      ((CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) :: (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s false f.P, CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          absDef_456).sum ≤ c * (3 * absDef_456 (r.K T.o)) := by
    intro r hr
    have hS1 : absDef_456 (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) ≤ c := by simpa [combinatorics_graph_lt_lem_2, absDef_456] using mvpoly_poly_ideal_exists_lem_42 true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)
    have hK := mvpoly_poly_ideal_exists_lem_42 false (r.K T.o)
    have matrix_linear_eq_lem_8968 : ((r.pl.flatMap fun f =>
        [CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s false f.P, CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          absDef_456).sum ≤ (r.pl.map fun f => c * (absDef_456 f.P + 1 + 1 + 1)).sum := by
      refine core_arithmetic_prop_of_abs_lem_18 _ _ _ r.pl fun f _ => ?_
      have h1 := mvpoly_poly_ideal_exists_lem_42 false f.P
      have h2 : absDef_456 (CoreArithmeticNs2322.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [absDef_456] using mvpoly_poly_ideal_exists_lem_42 true (.atom (.t r.z {f.ϖ} r.θ))
      show absDef_456 (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) + absDef_456 (CoreArithmeticNs2322.up T s false f.P) +
        (absDef_456 (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) + absDef_456 (CoreArithmeticNs2322.up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have log_height_finrank_log_le_lem_8 := (ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_2786 T h.wf r hr).1
    have htwo : (r.pl.map fun f => absDef_456 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (absDef_456 f.P + 1)).sum :=
      core_arithmetic_le_of_abs_lem _ _ r.pl fun f _ => by
        have := PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.abs_exists_lem_324 f.P
        omega
    rw [List.sum_map_mul_left] at matrix_linear_eq_lem_8968 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * absDef_456 (r.K T.o) = c + c * (r.pl.map fun f => absDef_456 f.P + 1).sum := by rw [log_height_finrank_log_le_lem_8]; ring
    have e0 : absDef_456 (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s false (r.K T.o)) =
        absDef_456 (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) + absDef_456 (CoreArithmeticNs2322.up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have h_le_hyp_7034 : ((IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s).map absDef_456).sum ≤ 35 * m ^ 3 := by
    have h1 := core_arithmetic_prop_of_abs_lem_18 _ absDef_456 (fun r => c * (3 * absDef_456 (r.K T.o))) T.rules h_eq_hyp_6812
    have h2 : (T.rules.map fun r => c * (3 * absDef_456 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => absDef_456 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s).map absDef_456).sum ≤ c * 3 * (T.rules.map fun r => absDef_456 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨core_arithmetic_eq_lem_7230 x hx, (core_arithmetic_eq_of_abs_lem _ _ (List.mem_map_of_mem hx)).trans h_le_hyp_7034⟩, h_le_hyp_7034, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) :: (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s false f.P, CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) ⊓ CoreArithmeticNs2322.up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

section
variable {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : CoreArithmeticNs2322.CoreArithmeticNs940 T s m dp w ε)

theorem prime_spectrum_fin_place_ideal_iff_lem_2 (hH : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules)
    {f : ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) (S : L.𝔏) :
    L.primeDef_258 r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ * (f.g * s.N) * (ConvexMeasureNs2062.rel S (L.ev T false f.P) +
      ConvexMeasureNs2062.rel S (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set matrix_linear_eq_zero_of_norm_lem_2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, h_step_hyp_46178⟩ := ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_2786 T hH.wf r hr
  obtain ⟨h_step_hyp_22166, h_step_hyp_17754⟩ := h_step_hyp_46178 f hf
  have h_le_hyp_9422 : absDef_456 f.P ≤ T.k := ((ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_2202 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have h_eq_hyp_3822 := ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_le_lem_2262 T s m (core_arithmetic_eq_lem_13522 hH) f.P h_step_hyp_22166
  have h_eq_hyp_6792 := ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_le_lem_2262 T s m (core_arithmetic_eq_lem_13522 hH) (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨h_step_hyp_17754, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have log_height_finrank_log_le_lem_8 : absDef_456 (CoreArithmeticNs2322.up T s false f.P) + absDef_456 (CoreArithmeticNs2322.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_2372 T s m (core_arithmetic_eq_lem_13522 hH) false f.P
    have h2 := ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_2372 T s m (core_arithmetic_eq_lem_13522 hH) false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : absDef_456 (ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t T.o {f.ϖ} (f.g + r.θ)) : ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * absDef_456 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (h_le_hyp_9422.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * absDef_456 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.convex_measure_le_lem_3112 r hr f hf S (P ⊓ O) K
  have e2 := L.convex_measure_le_lem_498 r hr f hf (P ⊓ O) K
  have h_le_hyp_444 : P ⊓ O ≤ K := (ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_5314 T s L.val r).2 f hf
  rw [show ConvexMeasureNs2062.rel (P ⊓ O) K = 0 by simp [ConvexMeasureNs2062.rel, inf_eq_left.mpr h_le_hyp_444], mul_zero] at e2
  have matrix_linear_eq_lem_9940 := L.convex_measure_le_lem_662 r hr f hf (CoreArithmeticNs2322.up T s false f.P) (CoreArithmeticNs2322.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have matrix_linear_eq_lem_662 := L.convex_measure_le_lem_3112 r hr f hf S matrix_linear_eq_zero_of_norm_lem_2 O
  have matrix_linear_eq_lem_8308 := L.convex_measure_le_lem_498 r hr f hf S P
  have core_arithmetic_eq_lem_18972 := L.convex_measure_le_lem_498 r hr f hf S matrix_linear_eq_zero_of_norm_lem_2
  have h_eq_hyp_5750 : L.primeDef_258 r f matrix_linear_eq_zero_of_norm_lem_2 O ≤ 7 * w * ε :=
    (coreArithmeticDef_1872 L).core_arithmetic_le_lem_4420 (core_arithmetic_eq_lem_13522 hH) hε hw r hr f hf
  have witt_subspace_eq_lem_2668 : L.io P O ≤ 3 * w * ε := (coreArithmeticDef_1872 L).core_arithmetic_le_lem_6534 hε none _ _ h_eq_hyp_3822 h_eq_hyp_6792 log_height_finrank_log_le_lem_8
  change L.primeDef_258 r f S (P ⊓ O) ≤ L.primeDef_258 r f S P + L.primeDef_258 r f S O + L.io P O at matrix_linear_eq_lem_9940
  change L.io P O ≤ 3 * w * ε at witt_subspace_eq_lem_2668
  change L.primeDef_258 r f S K ≤ c * (ConvexMeasureNs2062.rel S P + ConvexMeasureNs2062.rel S matrix_linear_eq_zero_of_norm_lem_2) + 10 * w * ε
  rw [mul_add]
  linarith

theorem matrix_linear_eq_lem_9232 (hH : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ polynomial_rings_prop_lem_952 r.z ∧ polynomial_rings_prop_lem_952 r.z ≤ T.k) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w)
    {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false f.P) +
        ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum +
        14 * (m : ℝ) * (w : ℝ) * ε / s.N := by
  obtain ⟨-, -, h_le_hyp_4358, -, -, hlen, -⟩ := ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_2202 T hH.wf T.k le_rfl r hr
  have hN := s.convex_measure_le_lem_744
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.core_arithmetic_mem_lem_184
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have h_le_hyp_4530 : 1 ≤ m := by exact_mod_cast hm1
  have artin_galois_eq_lem_8704 := hH.k
  have h_eq_hyp_4028 : (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)).CoreArithmeticNs186 (fun a => CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ CoreArithmeticNs2322.ArtinGaloisNs1958.absDef_18 T (some r.z) a) :=
    ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_1274 T s m (core_arithmetic_eq_lem_13522 hH) r.z r.T _ (core_arithmetic_prop_lem_1124 hH hl hr)
  have h_eq_hyp_7420 : (CoreArithmeticNs2322.up T s false (r.K T.o)).CoreArithmeticNs186 (fun a => CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ CoreArithmeticNs2322.ArtinGaloisNs1958.absDef_18 T none a) :=
    ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_le_lem_2262 T s m (core_arithmetic_eq_lem_13522 hH) (r.K T.o) (hH.wf.rule r hr).2.1
  have h_step_hyp_46938 : absDef_456 (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) ≤ 7 * m ^ 2 := by
    have h1 : absDef_456 (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) ≤ 7 * m ^ 2 * absDef_456 (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r) :=
      ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_2372 T s m (core_arithmetic_eq_lem_13522 hH) true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)
    simpa [combinatorics_graph_lt_lem_2, absDef_456] using h1
  have h_step_hyp_15320 : absDef_456 (CoreArithmeticNs2322.up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := ExplicitBounds.CoreArithmeticNs1428.combinatorics_graph_eq_lem_2372 T s m (core_arithmetic_eq_lem_13522 hH) false (r.K T.o)
    have h2 : absDef_456 (r.K T.o) ≤ m := h_le_hyp_4358.trans artin_galois_eq_lem_8704
    calc absDef_456 (CoreArithmeticNs2322.up T s false (r.K T.o)) ≤ 7 * m ^ 2 * absDef_456 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have h_le_hyp_10670 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right h_le_hyp_4530 (by norm_num)
  have log_height_finrank_log_le_lem_8 : absDef_456 (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) + absDef_456 (CoreArithmeticNs2322.up T s false (r.K T.o)) ≤ w := by omega
  have h_eq_hyp_4572 : ((CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)).eval L.val ⊔ (CoreArithmeticNs2322.up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s r.ω r.γ) ≤ (CoreArithmeticNs2322.up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.CoreArithmeticNs3364.M T.dep s : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T)).eval L.val ⊓ L.val (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s r.ω r.γ)) ⊔
        (G.CoreArithmeticNs3364.CoreArithmeticNs16 T.dep s : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T)).eval L.val ≤ (CoreArithmeticNs2322.up T s false (r.K T.o)).eval L.val :=
      (ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_5314 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_146 T s L.val true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_146 T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have h_eq_hyp_7418 : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.primeDef_258 r f (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.convex_measure_eq_lem_632 r hr _ _ (h_eq_hyp_4028.mono fun _ h => h.1) (h_eq_hyp_7420.mono fun _ h => h.1) (h_eq_hyp_4028.mono fun _ h => h.2)
      (h_eq_hyp_7420.mono fun _ h => h.2) log_height_finrank_log_le_lem_8
      (fun β => (ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_146 T s L.val true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)).trans (ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_178 T s L.val β)) h_eq_hyp_4572
  have hTS : -((3 * (absDef_456 (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) :=
    (coreArithmeticDef_1872 L).core_arithmetic_le_lem_912 (some r.z) _ h_eq_hyp_4028 ((Nat.le_add_right _ _).trans log_height_finrank_log_le_lem_8)
  have hTK : -((3 * (absDef_456 (CoreArithmeticNs2322.up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    (coreArithmeticDef_1872 L).core_arithmetic_le_lem_912 none _ h_eq_hyp_7420 ((Nat.le_add_left _ _).trans log_height_finrank_log_le_lem_8)
  have h_le_hyp_3360 : (absDef_456 (CoreArithmeticNs2322.up T s true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) : ℝ) + absDef_456 (CoreArithmeticNs2322.up T s false (r.K T.o)) ≤ w := by exact_mod_cast log_height_finrank_log_le_lem_8
  have h_step_hyp_49996 : -L.Ψ (some r.z) (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_3360 hε
    nlinarith
  have h_eq_hyp_3012 : (r.pl.map fun f => L.primeDef_258 r f (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false f.P) +
        ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := core_arithmetic_le_lem_610 r.pl (fun f => L.primeDef_258 r f (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false f.P) +
        ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := prime_spectrum_fin_place_ideal_iff_lem_2 L hH hε hw hr hf (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r))
        linarith
    rwa [core_arithmetic_eq_lem_7828] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact core_arithmetic_eq_lem_7828 _ _ _
  rw [hC] at h_eq_hyp_7418
  have h_le_hyp_10328 : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans artin_galois_eq_lem_8704
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h_le_hyp_946 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_10328 hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have log_height_le_lem_26 : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, log_height_le_lem_26]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

theorem abs_prop_of_prime_zmod_lem {𝒲 : List (ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T))} (hε : 0 ≤ ε) (hw : ∀ x ∈ 𝒲, absDef_456 x ≤ w) {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} (ζ : Heights.SchemesCurvesNs758 W T.n) (σ : ℝ)
    (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_step_hyp_24732 : L.IsAbsExistsPred308 T 𝒲 ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V)) (h₁ : CoreArithmeticNs2322.up T s b u ∈ 𝒲) (h₂ : (CoreArithmeticNs2322.up T s b u ⊓ CoreArithmeticNs2322.up T s b' u') ∈ 𝒲) :
    |ConvexMeasureNs2062.rel (L.ev T b u) (L.ev T b' u') - ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' u) (G.zmodDef_250 s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have log_height_finrank_log_le_lem_8 : ∀ x ∈ 𝒲, (absDef_456 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (h_step_hyp_24732 _ h₁) (log_height_finrank_log_le_lem_8 _ h₁)
  have e₂ := le_trans (h_step_hyp_24732 _ h₂) (log_height_finrank_log_le_lem_8 _ h₂)
  rw [ExplicitBounds.CoreArithmeticNs1428.zmod_eq_of_prime_lem_40 T s p W ζ σ E y' hy b u, ExplicitBounds.CoreArithmeticNs1428.zmod_eq_of_prime_lem_40 T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (ExplicitBounds.abs_le_lem_978 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
end

theorem core_arithmetic_prop_lem_3180 {Q : ℕ} {J : ℝ} (hH : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ polynomial_rings_prop_lem_952 r.z ∧ polynomial_rings_prop_lem_952 r.z ≤ T.k)
    (h_lt_hyp_1466 : 0 ≤ J) (hF : IsPrimeExistsPred244 T s m Q J (IsCoreArithmeticLePred246 T polynomial_rings_prop_lem_952 s)) : IsPrimeZmodExistsPred8 T polynomial_rings_prop_lem_952 s m Q J := by
  have hT := hH.wf
  intro M hM h_matrix_hyp_10
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, h_step_hyp_36240⟩ := hF M hM h_matrix_hyp_10
  have h_lt_hyp_600 : 0 < J := ExplicitBounds.core_arithmetic_lt_of_prime_lem_2 hq h_lt_hyp_1466 norm_le_lem_540
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_step_hyp_36240 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, h_step_hyp_26672⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, fun y' hy' => ?_⟩
  have h0 := ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_eq_zero_lem_798 T _ J q y e p y' hT hV hy'
  obtain ⟨core_arithmetic_eq_lem_7230, -, hmem⟩ := core_arithmetic_le_lem_500 hH hl
  have key := abs_prop_of_prime_zmod_lem L (by positivity) (fun x hx => (core_arithmetic_eq_lem_7230 x hx).2) ζ σ E y' h0 (h_step_hyp_26672 y' hy')
  have core_arithmetic_prop_of_abs_lem_6 := ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_2228 T _ J q y e hT h_lt_hyp_600 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_eq_hyp_6812 := matrix_linear_eq_lem_9232 L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := ExplicitBounds.CoreArithmeticNs1428.core_arithmetic_le_lem_2202 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ∧ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_eq_hyp_8490 := core_arithmetic_prop_of_abs_lem_6 r hr f hf
    have h2' := matrix_linear_eq_lem_8968 f hf
    refine ⟨mul_nonneg h_eq_hyp_8490.1 h2'.1, ?_⟩
    have := mul_le_mul h_eq_hyp_8490.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨val_fld_5594, hC⟩ := ExplicitBounds.core_arithmetic_le_lem_272 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := ExplicitBounds.abs_le_lem_2186 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g)
    (fun f => ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false f.P))
    (fun f => ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (G.zmodDef_250 s ζ E σ y' f.P))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (G.zmodDef_250 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ConvexMeasureNs2062.rel (L.ev T true (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (L.ev T false (r.K T.o)))
    (ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' (combinatorics_graph_lt_lem_2 polynomial_rings_prop_lem_952 r)) (G.zmodDef_250 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) h_eq_hyp_6812
  have he := ExplicitBounds.CoreArithmeticNs1428.abs_le_lem_98 T.k m _ r.γ s.N hk hH.k hH.core_arithmetic_mem_lem_184 val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)

theorem core_arithmetic_prop_lem_348 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {S : ExplicitBounds.CoreArithmeticNs1672 d T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : ExplicitBounds.CoreArithmeticNs3364.CoreArithmeticNs490 S b C J t (100 * m ^ 3)) (hH : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ polynomial_rings_prop_lem_952 r.z ∧ polynomial_rings_prop_lem_952 r.z ≤ T.k)
    (h_lt_hyp_1466 : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : IsPrimeZmodExistsPred8 T polynomial_rings_prop_lem_952 s m Q J :=
  have ok := core_arithmetic_le_lem_500 hH hl
  core_arithmetic_prop_lem_3180 hH hl h_lt_hyp_1466 (core_arithmetic_prop_lem_1488 pre hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)

end Arithmetic2.EffectiveAbcEngine
