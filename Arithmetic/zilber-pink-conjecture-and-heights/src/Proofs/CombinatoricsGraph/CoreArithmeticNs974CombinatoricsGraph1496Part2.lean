module

public import Proofs.CoreArithmetic.CoreArithmeticNs974ConvexMeasureEqPart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2668CoreArithmetic436Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
open CoreArithmeticNs3752 CoreArithmeticNs2668
open Flat (PolynomialRingsNs1990)

theorem combinatorics_graph_prop_lem_1496 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (F : Flat) {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I]
    [MulAction.IsPretransitive Γ I] (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ}
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ}
    (hw : ∀ v g x, wt v (ρ v g x) = wt v x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlaneR2)
    (q : V) : (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 T wt + ((PolynomialRingsNs1990 fun v : (insert q S : Finset V) => y v) -
      PolynomialRingsNs1990 fun v : S => y v) * Real.log (Fintype.card I) ≤
      (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 (coreArithmeticDef_2098 {u} q c T) fun v a => wt v a.1 := by
  classical
  rw [← le_sub_iff_add_le]
  refine (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).core_arithmetic_le_lem_5426 h0 wt fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l * (τ v l : ℝ)
  have h_step_hyp_33864 : TensorRestricts (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) (core_arithmetic_prop_lem_2 T wt n b) :=
    core_arithmetic_prop_lem_1096 (fun v a => CoreArithmeticNs840 a (τ v)) (fun _ a => a) (fun x hx => by
      beta_reduce at hx
      have hs : ∀ v, ∑ i, wt v (x v i) = b v := fun v => (hx v).sum_mem_lem_2 (wt v)
      simp [core_arithmetic_eq_lem_1154, core_arithmetic_prop_lem_2, hx, hs])
      fun x hx => (core_arithmetic_ne_zero_lem_434 hx).1
  have val_fld_5594 := h_step_hyp_33864.matrix_linear_ne_zero_lem_18 hτ
  haveI : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) :=
    ⟨fun x x' => ⟨_, funext fun i => (MulAction.exists_smul_eq Γ (x i) (x' i)).choose_spec⟩⟩
  have hSn : ∀ v ∉ S, ∀ (x : ∀ v, Fin n → X v) a, core_arithmetic_prop_lem_2 T wt n b (Function.update x v a) =
      core_arithmetic_prop_lem_2 T wt n b x := by
    intro v core_arithmetic_eq_lem_15176 x a
    have hs : ∀ w, ∑ i, wt w (Function.update x v a w i) = ∑ i, wt w (x w i) := fun w => by
      rcases eq_or_ne w v with rfl | h
      · simp [hS' _ core_arithmetic_eq_lem_15176]
      · rw [Function.update_of_ne h]
    have hp : tensorPower n T (Function.update x v a) = tensorPower n T x := prod_congr rfl fun i _ => by
      show T (fun w => Function.update x v a w i) = T fun w => x w i
      rw [show (fun w => Function.update x v a w i) = Function.update (fun w => x w i) v (a i) from
        funext fun w => Function.apply_update (fun w (z : Fin n → X w) => z i) x v a w, hS v core_arithmetic_eq_lem_15176]
    simp only [core_arithmetic_prop_lem_2, hs, hp]
  have h2 := combinatorics_graph_eq_lem_3722 F (fun v => MonoidHom.mk' (fun g : Fin n → Γ =>
      Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext; simp [Equiv.Perm.mul_apply])
    (core_arithmetic_prop_lem_2 T wt n b) val_fld_5594 (fun g x => by simp [core_arithmetic_prop_lem_2, tensorPower, hw, hT]) S hSn hu (fun v a i => c v (a i))
    (fun g x => funext fun i => by simp [hc, Pi.smul_apply']) y q
  have hsup : ∀ z, coreArithmeticDef_2098 {u} q (fun v a i => c v (a i)) (core_arithmetic_prop_lem_2 T wt n b) z ≠ 0 →
      ∀ v, ∑ i, wt v ((z v).1 i) = b v := fun z hz v => by_contra fun core_arithmetic_eq_lem_15176 => hz (by
        simp only [coreArithmeticDef_2098, core_arithmetic_prop_lem_2]; split_ifs with h1 h2 <;> first | rfl | exact absurd (h2 v) core_arithmetic_eq_lem_15176)
  have h3 := (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).core_arithmetic_le_of_sum_lem_24
    ((core_arithmetic_prop_lem_436 (c := c) (singleton_nonempty u) (by simp) q).matrix_linear_ne_zero_lem_18 h0) (fun v a => wt v a.1)
    ((core_arithmetic_prop_lem_436 (singleton_nonempty u) (by simp) q).matrix_linear_ne_zero_lem_18 val_fld_5594)
    (fun v (z : (Fin n → X v) × (Fin n → I)) => ∑ i, wt v (z.1 i) = b v)
    (fun _ z i => (z.1 i, z.2 i))
    (fun z hz => by
      beta_reduce at hz; rw [core_arithmetic_eq_lem_6934]; simp [coreArithmeticDef_2098, core_arithmetic_prop_lem_2, hz])
    hsup (w := ∑ v, b v) fun z hz => (sum_congr rfl fun v _ => (hsup z hz v).symm).le
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  have h1 := F.toLogPlacedTensorCost.tensor_liouville_le_lem_2 h_step_hyp_33864 y
  simp only [core_arithmetic_eq_lem_6898] at h3 ⊢
  have h4 : IsSumEqPred24 wt τ = ∑ v, b v := rfl
  linarith

variable (F : Flat) (a : CoreArithmeticNs3752) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
  (c : a.X v₀ → M)
  (q : Q → EuclideanPlaneR2)

open Classical in
def IsCombinatoricsGraphMemPred2 (D : Finset Q) (z : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def IsCombinatoricsGraphEqPred30 (S : Finset a.V) (D : Finset Q) : Finset (a.IsTensorLiouvillePropPred4 v₀ c q).V := S.disjSum D

private theorem combinatorics_graph_mem_lem_142 {D : Finset Q} {z : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ c q).X v}
    (h : IsCombinatoricsGraphMemPred2 a v₀ c q D z ≠ 0) : ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) :=
  fun p hp => by_contra fun hn => h (by rw [IsCombinatoricsGraphMemPred2, if_neg fun h' => hn (h' p hp)])

theorem sum_eq_lem_1594 (z : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ c q).X v) :
    (a.IsTensorLiouvillePropPred4 v₀ c q).witt_subspace_eq_lem_40 z = a.witt_subspace_eq_lem_40 fun v => z (.inl v) := by
  unfold CoreArithmeticNs3752.witt_subspace_eq_lem_40
  congr 1
  exact (Fintype.sum_sum_type _).trans (by simp [CoreArithmeticNs3752.IsTensorLiouvillePropPred4])

theorem combinatorics_graph_eq_lem_2426 : IsCombinatoricsGraphMemPred2 a v₀ c q univ = (a.IsTensorLiouvillePropPred4 v₀ c q).T := by
  funext z; simp only [IsCombinatoricsGraphMemPred2, CoreArithmeticNs3752.IsTensorLiouvillePropPred4]; congr 1; simp

open Classical in
theorem combinatorics_graph_eq_lem_1912 (D : Finset Q) (p : Q) (z : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ c q).X v) :
    IsCombinatoricsGraphMemPred2 a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then IsCombinatoricsGraphMemPred2 a v₀ c q D z else 0 := by
  simp [IsCombinatoricsGraphMemPred2, ite_and]

theorem combinatorics_graph_eq_lem_1174 (S : Finset a.V) (D : Finset Q) (p : Q) :
    IsCombinatoricsGraphEqPred30 a v₀ c q S (insert p D) = insert (.inr p) (IsCombinatoricsGraphEqPred30 a v₀ c q S D) := by
  unfold IsCombinatoricsGraphEqPred30 CoreArithmeticNs3752.IsTensorLiouvillePropPred4
  ext (v | v) <;> simp

theorem combinatorics_graph_eq_lem_266 (S : Finset a.V) :
    (PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ c q S ∅ => (a.IsTensorLiouvillePropPred4 v₀ c q).y v) = PolynomialRingsNs1990 fun v : S => a.y v :=
  convex_measure_le_lem_560 _ _ (by ext; unfold IsCombinatoricsGraphEqPred30 CoreArithmeticNs3752.IsTensorLiouvillePropPred4; simp [Sum.exists])

theorem combinatorics_graph_eq_lem_3074 (S : Finset a.V) :
    (PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ c q S univ => (a.IsTensorLiouvillePropPred4 v₀ c q).y v) =
      PolynomialRingsNs1990 (Sum.elim (fun v : S => a.y v) q) :=
  convex_measure_le_lem_560 _ _ (by ext; unfold IsCombinatoricsGraphEqPred30 CoreArithmeticNs3752.IsTensorLiouvillePropPred4; simp [Sum.exists])

theorem combinatorics_graph_prop_lem_802 (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.CoreArithmeticNs24 ((a.IsTensorLiouvillePropPred4 v₀ c q).IsCoreArithmeticEqPred1516 (IsCombinatoricsGraphMemPred2 a v₀ c q D)) := by
  refine CoreArithmeticNs24.core_arithmetic_prop_lem_1686 ⟨a.V ⊕ Q, Sum.elim a.y q, Sum.inl, id, fun _ => rfl, fun _ => rfl,
    fun z x x' => Sum.elim (fun v => x' (.inl v) = x v)
      (fun p => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp) z,
    ?_⟩ ?_ ?_ ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · simp [h v rfl, h' (.inl v) rfl]
    · simp [h' (.inr p) rfl]
  · intro x x' h0 hA
    obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(if_pos (combinatorics_graph_mem_lem_142 a v₀ c q h0)).symm, (sum_eq_lem_1594 a v₀ c q x').ge⟩
  · intro x x₁ x₂ h1 h2 hA1 hA2
    ext (v | p)
    · exact Eq.trans (hA1 (.inl v)) (Eq.symm (hA2 (.inl v)))
    · by_cases hp : p ∈ D
      · rw [combinatorics_graph_mem_lem_142 a v₀ c q h1 p hp, combinatorics_graph_mem_lem_142 a v₀ c q h2 p hp]
        exact congrArg c (Eq.trans (hA1 (.inl v₀)) (Eq.symm (hA2 (.inl v₀))))
      · exact Eq.trans (hA1 (.inr p) hp) (Eq.symm (hA2 (.inr p) hp))
  · intro x hx
    refine ⟨fun | .inl v => x v | .inr p => if hp : p ∈ D then c (x v₀) else m₀ p hp, ?_, ?_⟩
    · simp only [CoreArithmeticNs3752.IsCoreArithmeticEqPred1516]
      rwa [IsCombinatoricsGraphMemPred2, if_pos fun p hp => by simp [hp]; rfl]
    · rintro (v | p)
      exacts [rfl, fun hp => dif_neg hp]

theorem combinatorics_graph_ne_zero_lem_70 (h0 : a.T ≠ 0) (D : Finset Q) : IsCombinatoricsGraphMemPred2 a v₀ c q D ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun | .inl v => x v | .inr _ => c (x v₀), ?_⟩
  simp [IsCombinatoricsGraphMemPred2]
  exact ⟨fun _ _ => rfl, hx⟩

theorem combinatorics_graph_eq_lem_3322 : a.CoreArithmeticNs24 (a.IsTensorLiouvillePropPred4 v₀ c q) := by
  have := combinatorics_graph_prop_lem_802 a v₀ c q univ fun p hp => (hp (mem_univ p)).elim
  rwa [combinatorics_graph_eq_lem_2426] at this

def combinatoricsGraphDef_392 (D : Finset Q) : ℝ := ((a.IsTensorLiouvillePropPred4 v₀ c q).IsCoreArithmeticEqPred1516 (IsCombinatoricsGraphMemPred2 a v₀ c q D)).IsMatrixDetNeZeroPred8 F

private theorem combinatorics_graph_eq_lem_1582 (D : Finset Q) : combinatoricsGraphDef_392 F a v₀ c q D =
    (coreArithmeticDef_2422 F.toLogPlacedTensorCost (a.IsTensorLiouvillePropPred4 v₀ c q).y).IsAbsExistsPred88 (IsCombinatoricsGraphMemPred2 a v₀ c q D) (a.IsTensorLiouvillePropPred4 v₀ c q).wt + a.polynomial_rings_lt_lem_158 := rfl

theorem combinatorics_graph_eq_lem_810 (h0 : a.T ≠ 0) : combinatoricsGraphDef_392 F a v₀ c q ∅ = a.IsMatrixDetNeZeroPred8 F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have h1 : ((a.IsTensorLiouvillePropPred4 v₀ c q).IsCoreArithmeticEqPred1516 (IsCombinatoricsGraphMemPred2 a v₀ c q ∅)).CoreArithmeticNs24 a :=
    CoreArithmeticNs24.convex_measure_prop_lem_1706 Sum.inl (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun z _ => if_pos (by simp))
      (fun _ _ _ => trivial) fun z _ => (sum_eq_lem_1594 a v₀ c q z).le
  exact le_antisymm (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F h1 (combinatorics_graph_ne_zero_lem_70 a v₀ c q h0 ∅))
    (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F (combinatorics_graph_prop_lem_802 a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem combinatorics_graph_eq_lem_662 : combinatoricsGraphDef_392 F a v₀ c q univ = (a.IsTensorLiouvillePropPred4 v₀ c q).IsMatrixDetNeZeroPred8 F := by
  rw [combinatoricsGraphDef_392, combinatorics_graph_eq_lem_2426]; rfl

variable (c : ∀ v, a.X v → M)

def IsLogNeZeroPred : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem log_card_le_lem_264 (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) :
    combinatoricsGraphDef_392 F a v₀ (c v₀) q (insert p D) ≤ combinatoricsGraphDef_392 F a v₀ (c v₀) q D +
      ((PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S (insert p D) => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y v) -
        PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S D => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y v) *
        Real.log (Fintype.card M) := by
  classical
  have h_mem_hyp_2456 : ∀ z, IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q D z ≠ 0 → ∀ u ∈ IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S D,
      IsLogNeZeroPred a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro z hz (v | p') hu
    · exact hc (fun v => z (.inl v)) (fun h' => hz (by rw [IsCombinatoricsGraphMemPred2, h', ite_self]))
        v (inl_mem_disjSum.1 hu) v₀ h₀
    · exact combinatorics_graph_mem_lem_142 a v₀ (c v₀) q hz p' (inr_mem_disjSum.1 hu)
  have hf : ∀ z, IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q (insert p D) z = coreArithmeticDef_2098 (IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S D) (.inr p)
      (IsLogNeZeroPred a v₀ q c) (IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q D) fun v => (z v, IsLogNeZeroPred a v₀ q c v (z v)) := by
    intro z
    simp only [combinatorics_graph_eq_lem_1912, coreArithmeticDef_2098]
    split_ifs with hA hB hB
    · rfl
    · by_contra hz; exact hB fun u hu => (h_mem_hyp_2456 z hz u hu).trans hA.symm
    · exact (hA (hB _ (inl_mem_disjSum.2 h₀)).symm).elim
    · rfl
  have h1 := (coreArithmeticDef_2422 F.toLogPlacedTensorCost (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y).core_arithmetic_le_lem_3354
    (fun v x => (x, IsLogNeZeroPred a v₀ q c v x)) hf
    (combinatorics_graph_ne_zero_lem_70 a v₀ (c v₀) q h0 _) (ws := (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt)
    (wt := fun v x => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  have h2 := CoreArithmeticNs2668.log_card_le_lem_310 F.toLogPlacedTensorCost (S := IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S D) (c := IsLogNeZeroPred a v₀ q c)
    (combinatorics_graph_ne_zero_lem_70 a v₀ (c v₀) q h0 D) (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt
    ⟨.inl v₀, inl_mem_disjSum.2 h₀⟩
    (fun x hx u hu v core_arithmetic_eq_lem_15176 => (h_mem_hyp_2456 x hx u hu).trans (h_mem_hyp_2456 x hx v core_arithmetic_eq_lem_15176).symm)
    (.inr p)
  rw [convex_measure_eq_lem_3028 F, convex_measure_eq_lem_3028 F, ← combinatorics_graph_eq_lem_1174] at h2
  simp only [combinatorics_graph_eq_lem_1582]
  linarith

theorem log_card_le_lem_62 (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).IsMatrixDetNeZeroPred8 F ≤ a.IsMatrixDetNeZeroPred8 F +
      (PolynomialRingsNs1990 (Sum.elim (fun v : S => a.y v) q) - PolynomialRingsNs1990 fun v : S => a.y v) *
      Real.log (Fintype.card M) := by
  rw [← combinatorics_graph_eq_lem_662, ← combinatorics_graph_eq_lem_3074 a v₀ (c v₀) q S]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [combinatorics_graph_eq_lem_810 F a v₀ _ q h0, combinatorics_graph_eq_lem_266]; simp
  | @insert p D _ ih => linarith [log_card_le_lem_264 F a v₀ q c h0 S hc h₀ D p]

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M]
  (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
  (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem log_card_le_lem_126 (D : Finset Q) {p : Q} (hp : p ∉ D) : combinatoricsGraphDef_392 F a v₀ (c v₀) q D +
    ((PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q univ (insert p D) => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y v) -
      PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q univ D => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y v) *
      Real.log (Fintype.card M) ≤
    combinatoricsGraphDef_392 F a v₀ (c v₀) q (insert p D) := by
  classical
  have h_step_hyp_54020 : ∀ x x' : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).X v, (∀ v, x (.inl v) = x' (.inl v)) →
      (∀ p ∈ D, x (.inr p) = x' (.inr p)) →
      IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q D x = IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q D x' := by
    intro x x' h1 h2
    simp +contextual [IsCombinatoricsGraphMemPred2, h1, h2]
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).X v) := fun
    | .inl v => ρ v
    | .inr _ => MulAction.toPermHom Γ M
  let f : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).X v × M → (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).X v := fun
    | .inl _ => Prod.fst
    | .inr p' => fun x => if p' = p then x.2 else x.1
  have h1 := combinatorics_graph_prop_lem_1496 F ρ' (combinatorics_graph_ne_zero_lem_70 a v₀ (c v₀) q h0 D) (fun g x => by
      unfold IsCombinatoricsGraphMemPred2
      congr 1
      · refine propext (forall₂_congr fun p' _ => ?_)
        show g • @id M (x (.inr p')) = c v₀ (ρ v₀ g (x (.inl v₀))) ↔ _
        exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
      · exact hT g fun v => x (.inl v)) (wt := (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt)
    (by rintro (v | _) g x; exacts [hw v g x, rfl]) (IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q univ D)
    (by
      rintro (v | p') core_arithmetic_eq_lem_15176 x m
      · exact (core_arithmetic_eq_lem_15176 (inl_mem_disjSum.2 (mem_univ v))).elim
      · exact h_step_hyp_54020 _ _ (fun v => Function.update_of_ne Sum.inl_ne_inr _ _) fun p'' hp'' =>
          Function.update_of_ne (fun h => core_arithmetic_eq_lem_15176 (inr_mem_disjSum.2 (by cases h; exact hp''))) _ _)
    (by rintro (v | _) core_arithmetic_eq_lem_15176 m; exacts [(core_arithmetic_eq_lem_15176 (inl_mem_disjSum.2 (mem_univ v))).elim, rfl])
    (inl_mem_disjSum.2 (mem_univ v₀)) (IsLogNeZeroPred a v₀ q c) hc (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y (.inr p)
  have hR := (core_arithmetic_prop_lem_436 (c := IsLogNeZeroPred a v₀ q c) (singleton_nonempty (Sum.inl v₀))
    (fun _ _ u hu v core_arithmetic_eq_lem_15176 => by rw [mem_singleton.1 hu, mem_singleton.1 core_arithmetic_eq_lem_15176]) (.inr p)).matrix_linear_ne_zero_lem_18
    (combinatorics_graph_ne_zero_lem_70 a v₀ (c v₀) q h0 D)
  have hf : ∀ z, coreArithmeticDef_2098 {.inl v₀} (.inr p) (IsLogNeZeroPred a v₀ q c) (IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q D) z =
      IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q (insert p D) fun v => f v (z v) := by
    intro z
    rw [combinatorics_graph_eq_lem_1912, h_step_hyp_54020 (fun v => f v (z v)) (fun v => (z v).1) (fun _ => rfl)
      fun p' hp' => if_neg fun h : p' = p => hp (h ▸ hp')]
    simp only [coreArithmeticDef_2098, IsLogNeZeroPred, f, eq_self_iff_true, ↓reduceIte]
    exact if_congr ⟨fun h => (h _ (mem_singleton_self _)).symm,
      fun h u hu => by obtain rfl := mem_singleton.1 hu; exact h.symm⟩ rfl rfl
  have h2 := (coreArithmeticDef_2422 F.toLogPlacedTensorCost (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y).core_arithmetic_le_lem_3354 f hf hR
    (ws := fun v x => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt v x.1) (wt := (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt)
    (by rintro (v | _) x <;> exact le_rfl)
  rw [← combinatorics_graph_eq_lem_1174] at h1
  simp only [combinatorics_graph_eq_lem_1582]
  linarith

theorem log_card_le_lem_88 : a.IsMatrixDetNeZeroPred8 F + (PolynomialRingsNs1990 (Sum.elim a.y q) - PolynomialRingsNs1990 a.y) * Real.log (Fintype.card M) ≤
    (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).IsMatrixDetNeZeroPred8 F := by
  have e1 : PolynomialRingsNs1990 (Sum.elim a.y q) = PolynomialRingsNs1990 (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) :=
    convex_measure_le_lem_560 _ _ (by ext; simp [Sum.exists])
  have e2 : PolynomialRingsNs1990 a.y = PolynomialRingsNs1990 fun v : (univ : Finset a.V) => a.y v := convex_measure_le_lem_560 _ _ (by ext; simp)
  rw [e1, e2, ← combinatorics_graph_eq_lem_662, ← combinatorics_graph_eq_lem_3074 a v₀ (c v₀) q univ]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [combinatorics_graph_eq_lem_810 F a v₀ _ q h0, combinatorics_graph_eq_lem_266]; simp
  | @insert p D hp ih => linarith [log_card_le_lem_126 F a v₀ q c ρ h0 hT hw hc D hp]
end

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
