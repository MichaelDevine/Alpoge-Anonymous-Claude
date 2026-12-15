module

public import Proofs.CoreArithmetic.CoreArithmeticNs974ConvexMeasureEq
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs2668CoreArithmetic436

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
open CoreArithmeticNs3752 CoreArithmeticNs2668
open Flat (PolynomialRingsNs1990)

theorem combinatorics_graph_prop_lem_1496 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat)
    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I] [MulAction.IsPretransitive Γ I]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ} (hw : ∀ v g x, wt v (ρ v g x) = wt v x)
    (S : Finset V) (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlaneR2) (q : V) :
    (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 T wt + ((PolynomialRingsNs1990 fun v : (insert q S : Finset V) => y v) - PolynomialRingsNs1990 fun v : S => y v) *
      Real.log (Fintype.card I) ≤ (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 (coreArithmeticDef_2098 {u} q c T) fun v a => wt v a.1 := by
  have matrix_linear_le_lem_796 {Y : V → Type} {J : Type} (R : (∀ v, Y v) → ℚ) (d : ∀ v, Y v → J) :
      ∀ x, R x ≠ 0 → ∀ v ∈ ({u} : Finset V), ∀ v' ∈ ({u} : Finset V), d v (x v) = d v' (x v') := by
    intro x _ v core_arithmetic_eq_lem_15176 v' hv'
    rw [mem_singleton.1 core_arithmetic_eq_lem_15176, mem_singleton.1 hv']
  rw [← le_sub_iff_add_le]
  refine CoreArithmeticNs1488.core_arithmetic_le_lem_5426 _ h0 _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a, wt v a * τ v a
  have hres : TensorRestricts (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) (core_arithmetic_prop_lem_2 T wt n b) := by
    refine core_arithmetic_prop_lem_1096 (fun v a => CoreArithmeticNs840 a (τ v)) (fun _ a => a) (fun z hz => ?_) fun z hz => (core_arithmetic_ne_zero_lem_434 hz).1
    rw [core_arithmetic_eq_lem_1154, ite_eq_left hz, core_arithmetic_prop_lem_2, ite_eq_left fun v => (hz v).sum_mem_lem_2 (wt v)]
  have h_eq_hyp_4572 := hres.matrix_linear_ne_zero_lem_18 hτ
  have : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) := ⟨fun ω ω' =>
    ⟨fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose,
      funext fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose_spec⟩⟩
  let ρ' (v : V) : (Fin n → Γ) →* Equiv.Perm (Fin n → X v) :=
    MonoidHom.mk' (fun g => Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext x i; simp
  let c' (v : V) (a : Fin n → X v) (i : Fin n) : I := c v (a i)
  have h1 := combinatorics_graph_eq_lem_3722 F ρ' (core_arithmetic_prop_lem_2 T wt n b) h_eq_hyp_4572 (fun g x => by simp [core_arithmetic_prop_lem_2, tensorPower, ρ', hT, hw]) S
    (fun v core_arithmetic_eq_lem_15176 x a => ?_) hu c' (fun g x => funext fun i => hc (g i) (x i)) y q
  · have h2 := (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).core_arithmetic_le_of_sum_lem_24 ((core_arithmetic_prop_lem_436 (singleton_nonempty u) (matrix_linear_le_lem_796 T c) q).matrix_linear_ne_zero_lem_18 h0)
      (fun v a => wt v a.1)
      ((core_arithmetic_prop_lem_436 (c := c') (singleton_nonempty u) (matrix_linear_le_lem_796 _ c') q).matrix_linear_ne_zero_lem_18 h_eq_hyp_4572)
      (fun v a => ∑ i, wt v (a.1 i) = b v) (fun _ a i => (a.1 i, a.2 i))
      (fun z hz => by
        rw [core_arithmetic_eq_lem_6934]
        simp only [coreArithmeticDef_2098, core_arithmetic_prop_lem_2, hz, implies_true, ite_true, c'])
      (fun z hz => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1) (w := ∑ v, b v)
      fun z hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1 v).ge
    have h3 := F.tensor_liouville_le_lem_2 hres y
    have h4 : IsSumEqPred24 wt τ = ∑ v, b v := rfl
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
    simp only [core_arithmetic_eq_lem_6898] at h2 ⊢
    linarith
  · have hwt (v' : V) : ∑ i, wt v' (Function.update x v a v' i) = ∑ i, wt v' (x v' i) := by
      by_cases h : v' = v
      · subst h
        simp only [hS' v' core_arithmetic_eq_lem_15176]
      · rw [Function.update_of_ne h]
    have h_eq_hyp_6708 (i : Fin n) : T (fun v' => Function.update x v a v' i) = T fun v' => x v' i := by
      rw [← hS v core_arithmetic_eq_lem_15176 (fun v' => x v' i) (a i)]
      exact congrArg T (funext fun v' => Function.apply_update (fun v' (w : Fin n → X v') => w i) x v a v')
    simp only [core_arithmetic_prop_lem_2, tensorPower, hwt, h_eq_hyp_6708]

variable (F : Flat) (a : CoreArithmeticNs3752) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M)
  (q : Q → EuclideanPlaneR2)

open Classical in
def IsCombinatoricsGraphMemPred2 (D : Finset Q) (z : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def IsCombinatoricsGraphEqPred30 (S : Finset a.V) (D : Finset Q) : Finset (a.IsTensorLiouvillePropPred4 v₀ c q).V := S.disjSum D

theorem sum_eq_lem_1594 (z : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ c q).X v) : (a.IsTensorLiouvillePropPred4 v₀ c q).witt_subspace_eq_lem_40 z = a.witt_subspace_eq_lem_40 fun v => z (.inl v) := by
  have : (a.IsTensorLiouvillePropPred4 v₀ c q).witt_subspace_eq_lem_40 z = ∑ v : a.V ⊕ Q, (a.IsTensorLiouvillePropPred4 v₀ c q).wt v (z v) + a.polynomial_rings_lt_lem_158 := rfl
  rw [this, Fintype.sum_sum_type]
  exact congrArg (· + a.polynomial_rings_lt_lem_158) ((congrArg _ sum_const_zero).trans (add_zero _))

theorem combinatorics_graph_eq_lem_2426 : IsCombinatoricsGraphMemPred2 a v₀ c q univ = (a.IsTensorLiouvillePropPred4 v₀ c q).T := by
  classical
  funext z
  exact if_congr ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩ rfl rfl

open Classical in
theorem combinatorics_graph_eq_lem_1912 (D : Finset Q) (p : Q) (z : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ c q).X v) : IsCombinatoricsGraphMemPred2 a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then IsCombinatoricsGraphMemPred2 a v₀ c q D z else 0 :=
  (if_congr (forall_mem_insert ..) rfl rfl).trans (ite_and ..)

theorem combinatorics_graph_eq_lem_1174 (S : Finset a.V) (D : Finset Q) (p : Q) :
    IsCombinatoricsGraphEqPred30 a v₀ c q S (insert p D) = insert (.inr p) (IsCombinatoricsGraphEqPred30 a v₀ c q S D) := by
  ext (v | v)
  · exact inl_mem_disjSum.trans ⟨fun h => mem_insert_of_mem (inl_mem_disjSum.2 h),
      fun h => (mem_insert.1 h).elim (fun h => nomatch h) inl_mem_disjSum.1⟩
  · exact inr_mem_disjSum.trans (mem_insert.trans <| Iff.symm <| mem_insert.trans <|
      or_congr Sum.inr_injective.eq_iff inr_mem_disjSum)

theorem combinatorics_graph_eq_lem_266 (S : Finset a.V) :
    (PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ c q S ∅ => (a.IsTensorLiouvillePropPred4 v₀ c q).y v) = PolynomialRingsNs1990 fun v : S => a.y v := by
  refine convex_measure_le_lem_560 _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, core_arithmetic_eq_lem_15176⟩, rfl⟩
    · exact ⟨⟨v, inl_mem_disjSum.1 core_arithmetic_eq_lem_15176⟩, rfl⟩
    · exact absurd (inr_mem_disjSum.1 core_arithmetic_eq_lem_15176) (notMem_empty v)
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩

theorem combinatorics_graph_eq_lem_3074 (S : Finset a.V) :
    (PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ c q S univ => (a.IsTensorLiouvillePropPred4 v₀ c q).y v) = PolynomialRingsNs1990 (Sum.elim (fun v : S => a.y v) q) := by
  refine convex_measure_le_lem_560 _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, core_arithmetic_eq_lem_15176⟩, rfl⟩
    · exact ⟨.inl ⟨v, inl_mem_disjSum.1 core_arithmetic_eq_lem_15176⟩, rfl⟩
    · exact ⟨.inr v, rfl⟩
  · rintro _ ⟨v | v, rfl⟩
    · exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
    · exact ⟨⟨.inr v, inr_mem_disjSum.2 (mem_univ v)⟩, rfl⟩

theorem combinatorics_graph_prop_lem_802 (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.CoreArithmeticNs24 ((a.IsTensorLiouvillePropPred4 v₀ c q).IsCoreArithmeticEqPred1516 (IsCombinatoricsGraphMemPred2 a v₀ c q D)) := by
  classical
  refine CoreArithmeticNs24.core_arithmetic_prop_lem_1686 ⟨a.V ⊕ Q, Sum.elim a.y q, .inl, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x x' => x' (.inl v) = x v) fun p _ x' => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp, ?_⟩
    (fun x x' hx' hA => ?_) (fun x x₁ x₂ h₁ h₂ hA₁ hA₂ => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg (fun m : M => ∀ hp : p ∉ D, m = m₀ p hp) (h' _ rfl)
  · obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 hx').1).symm, (sum_eq_lem_1594 a v₀ c q x').ge⟩
  · funext o
    rcases o with v | p
    · exact (hA₁ (.inl v)).trans (hA₂ (.inl v)).symm
    · by_cases hp : p ∈ D
      · exact ((ite_ne_right_iff.1 h₁).1 p hp).trans <| Eq.trans
          (congrArg c ((hA₁ (.inl v₀)).trans (hA₂ (.inl v₀)).symm)) ((ite_ne_right_iff.1 h₂).1 p hp).symm
      · exact (hA₁ (.inr p) hp).trans (hA₂ (.inr p) hp).symm
  · refine ⟨Sum.rec x fun p => if hp : p ∈ D then c (x v₀) else m₀ p hp,
      ite_ne_right_iff.2 ⟨fun p hp => dite_eq_left hp, hx⟩, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact fun hp => dite_eq_right hp

theorem combinatorics_graph_ne_zero_lem_70 (h0 : a.T ≠ 0) (D : Finset Q) : IsCombinatoricsGraphMemPred2 a v₀ c q D ≠ 0 :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 (combinatorics_graph_prop_lem_802 a v₀ c q D fun _ _ => c (x v₀)) h0

theorem combinatorics_graph_eq_lem_3322 : a.CoreArithmeticNs24 (a.IsTensorLiouvillePropPred4 v₀ c q) := by
  have := combinatorics_graph_prop_lem_802 a v₀ c q univ fun p hp => absurd (mem_univ p) hp
  rwa [combinatorics_graph_eq_lem_2426] at this

theorem combinatorics_graph_eq_lem_6284 : ((a.IsTensorLiouvillePropPred4 v₀ c q).IsCoreArithmeticEqPred1516 (IsCombinatoricsGraphMemPred2 a v₀ c q ∅)).CoreArithmeticNs24 a :=
  CoreArithmeticNs24.convex_measure_prop_lem_1706 (a := (a.IsTensorLiouvillePropPred4 v₀ c q).IsCoreArithmeticEqPred1516 (IsCombinatoricsGraphMemPred2 a v₀ c q ∅)) Sum.inl (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun _ _ => ite_eq_left (by simp)) (fun _ _ _ => trivial) fun z _ => (sum_eq_lem_1594 a v₀ c q z).le

def combinatoricsGraphDef_392 (D : Finset Q) : ℝ := ((a.IsTensorLiouvillePropPred4 v₀ c q).IsCoreArithmeticEqPred1516 (IsCombinatoricsGraphMemPred2 a v₀ c q D)).IsMatrixDetNeZeroPred8 F

theorem combinatorics_graph_eq_lem_810 (h0 : a.T ≠ 0) : combinatoricsGraphDef_392 F a v₀ c q ∅ = a.IsMatrixDetNeZeroPred8 F :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  le_antisymm (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F (combinatorics_graph_eq_lem_6284 a v₀ c q) (combinatorics_graph_ne_zero_lem_70 a v₀ c q h0 ∅))
    (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F (combinatorics_graph_prop_lem_802 a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem combinatorics_graph_eq_lem_662 : combinatoricsGraphDef_392 F a v₀ c q univ = (a.IsTensorLiouvillePropPred4 v₀ c q).IsMatrixDetNeZeroPred8 F := by
  rw [combinatoricsGraphDef_392, combinatorics_graph_eq_lem_2426]
  rfl

variable (c : ∀ v, a.X v → M)

def IsLogNeZeroPred : ∀ v, (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem log_card_le_lem_264 (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) : combinatoricsGraphDef_392 F a v₀ (c v₀) q (insert p D) ≤ combinatoricsGraphDef_392 F a v₀ (c v₀) q D +
      ((PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S (insert p D) => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y v) -
        PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S D => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y v) * Real.log (Fintype.card M) := by
  classical
  have hv₀ : Sum.inl v₀ ∈ IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S D := inl_mem_disjSum.2 h₀
  have val_fld_5684 (z) (hz : IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q D z ≠ 0) :
      ∀ u ∈ IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S D, IsLogNeZeroPred a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro (u | u) hu
    · exact hc _ (ite_ne_right_iff.1 hz).2 u (inl_mem_disjSum.1 hu) v₀ h₀
    · exact (ite_ne_right_iff.1 hz).1 u (inr_mem_disjSum.1 hu)
  have h1 := log_card_le_lem_310 F.toLogPlacedTensorCost (combinatorics_graph_ne_zero_lem_70 a v₀ (c v₀) q h0 D) (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt
    _ ⟨_, hv₀⟩ (IsLogNeZeroPred a v₀ q c) (fun z hz u hu v core_arithmetic_eq_lem_15176 => (val_fld_5684 z hz u hu).trans (val_fld_5684 z hz v core_arithmetic_eq_lem_15176).symm) (.inr p)
  have h2 := (coreArithmeticDef_2422 F.toLogPlacedTensorCost (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y).core_arithmetic_le_lem_3354
    (T := coreArithmeticDef_2098 (IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S D) (.inr p) (IsLogNeZeroPred a v₀ q c) (IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q D))
    (fun v x => (x, IsLogNeZeroPred a v₀ q c v x)) (fun z => ?_) (combinatorics_graph_ne_zero_lem_70 a v₀ (c v₀) q h0 (insert p D))
    (ws := (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt) (wt := fun v x => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  · rw [convex_measure_eq_lem_3028, convex_measure_eq_lem_3028, ← combinatorics_graph_eq_lem_1174] at h1
    exact (add_le_add_left (h2.trans h1) a.polynomial_rings_lt_lem_158).trans_eq (add_right_comm ..)
  · rw [combinatorics_graph_eq_lem_1912]
    by_cases hz : IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q D z = 0
    · simp only [coreArithmeticDef_2098, hz, ite_self]
    · exact if_congr ⟨fun h u hu => (val_fld_5684 z hz u hu).trans h.symm, fun h => (h _ hv₀).symm⟩ rfl rfl

theorem log_card_le_lem_62 (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).IsMatrixDetNeZeroPred8 F ≤ a.IsMatrixDetNeZeroPred8 F +
      (PolynomialRingsNs1990 (Sum.elim (fun v : S => a.y v) q) - PolynomialRingsNs1990 fun v : S => a.y v) * Real.log (Fintype.card M) := by
  have key (D : Finset Q) : combinatoricsGraphDef_392 F a v₀ (c v₀) q D ≤ a.IsMatrixDetNeZeroPred8 F +
      ((PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q S D => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y v) - PolynomialRingsNs1990 fun v : S => a.y v) *
        Real.log (Fintype.card M) := by
    induction D using Finset.induction_on with
    | empty => rw [combinatorics_graph_eq_lem_810 F a v₀ _ q h0, combinatorics_graph_eq_lem_266, sub_self, zero_mul, add_zero]
    | insert p D _ ih => linarith [log_card_le_lem_264 F a v₀ q c h0 S hc h₀ D p]
  simpa only [combinatorics_graph_eq_lem_662, combinatorics_graph_eq_lem_3074] using key univ

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M] (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x) (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem log_card_le_lem_126 (D : Finset Q) {p : Q} (hp : p ∉ D) : combinatoricsGraphDef_392 F a v₀ (c v₀) q D +
    ((PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q univ (insert p D) => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y v) -
      PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q univ D => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y v) * Real.log (Fintype.card M) ≤
    combinatoricsGraphDef_392 F a v₀ (c v₀) q (insert p D) := by
  classical
  have hoff : ∀ v ∉ IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q univ D, ∃ p' ∉ D, v = .inr p' := by
    rintro (v | v) core_arithmetic_eq_lem_15176
    · exact absurd (inl_mem_disjSum.2 (mem_univ v)) core_arithmetic_eq_lem_15176
    · exact ⟨v, fun h => core_arithmetic_eq_lem_15176 (inr_mem_disjSum.2 h), rfl⟩
  have hD := combinatorics_graph_ne_zero_lem_70 a v₀ (c v₀) q h0 D
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).X v) := Sum.rec ρ fun _ => MulAction.toPermHom Γ M
  have h1 := combinatorics_graph_prop_lem_1496 F ρ' hD (fun g z => ?_) (wt := (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt)
    (Sum.rec hw fun _ _ _ => rfl) (IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q univ D) (fun v core_arithmetic_eq_lem_15176 z m => ?_) (fun v core_arithmetic_eq_lem_15176 m => ?_)
    (inl_mem_disjSum.2 (mem_univ v₀)) (IsLogNeZeroPred a v₀ q c) hc (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y (.inr p)
  · have h2 := (coreArithmeticDef_2422 F.toLogPlacedTensorCost (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y).core_arithmetic_le_lem_3354 (X := fun v => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).X v × M)
      (S := coreArithmeticDef_2098 {.inl v₀} (.inr p) (IsLogNeZeroPred a v₀ q c) (IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q D))
      (T := IsCombinatoricsGraphMemPred2 a v₀ (c v₀) q (insert p D))
      (Sum.rec (fun _ x => x.1) fun p' x => if p' = p then x.2 else x.1) (fun z => ?_)
      ((core_arithmetic_prop_lem_436 (singleton_nonempty _) (fun x _ v core_arithmetic_eq_lem_15176 v' hv' => by
        rw [mem_singleton.1 core_arithmetic_eq_lem_15176, mem_singleton.1 hv']) _).matrix_linear_ne_zero_lem_18 hD)
      (ws := fun v x => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt v x.1) (wt := (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).wt)
      (Sum.rec (fun _ _ => le_rfl) fun _ _ => le_rfl)
    · rw [← combinatorics_graph_eq_lem_1174] at h1
      exact (add_right_comm ..).trans_le (add_le_add_left (h1.trans h2) a.polynomial_rings_lt_lem_158)
    · rw [combinatorics_graph_eq_lem_1912]
      refine if_congr ?_ (if_congr (forall₂_congr fun p' hp' => Eq.congr_left ?_) rfl rfl) rfl
      · exact (forall_congr' fun u => imp_congr_left mem_singleton).trans <| forall_eq.trans <|
          eq_comm.trans (Eq.congr_left (ite_eq_left rfl).symm)
      · exact (ite_eq_right (ne_of_mem_of_not_mem hp' hp)).symm
  · refine if_congr (forall₂_congr fun p' _ => ?_) (hT g _) rfl
    exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
  · obtain ⟨p', hp', rfl⟩ := hoff v core_arithmetic_eq_lem_15176
    refine if_congr (forall₂_congr fun p'' hp'' => Eq.congr ?_ ?_) (congrArg a.T (funext fun v => ?_)) rfl
    · exact Function.update_of_ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hp'' hp')) ..
    · exact congrArg _ (Function.update_of_ne Sum.inl_ne_inr ..)
    · exact Function.update_of_ne Sum.inl_ne_inr ..
  · obtain ⟨p', -, rfl⟩ := hoff v core_arithmetic_eq_lem_15176
    rfl

theorem log_card_le_lem_88 : a.IsMatrixDetNeZeroPred8 F + (PolynomialRingsNs1990 (Sum.elim a.y q) - PolynomialRingsNs1990 a.y) * Real.log (Fintype.card M) ≤
    (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).IsMatrixDetNeZeroPred8 F := by
  have e₀ : (PolynomialRingsNs1990 fun v : (univ : Finset a.V) => a.y v) = PolynomialRingsNs1990 a.y :=
    convex_measure_le_lem_560 _ _ (by ext; simp)
  have e₁ : PolynomialRingsNs1990 (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) = PolynomialRingsNs1990 (Sum.elim a.y q) :=
    convex_measure_le_lem_560 _ _ (by ext; simp)
  have key (D : Finset Q) : a.IsMatrixDetNeZeroPred8 F +
      ((PolynomialRingsNs1990 fun v : IsCombinatoricsGraphEqPred30 a v₀ (c v₀) q univ D => (a.IsTensorLiouvillePropPred4 v₀ (c v₀) q).y v) - PolynomialRingsNs1990 a.y) *
        Real.log (Fintype.card M) ≤ combinatoricsGraphDef_392 F a v₀ (c v₀) q D := by
    induction D using Finset.induction_on with
    | empty => rw [combinatorics_graph_eq_lem_810 F a v₀ _ q h0, combinatorics_graph_eq_lem_266, e₀, sub_self, zero_mul, add_zero]
    | insert p D hp ih => linarith [log_card_le_lem_126 F a v₀ q c ρ h0 hT hw hc D hp]
  simpa only [combinatorics_graph_eq_lem_662, combinatorics_graph_eq_lem_3074, e₁] using key univ
end

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
