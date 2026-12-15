module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs770CoreArithmeticEq
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiChainCombinatoricsGraphEq

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770

def IsCombinatoricsGraphPropPred6 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) : Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def IsCombinatoricsGraphEqPred26 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) : IsCombinatoricsGraphPropPred6 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (IsCombinatoricsGraphPropPred6 T).subtype

theorem combinatorics_graph_eq_lem_3664 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ∀ v, X v → X v) (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) : poly_tot_deg_mem_of_mvpoly_lem c T n τ (fun v k => e k v (z v (σ k))) = poly_tot_deg_mem_of_mvpoly_lem c T n τ z := by
  have h_step_hyp_51620 (v : V) : card_le_of_mvpoly_poly_lem_20 (c v) (fun k => e k v (z v (σ k))) = card_le_of_mvpoly_poly_lem_20 (c v) (z v) := by
    rw [← combinatorics_graph_eq_lem_2344 (c v) (z v) σ]
    exact funext fun _ => combinatorics_graph_eq_lem_4646 fun k => by rw [hc]
  by_cases h : ∀ v, card_le_of_mvpoly_poly_lem_20 (c v) (z v) = τ v
  · rw [core_arithmetic_eq_lem_2220 _ _ h, core_arithmetic_eq_lem_2220 _ _ fun v => (h_step_hyp_51620 v).trans (h v), tensorPower, tensorPower,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [core_arithmetic_eq_zero_lem_242 _ _ h, core_arithmetic_eq_zero_lem_242 _ _ fun h' => h fun v => (h_step_hyp_51620 v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ} {j n : ℕ}
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

def combinatoricsGraphDef_386 (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (AbsStruct24 ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem combinatorics_graph_eq_lem_772 (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : CMFieldProperties I j) (v : CombinatoricsGraphStruct42 E) :
    combinatoricsGraphDef_386 g (absDef_214 s I E j r i ω v) = absDef_214 s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem combinatorics_graph_eq_lem_4962 (g : Equiv.Perm (Fin (2 ^ j))) (z : CombinatoricsGraphStruct42 E → AbsStruct24 ρ κ I j) :
    absDef_114 s I E j (fun v => combinatoricsGraphDef_386 g (z v)) = absDef_114 s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h : z = absDef_214 s I E j r i ω ↔ (fun v => combinatoricsGraphDef_386 g (z v)) = absDef_214 s I E j r i (g • ω) := by
    simp only [funext_iff, ← combinatorics_graph_eq_lem_772, Equiv.apply_eq_iff_eq]
  by_cases hz : z = absDef_214 s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (Fin n → AbsStruct24 ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => combinatoricsGraphDef_386 (g k))

theorem combinatorics_graph_mem_lem_290 (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ IsCombinatoricsGraphPropPred6 (coreArithmeticDef_476 s I E j n τ) :=
  combinatorics_graph_eq_lem_3664 σ (fun k _ => combinatoricsGraphDef_386 (g k)) (fun k => combinatorics_graph_eq_lem_4962 (g k)) fun _ _ _ => rfl

omit [Fintype ρ] [Fintype κ] in
theorem combinatorics_graph_eq_lem_1356 (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) (r : Fin n → ρ) (i : Fin n → κ)
    (ω : Fin n → CMFieldProperties I j) (v : CombinatoricsGraphStruct42 E) : move σ g (wittSubspaceDef_20 s E r i ω v) =
      wittSubspaceDef_20 s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => combinatorics_graph_eq_lem_772 ..

theorem artin_galois_eq_lem_5160 (b : Bool) {x x' : CombinatoricsGraphStruct42 E → Fin n → AbsStruct24 ρ κ I j} (hx : coreArithmeticDef_476 s I E j n τ x ≠ 0)
    (hx' : coreArithmeticDef_476 s I E j n τ x' ≠ 0) : ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := core_arithmetic_exists_lem_582 hx
  obtain ⟨r', i', ω', ho', rfl⟩ := core_arithmetic_exists_lem_582 hx'
  obtain ⟨σ, hσ⟩ := combinatorics_graph_eq_lem_54 ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (combinatorics_graph_eq_lem_1356 ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [IsArtinGaloisLtPred2] at hk <;> simp only [wittSubspaceDef_20, absDef_214, hg, hk]

omit [Fintype ρ] [Fintype κ] in
theorem combinatorics_graph_eq_lem_3702 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties I j}
    (h : wittSubspaceDef_20 s E r i ω (.inl false) = wittSubspaceDef_20 s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  simp only [funext_iff, wittSubspaceDef_20, absDef_214, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => CMFieldProperties.inj_le_lem_50 (funext (h k).2)⟩

omit [Fintype ρ] [Fintype κ] in
theorem combinatorics_graph_eq_lem_3680 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties I j}
    (h : wittSubspaceDef_20 s E r i ω (.inl true) = wittSubspaceDef_20 s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  simp only [funext_iff, wittSubspaceDef_20, absDef_214, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => CMFieldProperties.inj_le_lem_50 (funext (h k).2)⟩

theorem sqrt_lt_lem_10 (j : ℕ) : 0 < absDef_16 j := Real.sqrt_pos.2 (by positivity)

theorem mono_abs_ne_zero_lem_8 (E : Finset ℝ) (j : ℕ) (L : ℝ) : absDef_260 E j L = absDef_522 (fun e : E => e * absDef_16 j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem combinatorics_graph_eq_of_mono_lem (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (prop_fld_1538 : 0 ≤ M) (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h : coreArithmeticDef_476 s I E j n τ ≠ 0) : CombinatoricsGraphChainNs2 (coreArithmeticDef_476 s I E j n τ) (fun e : E => e * absDef_16 j) (M * absDef_16 j)
      (IsCombinatoricsGraphPropPred6 (coreArithmeticDef_476 s I E j n τ)) (IsCombinatoricsGraphEqPred26 _) where
  ne := h
  artin_galois_le_lem_2418 := mul_nonneg prop_fld_1538 (sqrt_lt_lem_10 j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (sqrt_lt_lem_10 j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (sqrt_lt_lem_10 j).le⟩
  core_arithmetic_prop_lem_212 x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := core_arithmetic_exists_lem_582 hx
    obtain ⟨r', i', ω', -, rfl⟩ := core_arithmetic_exists_lem_582 hx'
    obtain ⟨rfl, rfl⟩ := combinatorics_graph_eq_lem_3702 ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := core_arithmetic_exists_lem_582 hx
    obtain ⟨r', i', ω', -, rfl⟩ := core_arithmetic_exists_lem_582 hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi : i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [wittSubspaceDef_20, absDef_214, ← hi]
    rw [CMFieldProperties.combinatorics_graph_eq_lem_3966 (hmono _ (le_of_mul_le_mul_right hee (sqrt_lt_lem_10 j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := artin_galois_eq_lem_5160 b hx hx'
    ⟨⟨_, combinatorics_graph_mem_lem_290 σ g⟩, hg⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
