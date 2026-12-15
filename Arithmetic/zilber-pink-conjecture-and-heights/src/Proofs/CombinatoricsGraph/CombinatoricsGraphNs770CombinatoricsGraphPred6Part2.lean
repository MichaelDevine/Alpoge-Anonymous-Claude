module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs770CoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiChainCombinatoricsGraphNe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770

def IsCombinatoricsGraphPropPred6 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) :
    Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def IsCombinatoricsGraphEqPred26 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) :
    IsCombinatoricsGraphPropPred6 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (IsCombinatoricsGraphPropPred6 T).subtype

theorem combinatorics_graph_eq_lem_3664 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ∀ v, X v → X v)
    (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) :
    poly_tot_deg_mem_of_mvpoly_lem c T n τ (fun v k => e k v (z v (σ k))) = poly_tot_deg_mem_of_mvpoly_lem c T n τ z := by
  have hn (v) : card_le_of_mvpoly_poly_lem_20 (c v) (fun k => e k v (z v (σ k))) = card_le_of_mvpoly_poly_lem_20 (c v) (z v) :=
    (funext fun _ => combinatorics_graph_eq_lem_4646 fun k => by rw [hc]).trans (combinatorics_graph_eq_lem_2344 _ (z v) σ)
  by_cases h : ∀ v, card_le_of_mvpoly_poly_lem_20 (c v) (z v) = τ v
  · rw [core_arithmetic_eq_lem_2220 c T fun v => (hn v).trans (h v), core_arithmetic_eq_lem_2220 c T h, tensorPower, tensorPower]
    simp only [hT]
    exact Equiv.prod_comp σ fun k => T fun v => z v k
  · rw [core_arithmetic_eq_zero_lem_242 c T h, core_arithmetic_eq_zero_lem_242 c T fun h' => h fun v => (hn v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ} {j n : ℕ}
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

def combinatoricsGraphDef_386 (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (AbsStruct24 ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem combinatorics_graph_eq_lem_772 (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : CMFieldProperties I j)
    (v : CombinatoricsGraphStruct42 E) :
    combinatoricsGraphDef_386 g (absDef_214 s I E j r i ω v) = absDef_214 s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem combinatorics_graph_eq_lem_4962 (g : Equiv.Perm (Fin (2 ^ j))) (z : CombinatoricsGraphStruct42 E → AbsStruct24 ρ κ I j) :
    absDef_114 s I E j (fun v => combinatoricsGraphDef_386 g (z v)) = absDef_114 s I E j z := by
  unfold absDef_114
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (MulAction.toPerm (β := CMFieldProperties I j) g)]
  refine sum_congr rfl fun ω _ => ?_
  classical
  simp only [funext_iff, MulAction.toPerm_apply, ← combinatorics_graph_eq_lem_772, Equiv.apply_eq_iff_eq]

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    Equiv.Perm (Fin n → AbsStruct24 ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => combinatoricsGraphDef_386 (g k))

theorem combinatorics_graph_mem_lem_290 (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ IsCombinatoricsGraphPropPred6 (coreArithmeticDef_476 s I E j n τ) := fun x =>
  combinatorics_graph_eq_lem_3664 σ (fun k _ => combinatoricsGraphDef_386 (g k)) (fun k => combinatorics_graph_eq_lem_4962 (g k)) (fun _ _ _ => rfl) x

theorem artin_galois_eq_lem_5160 (b : Bool) {x x' : CombinatoricsGraphStruct42 E → Fin n → AbsStruct24 ρ κ I j}
    (hx : coreArithmeticDef_476 s I E j n τ x ≠ 0) (hx' : coreArithmeticDef_476 s I E j n τ x' ≠ 0) :
    ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := core_arithmetic_exists_lem_582 hx
  obtain ⟨r', i', ω', ho', rfl⟩ := core_arithmetic_exists_lem_582 hx'
  obtain ⟨σ, hσ⟩ := combinatorics_graph_eq_lem_54 ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, funext fun k => ?_⟩
  have e := hσ k
  show combinatoricsGraphDef_386 (g k) (absDef_214 s I E j (r (σ k)) (i (σ k)) (ω (σ k)) (.inl b)) = _
  rw [combinatorics_graph_eq_lem_772, hg k]
  cases b <;> simp only [IsArtinGaloisLtPred2, wittSubspaceDef_20, absDef_214, Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;> rw [e]

omit [Fintype ρ] [Fintype κ] in
theorem combinatorics_graph_eq_lem_3702 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties I j}
    (h : wittSubspaceDef_20 s E r i ω (.inl false) = wittSubspaceDef_20 s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [wittSubspaceDef_20, absDef_214, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => CMFieldProperties.inj_le_lem_50 (h' k).2⟩

omit [Fintype ρ] [Fintype κ] in
theorem combinatorics_graph_eq_lem_3680 {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties I j}
    (h : wittSubspaceDef_20 s E r i ω (.inl true) = wittSubspaceDef_20 s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [wittSubspaceDef_20, absDef_214, Prod.mk.injEq, Sum.inr.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => CMFieldProperties.inj_le_lem_50 (h' k).2⟩

theorem sqrt_lt_lem_10 (j : ℕ) : 0 < absDef_16 j := Real.sqrt_pos.2 (by positivity)

theorem mono_abs_ne_zero_lem_8 (E : Finset ℝ) (j : ℕ) (L : ℝ) :
    absDef_260 E j L = absDef_522 (fun e : E => e * absDef_16 j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem combinatorics_graph_eq_of_mono_lem (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (prop_fld_1538 : 0 ≤ M)
    (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    CombinatoricsGraphChainNs2 (coreArithmeticDef_476 s I E j n τ) (fun e : E => e * absDef_16 j) (M * absDef_16 j)
      (IsCombinatoricsGraphPropPred6 (coreArithmeticDef_476 s I E j n τ)) (IsCombinatoricsGraphEqPred26 _) := by
  have hw := (sqrt_lt_lem_10 j).le
  refine ⟨h, mul_nonneg prop_fld_1538 hw, fun e => ⟨mul_nonneg (hM e e.2).1 hw,
    mul_le_mul_of_nonneg_right (hM e e.2).2 hw⟩, ?_, ?_, fun g => g.2, fun b x x' hx hx' => ?_⟩
  · intro x x' hx hx' ho e
    obtain ⟨r, i, ω, -, rfl⟩ := core_arithmetic_exists_lem_582 hx
    obtain ⟨r', i', ω', -, rfl⟩ := core_arithmetic_exists_lem_582 hx'
    obtain ⟨rfl, rfl⟩ := combinatorics_graph_eq_lem_3702 ho
    rfl
  · intro x x' hx hx' e e' hee he
    obtain ⟨r, i, ω, -, rfl⟩ := core_arithmetic_exists_lem_582 hx
    obtain ⟨r', i', ω', -, rfl⟩ := core_arithmetic_exists_lem_582 hx'
    have hle : (e : ℝ) ≤ e' := le_of_mul_le_mul_right hee (sqrt_lt_lem_10 j)
    funext k
    have h1 := congrFun he k
    simp only [wittSubspaceDef_20, absDef_214, Prod.mk.injEq, Sum.inl.injEq] at h1 ⊢
    obtain ⟨hi, hl⟩ := h1
    rw [hi] at hl ⊢
    exact ⟨rfl, CMFieldProperties.combinatorics_graph_eq_lem_3966 (hmono _ hle) hl⟩
  · obtain ⟨σ, g, e⟩ := artin_galois_eq_lem_5160 b hx hx'
    exact ⟨⟨_, combinatorics_graph_mem_lem_290 σ g⟩, e⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
