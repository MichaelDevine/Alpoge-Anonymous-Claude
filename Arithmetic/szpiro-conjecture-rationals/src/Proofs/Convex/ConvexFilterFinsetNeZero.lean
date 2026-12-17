module

public import Proofs.Convex.ConvexFilterFinsetNeZero2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs129
variable {B Z W V A Z' W' : Type} {X X' : V → Type}

theorem aux_sym_9249 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.aux_sym_9569 n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

theorem aux_ne_zero_lem_132 {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z' W' V X'} (hS : S ≠ 0) (hT : T ≠ 0) : S.aux_sym_6806 T ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hS
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 hT
  obtain ⟨w', hw'⟩ := Function.ne_iff.1 hz'
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hw'
  exact fun h => mul_ne_zero hx hx'
    (congrFun₃ h (fun b => (z b, z' b)) (fun b => (w b, w' b)) fun v => (x v, x' v))

variable [Fintype B] [DecidableEq B] [Fintype Z]

theorem aux_ne_zero_lem_258 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) :
    ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ T.aux_decl_17 u θ ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  refine ⟨fun b _ => w b, fun b z' => if z' = z b then 1 else 0, fun b z' => ?_, fun h => hw ?_⟩
  · by_cases e : z' = z b <;> simp [e]
  · funext x
    simpa [AuxStruct302.aux_decl_17, Fintype.prod_boole, ← funext_iff] using congrFun h x

def aux_sym_2044 (X : V → Type) (Z W A : Type) (n : ℕ) : ∀ p, (Fin n → aux_sym_10363 X (fun _ : A => Z × W) p) →
    aux_sym_10363 (fun v => Fin n → X v) (fun _ : A => (Fin n → Z) × (Fin n → W)) p
  | .inl _, x => x
  | .inr _, x => (fun i => (x i).1, fun i => (x i).2)

variable [Fintype W]

theorem aux_eq_lem_4298 (T : AuxStruct302 B Z W V X) (node : A → B) (n : ℕ) (x : ∀ p, Fin n → aux_sym_10363 X (fun _ : A => Z × W) p) :
    aux_sym_9569 n (T.sumDef_5 node) x = (T.aux_sym_9569 n).sumDef_5 node fun p => aux_sym_2044 X Z W A n p (x p) := by
  classical
  simp only [aux_sym_9569, AuxStruct302.sumDef_5]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_, fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem aux_le_lem_1653 (F : Flat) (T : AuxStruct302 B Z W V X) (node : A → B) (n : ℕ) (y : V ⊕ A → AuxNs119) :
    n * F.val (aux_sym_2072 (T.sumDef_5 node) y) ≤ F.val (aux_sym_2072 ((T.aux_sym_9569 n).sumDef_5 node) y) :=
  F.pow (T.sumDef_5 node) y n ▸ F.aux_sym_81 (AuxNs451.sub' (aux_sym_2044 X Z W A n) (aux_eq_lem_4298 T node n)) y

section aux_lem_8406
variable {D : AuxNs6751 B} {ε γ₀ : ℝ}

omit [Fintype B] [DecidableEq B] in
theorem aux_lem_882 (D : AuxNs6751 B) (b : B) : (D.aux_sym_31 b).Finite := (Set.toFinite _).image _

omit [Fintype B] [DecidableEq B] in
theorem aux_lem_11056 (D : AuxNs6751 B) (t : D.J → ℝ) (b : B) : (D.aux_sym_3301 t b).Finite :=
  ((Set.toFinite _).image _).union ((Set.toFinite _).image _)

omit [Fintype B] in
theorem aux_lem_14832 (hD : D.aux_sym_8606 ε γ₀) (b : B) : (D.aux_sym_31 b).Nonempty :=
  let ⟨a, ha⟩ := hD.aux_sym_1139 b
  ⟨_, a, ha, rfl⟩

omit [Fintype B] in
theorem aux_nonempty_lem_61 (hD : D.aux_sym_8606 ε γ₀) (hγ : 0 < γ₀) (t : D.J → ℝ) (b : B) : (D.aux_sym_3301 t b).Nonempty := by
  obtain ⟨a, ha⟩ := hD.aux_sym_1139 b
  rcases hc : D.aux_sym_3239 a with _ | i
  · exact ⟨_, .inl ⟨a, ⟨ha, hc⟩, rfl⟩⟩
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.fld_521 i)).ne'
  refine ⟨_, .inr ⟨j, ?_, rfl⟩⟩
  exact (hD.fld_213 _ _ (hD.fld_1352 j)).trans <| (mem_filter.1 hj).2 ▸ (hD.fld_213 a i hc).symm.trans ha

omit [Fintype B] in
theorem convex_subset_lem_2 (hD : D.aux_sym_8606 ε γ₀) {t : D.J → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (b : B) :
    D.aux_sym_3301 t b ⊆ convexHull ℝ (D.aux_sym_31 b) := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl, rfl⟩)
  · exact subset_convexHull ℝ _ ⟨a, ha.1, rfl⟩
  · have hk : D.pos (D.aux_sym_4640 j) ∈ D.aux_sym_31 (D.auxDef_12353 j) := ⟨_, rfl, rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.aux_sym_9379 j) (ht j)

omit [Fintype B] [DecidableEq B] in
theorem convex_subset_lem {R : Set AuxNs119} {K S : B → Set AuxNs119} (hK : convexCompactDef R K) (hfin : ∀ b, (S b).Finite)
    (aux_sym_8036 : ∀ b, (S b).Nonempty) (hS : ∀ b, S b ⊆ K b) :
    convexCompactDef R (fun b => convexHull ℝ (S b)) ∧ ∀ b, convexHull ℝ (S b) ⊆ K b :=
  have hsub := fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(aux_sym_8036 b).convexHull, (hfin b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩, hsub⟩

omit [Fintype B] [DecidableEq V] in
theorem aux_le_lem_7299 (hD : D.aux_sym_8606 ε γ₀) {y : V → AuxNs119} (hR : ∀ b, D.aux_sym_31 b ⊆ aux_decl_649 y) :
    Flat.aux_sym_9435 (D.auxDef_5393 y) ≤ Flat.aux_sym_9435 y := by
  refine le_of_convex_lem_2 _ _ ?_
  rintro (v | a | j | j)
  · exact (aux_sym_2401 y v).2
  · exact hR _ ⟨a, rfl, rfl⟩
  · exact hR _ ⟨D.aux_sym_4640 j, rfl, rfl⟩
  · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.aux_sym_9379 j)

end aux_lem_8406

end aux_sym_4249.AuxNs65.AuxNs129
