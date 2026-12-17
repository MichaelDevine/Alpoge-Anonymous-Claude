module

public import Proofs.Measure.MeasureSubmoduleLinIndepLe
public import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} 

section AuxNs2909
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : aux_sym_1797 → Γ} {E' h_step_21666 : aux_sym_1797 → Δ}
theorem AuxNs2909.conj (h₀ : AuxNs2909 E₀) (h : AuxNs2909 E) : ∃ g : auxDef_4947, aux_sym_1256.aux_decl_574 g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm
theorem AuxNs2909.aux_lem_2523 (h₀ : AuxNs2909 (aux_sym_352 E₀ h_step_21666)) (h : AuxNs2909 (aux_sym_352 E E')) :
    ∃ g : auxDef_4947, aux_sym_1256.aux_decl_574 g E₀ = E ∧ aux_sym_1256.aux_decl_574 g h_step_21666 = E' :=
  let ⟨g, hg⟩ := h₀.conj h
  ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩
theorem AuxNs2909.aux_decl_90 (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 E := (aux_sym_3104.1 h).1
theorem AuxNs2909.snd (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 E' := (aux_sym_3104.1 h).2.1
theorem AuxNs2909.aux_lem_150 (h : AuxNs2909 (aux_sym_352 E E')) : Indep E E' := (aux_sym_3104.1 h).2.2
theorem AuxNs2909.swap (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 (aux_sym_352 E' E) := h.comp (aux_lem_18682 (Equiv.prodComm Γ Δ))
theorem AuxNs2909.aux_sym_4519 (h : AuxNs2909 (aux_sym_352 E E')) (e : Δ → Γ ≃ Γ) : AuxNs2909 (aux_sym_352 (fun ω => e (E' ω) (E ω)) E') :=
  h.comp (aux_lem_18682 (Equiv.prodCongrLeft e))
theorem AuxNs2909.aux_lem_5600 [AddCommGroup Γ] (h : AuxNs2909 (aux_sym_352 E E')) (κ : Δ → Γ) :
    AuxNs2909 (aux_sym_352 (fun ω => E ω + κ (E' ω)) E') := h.aux_sym_4519 fun c => Equiv.addRight (κ c)
theorem AuxNs2909.aux_sym_2781 {E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 fun ω α => ![E, E'] α ω := by
  convert h.comp (aux_lem_18682 (finTwoArrowEquiv Γ).symm) using 1
  ext ω α
  fin_cases α <;> rfl
theorem AuxNs2909.aux_exists_lem_448 (h : AuxNs2909 E) : ∃ B : aux_sym_788, B.Is E := by
  obtain ⟨Z, -, ind⟩ := aux_lem_9289 Unit h.1
  exact (h.aux_lem_17258 ind.symm).imp fun _ hB => hB.1

variable {K : Type} [Field K] {W : AuxStruct53 K} {x y : (aux_sym_1797 → Γ) → W.M.F}
theorem Eqv.aux_sym_4277 (hx : Eqv x) (hy : Eqv y) (h₀ : AuxNs2909 E₀) (h : AuxNs2909 E) : aux_sym_6129 (x E) (y E) = aux_sym_6129 (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, aux_sym_5245]
theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  rw [smul_comm, hx g E hE]
theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [aux_sym_5795, hx g E hE, hy g E hE]
theorem Le.aux_lem_75 [AddCommGroup Γ] (hx : Le x x) {ϱ h_step_25787 : ℝ≥0} (h_step_2350 : ϱ ≤ h_step_25787) :
    Le (fun E => ϱ • x E) fun E => h_step_25787 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h_step_2350
  rw [← eq_of_nnreal_lem_262, ← eq_of_nnreal_lem_262, hx.smul ϱ E E' hE]
end AuxNs2909

open AuxNs1518
namespace AuxNs3348
theorem eq_of_zmod_lem_220 (x : ZMod (p ^ (j + 1))) :
    aux_sym_1611 p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  simp [aux_sym_1611, ZMod.natCast_val]
theorem aux_ne_zero_lem_203 (i : ℕ) : zmodDef_53 (aux_sym_253 i : aux_sym_7019 p j) ≠ 0 := by simp [finsupp_eq_lem_118]
theorem aux_lem_28827 (g : aux_sym_2902 p j) (i : ℕ) : AuxNs2909 (aux_sym_9634 (aux_sym_53 g i)) := aux_lem_17204 (aux_ne_zero_lem_581 g i)
theorem aux_lem_19671 (i : ℕ) : AuxNs2909 (aux_sym_9634 (aux_sym_253 i : aux_sym_7019 p j)) := aux_lem_17204 (aux_ne_zero_lem_203 i)
theorem aux_lem_18254 (g : aux_sym_2902 p j) : AuxNs2909 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) :=
  (aux_lem_14047 g Fin.valEmbedding).comp (aux_lem_18682 (finTwoArrowEquiv _))
theorem eq_of_lin_indep_zmod_lem_9 {a b : aux_sym_7019 p j} (h : LinearIndependent (ZMod p) ![zmodDef_53 a, zmodDef_53 b]) :
    ∃ g : aux_sym_2902 p j, aux_sym_53 g 0 = a ∧ aux_sym_53 g 1 = b := by
  have e : (fun i => zmodDef_53 (![a, b] i)) = ![zmodDef_53 a, zmodDef_53 b] := by
    funext i
    fin_cases i <;> rfl
  exact (aux_lem_30523 ![a, b] (e ▸ h) Fin.valEmbedding).imp fun _ hg => ⟨hg 0, hg 1⟩
end AuxNs3348
open AuxNs3348
theorem Eqv.aux_eq_lem_6401 {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) (g : aux_sym_2902 p j) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    aux_sym_7793 _ aux_sym_5913 g • x (aux_sym_9634 a) = x (aux_sym_9634 (g.1 a)) := by
  rw [hx _ _ (aux_lem_17204 ha), eq_of_zmod_lem_98 _ aux_sym_2305]
theorem Eqv.aux_lem_21450 [W.IsDense] {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) (g : aux_sym_2902 p j) {i i' : ℕ} (h : i ≠ i') :
    (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W (x (aux_sym_9634 (aux_sym_53 g i'))) := by
  rw [aux_sym_788.aux_sym_10349, ← hx.aux_eq_lem_6401 g (aux_ne_zero_lem_203 i'), auxDef_9214, inv_smul_smul]
  refine ((hx.aux_sym_35 (aux_lem_19671 i')).aux_sym_7447 (I := {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i')}) ?_).aux_sym_90 ?_
  · rw [aux_sym_9634, finsupp_eq_lem_8]
    intro ω ω' e
    rw [aux_sym_271, aux_sym_271, e _ (by simp)]
  · rw [Finset.disjoint_singleton]
    exact fun e => h (aux_sym_5913.injective (congrArg Prod.snd e))

namespace AuxNs3348
theorem eq_of_finset_lem_130 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [DecidableEq σ] {a b : σ}
    (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X} (hu : ∀ i ∉ s, u i = 0) :
    aux_sym_4518 s u = u a ⊞₂ u b := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · have perm := Finset.toList_insert (s := {b}) (Finset.notMem_singleton.2 hab)
    rw [Finset.toList_singleton, List.perm_pair] at perm
    rw [show s = {a, b} by grind, aux_sym_4518]
    rcases perm with e | e <;> simp [e, aux_sym_7494 (u a)]
  · rw [show s = {a} by grind, aux_eq_lem_1467, hu b hb, aux_sym_4274]
  · rw [show s = {b} by grind, aux_eq_lem_1467, hu a ha, aux_sym_3680]
  · rw [show s = ∅ by grind, aux_sym_8059, hu a ha, hu b hb, aux_sym_4274]
theorem eq_of_nnreal_lem_98 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (n n' : X) (c : ℝ≥0) : aux_sym_5807 n n' c = c • n := by
  simp [aux_sym_5807, Real.toNNReal_of_nonpos]
theorem finsupp_of_nnreal_lem_2 (g : aux_sym_2902 p j) (a b : ℝ≥0) : aux_sym_318 W aux_sym_5913 g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
    a • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ b • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g 1)) := by
  rw [aux_sym_318, eq_of_finset_lem_130 zero_ne_one, (aux_lem_1318 g 0).top, (aux_lem_1318 g 1).top]
  · simp [eq_of_nnreal_lem_98]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (eq_of_nnreal_lem_98 _ _ 0).trans (aux_sym_10020.nnreal_eq_zero_lem_2 _)
theorem aux_lem_7888 (g : aux_sym_2902 p j) (a : ℝ≥0) : aux_sym_318 W aux_sym_5913 g (Finsupp.single 0 (a : ℝ)) = a • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g 0)) := by
  simpa using finsupp_of_nnreal_lem_2 (W := W) g a 0
theorem aux_eq_lem_1237 (g : aux_sym_2902 p j) (i : ℕ) : aux_sym_318 W aux_sym_5913 g (Finsupp.single i (-1)) = (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W := by
  rw [aux_sym_318, Finsupp.support_single _ (by norm_num), aux_eq_lem_1467]
  simp [aux_sym_5807, Real.toNNReal_of_nonpos]
end AuxNs3348
theorem AuxNs1563.aux_sym_208 {G : aux_sym_6687 W j} {g : aux_sym_2902 p j} {β} {u : W.M.F} (hu : AuxNs1563 G g β u) : u ∈ auxDef_14229 G g :=
  subset_closure ⟨β, hu⟩

end aux_sym_4249.aux_sym_1256
