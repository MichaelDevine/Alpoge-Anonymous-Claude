module

public import Proofs.Measure.MeasureSubmoduleLinIndepLe6

public import Proofs.Metric.DistNnrealFinsetEq12

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (eq_of_nnreal_lem_262)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

section AuxNs2909

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : aux_sym_1797 → Γ} {E' h_step_21666 : aux_sym_1797 → Δ}

theorem AuxNs2909.conj (h₀ : AuxNs2909 E₀) (h : AuxNs2909 E) : ∃ g : auxDef_4947, aux_sym_1256.aux_decl_574 g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem AuxNs2909.aux_lem_2523 (h₀ : AuxNs2909 (aux_sym_352 E₀ h_step_21666)) (h : AuxNs2909 (aux_sym_352 E E')) :
    ∃ g : auxDef_4947, aux_sym_1256.aux_decl_574 g E₀ = E ∧ aux_sym_1256.aux_decl_574 g h_step_21666 = E' :=
  aux_sym_1069.aux_lem_2523 h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem AuxNs2909.aux_decl_90 (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 E := (aux_sym_3104.1 h).1

theorem AuxNs2909.snd (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 E' := (aux_sym_3104.1 h).2.1

theorem AuxNs2909.aux_lem_150 (h : AuxNs2909 (aux_sym_352 E E')) : Indep E E' := (aux_sym_3104.1 h).2.2

theorem AuxNs2909.swap (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 (aux_sym_352 E' E) :=
  h.comp (aux_lem_18682 (Equiv.prodComm Γ Δ))

theorem AuxNs2909.aux_sym_4519 (h : AuxNs2909 (aux_sym_352 E E')) (e : Δ → Γ ≃ Γ) :
    AuxNs2909 (aux_sym_352 (fun ω => e (E' ω) (E ω)) E') :=
  let ⟨u, u', i⟩ := aux_sym_3104.1 h
  let ⟨v, w⟩ := i.aux_sym_4519 u e
  aux_sym_3104.2 ⟨v, u', w⟩

theorem AuxNs2909.aux_lem_5600 [AddCommGroup Γ] (h : AuxNs2909 (aux_sym_352 E E')) (κ : Δ → Γ) :
    AuxNs2909 (aux_sym_352 (fun ω => E ω + κ (E' ω)) E') :=
  h.aux_sym_4519 fun d => Equiv.addRight (κ d)

theorem AuxNs2909.aux_sym_2781 {E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) : AuxNs2909 fun ω α => ![E, E'] α ω := by
  convert h.comp (aux_lem_18682 (piFinTwoEquiv fun _ => Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

theorem AuxNs2909.aux_exists_lem_448 (h : AuxNs2909 E) : ∃ B : aux_sym_788, B.Is E := by
  obtain ⟨I, hI⟩ := h.1
  exact (h.aux_lem_17258 (Z := fun _ => ()) (of_finset_lem_76 hI (I' := ∅) (fun _ _ _ => rfl)
    (Finset.disjoint_empty_right _))).imp fun _ b => b.1

variable {K : Type} [Field K] {W : AuxStruct53 K} {x y : (aux_sym_1797 → Γ) → W.M.F}

theorem Eqv.aux_sym_4277 (hx : Eqv x) (hy : Eqv y) (h₀ : AuxNs2909 E₀) (h : AuxNs2909 E) :
    aux_sym_6129 (x E) (y E) = aux_sym_6129 (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, aux_sym_5245]

theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  simp only [← hx g E hE, smul_comm]

theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [aux_sym_5795, hx g E hE, hy g E hE]

theorem Le.aux_lem_75 [AddCommGroup Γ] (hx : Le x x) {ϱ h_step_25787 : ℝ≥0} (h_step_2350 : ϱ ≤ h_step_25787) :
    Le (fun E => ϱ • x E) fun E => h_step_25787 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h_step_2350
  simp only
  rw [← eq_of_nnreal_lem_262, ← eq_of_nnreal_lem_262, ← aux_sym_7451, ← aux_sym_7451, hx E E' hE]

end AuxNs2909

private theorem aux_eq_lem_9766 (g : aux_sym_2902 p j) (l : ℕ) : (auxDef_9214 aux_sym_5913 g l).top W = aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g l)) := by
  unfold aux_sym_788.top aux_sym_9505
  rw [aux_lem_1318]

open AuxNs1518

namespace AuxNs3348

theorem eq_of_zmod_lem_220 (x : ZMod (p ^ (j + 1))) :
    aux_sym_1611 p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp [aux_sym_1611]

theorem aux_ne_zero_lem_203 (i : ℕ) : zmodDef_53 (aux_sym_253 i : aux_sym_7019 p j) ≠ 0 := by simp [finsupp_eq_lem_118]

theorem aux_lem_28827 (g : aux_sym_2902 p j) (i : ℕ) : AuxNs2909 (aux_sym_9634 (aux_sym_53 g i)) := aux_lem_17204 (aux_ne_zero_lem_581 g i)

theorem aux_lem_19671 (i : ℕ) : AuxNs2909 (aux_sym_9634 (aux_sym_253 i : aux_sym_7019 p j)) := aux_lem_17204 (aux_ne_zero_lem_203 i)

theorem aux_lem_18254 (g : aux_sym_2902 p j) : AuxNs2909 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) := by
  obtain ⟨c, hc⟩ := aux_lem_28258 g
  have li := (lin_indep_zmod_lem_8 (p := p) zero_ne_one).map' c.1.toLinearMap c.1.ker
  have := of_lin_indep_zmod_lem_4 aux_sym_5913 ![aux_sym_53 g 0, aux_sym_53 g 1]
    (by convert li using 1; funext i; fin_cases i <;> simp [← hc, finsupp_eq_lem_118])
  exact this.comp (aux_lem_18682 (piFinTwoEquiv _))

theorem eq_of_lin_indep_zmod_lem_9 {a b : aux_sym_7019 p j} (h : LinearIndependent (ZMod p) ![zmodDef_53 a, zmodDef_53 b]) :
    ∃ g : aux_sym_2902 p j, aux_sym_53 g 0 = a ∧ aux_sym_53 g 1 = b := by
  obtain ⟨g, hg⟩ := aux_lem_30523 ![a, b] (by convert h using 1; funext i; fin_cases i <;> rfl)
    Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩

end AuxNs3348

open AuxNs3348

theorem Eqv.aux_eq_lem_6401 {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) (g : aux_sym_2902 p j) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    aux_sym_7793 _ aux_sym_5913 g • x (aux_sym_9634 a) = x (aux_sym_9634 (g.1 a)) := by
  rw [hx _ _ (aux_lem_17204 ha), eq_of_zmod_lem_98 aux_sym_5913 (aux_sym_2305 (p := p) (j := j))]

theorem Eqv.aux_lem_21450 [W.IsDense] {x : aux_sym_6687 W (j + 1)} (hx : Eqv x) (g : aux_sym_2902 p j) {i i' : ℕ}
    (h : i ≠ i') : (auxDef_9214 aux_sym_5913 g i).aux_sym_10349 W (x (aux_sym_9634 (aux_sym_53 g i'))) := by
  have u := aux_lem_28827 (1 : aux_sym_2902 p j) i'
  have e : x (aux_sym_9634 (aux_sym_53 g i')) = aux_sym_7793 _ aux_sym_5913 g • x (aux_sym_9634 (aux_sym_53 1 i')) :=
    (hx.aux_eq_lem_6401 g (aux_ne_zero_lem_581 1 i')).symm
  rw [e, aux_sym_788.aux_sym_10349, auxDef_9214, inv_smul_smul]
  refine ((hx.aux_sym_35 u).aux_sym_7447 (I := {aux_sym_225 (p ^ (j + 1)) (aux_sym_5913 i')}) fun ω ω' hω => ?_).aux_sym_90
    (Finset.disjoint_singleton.2 fun e => h (aux_sym_5913.injective (congrArg Prod.snd e)))
  rw [aux_lem_32901, aux_sym_9634, aux_sym_253, finsupp_eq_lem_8]
  unfold aux_sym_271
  rw [hω _ (by simp)]

namespace AuxNs3348

private theorem aux_eq_lem_14272 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) (u : σ → X) : aux_sym_4518 {a, b} u = u a ⊞₂ u b := by
  have hp : ({a, b} : Finset σ).toList.Perm [a, b] :=
    (Finset.toList_insert (by simpa using hab)).trans (by rw [Finset.toList_singleton])
  rcases List.pair_perm.mp hp.symm with h | h <;> simp [aux_sym_4518, h, aux_sym_10020.aux_sym_4274]
  exact aux_sym_10020.aux_sym_7494 _ _

theorem eq_of_finset_lem_130 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X}
    (hu : ∀ i ∉ s, u i = 0) : aux_sym_4518 s u = u a ⊞₂ u b := by
  have hs' := Finset.subset_singleton_iff.1 (Finset.subset_insert_iff.1 hs)
  by_cases ha : a ∈ s
  · rcases hs' with h | h <;> rw [← Finset.insert_erase ha, h]
    · rw [hu b fun hb => by simpa [h] using Finset.mem_erase.2 ⟨hab.symm, hb⟩]
      simp [aux_sym_4518, aux_sym_10020.aux_sym_4274]
    · exact aux_eq_lem_14272 hab u
  · rw [Finset.erase_eq_of_notMem ha] at hs'
    rcases hs' with rfl | rfl <;> simp [aux_sym_4518, hu, hab, aux_sym_10020.aux_sym_4274, aux_sym_10020.aux_sym_3680]

theorem eq_of_nnreal_lem_98 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (n n' : X) (c : ℝ≥0) :
    aux_sym_5807 n n' c = c • n := by
  simp [aux_sym_5807, Real.toNNReal_eq_zero.2 (by simp : -(c : ℝ) ≤ 0), aux_sym_10020.aux_sym_4274]

theorem finsupp_of_nnreal_lem_2 (g : aux_sym_2902 p j) (a b : ℝ≥0) :
    aux_sym_318 W aux_sym_5913 g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
      a • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g 0)) ⊞₂ b • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g 1)) := by
  unfold aux_sym_318
  rw [eq_of_finset_lem_130 zero_ne_one (fun i hi => ?_)
    (fun i hi => by rw [Finsupp.notMem_support_iff.1 hi]; simp [aux_sym_5807])]
  · simp [eq_of_nnreal_lem_98, aux_eq_lem_9766]
  · contrapose! hi
    simp_all

theorem aux_lem_7888 (g : aux_sym_2902 p j) (a : ℝ≥0) :
    aux_sym_318 W aux_sym_5913 g (Finsupp.single 0 (a : ℝ)) = a • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g 0)) := by
  simpa using finsupp_of_nnreal_lem_2 (W := W) g a 0

theorem aux_eq_lem_1237 (g : aux_sym_2902 p j) (i : ℕ) :
    aux_sym_318 W aux_sym_5913 g (Finsupp.single i (-1)) = (auxDef_9214 aux_sym_5913 g i).aux_sym_191 W := by
  simp [aux_sym_318, aux_sym_4518, aux_sym_5807, Real.toNNReal_eq_zero.2 (by norm_num : (-1 : ℝ) ≤ 0)]

end AuxNs3348

theorem AuxNs1563.aux_sym_208 {G : aux_sym_6687 W j} {g : aux_sym_2902 p j} {β} {u : W.M.F} (hu : AuxNs1563 G g β u) : u ∈ auxDef_14229 G g :=
  subset_closure ⟨β, hu⟩

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
