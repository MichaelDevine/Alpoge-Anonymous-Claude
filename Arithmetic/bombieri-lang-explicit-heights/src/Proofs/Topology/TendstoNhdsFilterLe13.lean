module

public import Proofs.Topology.FilterFinsetSum3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : AuxNs5882 P B G)

theorem aux_le_lem_5966 {S : AuxStruct302 B Z' W' V' X'} {T : AuxStruct302 B Z W V X} {y' : V' → P} {y : V → P} (h : aux_sym_7606 S y' T y)
    (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  have h1 : sumProdDef_11 f κ c T ≠ 0 := fun h => h0 (by rw [h, aux_eq_zero_lem_1288])
  obtain ⟨-, -, x₀, -⟩ := aux_iff_lem_484.1 h1
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := hK.aux_lem_10510 x₀
  refine le_trans ?_ (ψ.step _ (aux_lem_18911 f κ c T) h1)
  rw [← ψ.push α _ h0, ← ψ.push β _ h1]
  refine ψ.res _ ⟨L, fun z w x => H _ x⟩ ?_
  obtain ⟨z, w, x, hx⟩ := aux_iff_lem_484.1 h0
  exact aux_iff_lem_484.2 ⟨z, w, fun _ => x, hx⟩

def aux_sym_5205 (B : Type) (c : ℚ) : AuxStruct302 B Unit Unit Empty fun _ => Unit := AuxStruct302.auxDef_12120 B fun _ => c

theorem aux_eq_zero_lem_2148 (c : ℚ) (y : Empty → P) : ψ.val (aux_sym_5205 B c) y = 0 := ψ.aux_sym_10984 _ _ fun u => u.elim

theorem aux_lem_19014 (T : AuxStruct302 B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    aux_sym_7606 (aux_sym_5205 B (T z w x)) y₀ T y := by
  classical
  refine aux_sym_7606.trans ?_ (aux_sym_7606.aux_decl_17 (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  refine aux_sym_7606.aux_sym_724 (.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl) fun _ _ _ => ?_
  simp only [aux_sym_5205, AuxStruct302.auxDef_12120, AuxStruct302.aux_decl_17, prod_ite_zero, prod_const_one, mem_univ, forall_const, ← funext_iff]
  simp

open Classical in
def aux_sym_201 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : AuxStruct302 B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem sum_eq_lem_445 (T : AuxStruct302 B Z W V X) : T = ∑ i, aux_sym_201 i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [aux_sym_201, Finset.sum_apply]

theorem aux_lem_17520 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    aux_sym_7606 (aux_sym_201 i c) y (aux_sym_5205 B c) y₀ := by
  classical
  obtain ⟨z, w, x⟩ := i
  refine Or.inr ⟨fun b _ => z b, fun _ _ _ => (), fun b _ a => if a = w b then 1 else 0,
    fun a _ => ∏ v, if a v = x v then 1 else 0,
    Loc.aux_decl_100 _ fun v _ => AuxNs3781.aux_decl_367 (p := y v) fun a a' _ _ h _ => by rw [h v rfl], ?_⟩
  funext z' w' x'
  simp only [aux_sym_201, aux_decl_667, aux_decl_539, sumProdDef_11, aux_sym_5205, AuxStruct302.auxDef_12120, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    ← funext_iff, Fintype.sum_unique, Prod.ext_iff, eq_comm (a := z)]
  by_cases hz : z' = z <;> by_cases hw : w' = w <;> by_cases hx : x' = x <;> simp [hz, hw, hx]

theorem aux_sym_189 (T : AuxStruct302 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]
  obtain ⟨z, w, x, h⟩ := aux_iff_lem_484.1 h0
  rw [← aux_eq_zero_lem_2148 ψ (T z w x) Empty.elim]
  exact aux_le_lem_5966 ψ (aux_lem_19014 T y _ z w x) (aux_iff_lem_484.2 ⟨default, default, default, h⟩)

theorem aux_le_lem_8051 {S : AuxStruct302 B Z' W' V' X'} {T : AuxStruct302 B Z W V X} {y' : V' → P} {y : V → P} (h : aux_sym_7606 S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact aux_sym_189 ψ T y
  · exact aux_le_lem_5966 ψ h h0

theorem aux_lem_24248 {S : AuxStruct302 B Z' W' V' X'} {T : AuxStruct302 B Z W V X} {y' : V' → P} {y : V → P} (h : aux_sym_7606 S y' T y)
    (h' : aux_sym_7606 T y S y') : ψ.val S y' = ψ.val T y := le_antisymm (aux_le_lem_8051 ψ h) (aux_le_lem_8051 ψ h')

theorem aux_le_lem_2032 (T : AuxStruct302 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (AuxStruct302.auxDef_12120 B (T.aux_decl_17 u θ)) y ≤ ψ.val T y := aux_le_lem_8051 ψ (aux_sym_7606.aux_decl_17 u θ)

theorem exp_sum_le_of_finset_lem_4 {ι : Type} (t : Finset ι) (T : ι → AuxStruct302 B Z W V X) (y : V → P) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert i t hi ih =>
    rw [sum_insert hi] at h0 ⊢
    rw [card_insert_of_notMem hi]
    push_cast
    have ih' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self ..)
    have ht : 0 ≤ (t.card : ℝ) * e := by positivity
    by_cases h1 : T i = 0
    · rw [h1, zero_add] at h0 ⊢; linarith [ih' h0]
    by_cases h2 : ∑ i ∈ t, T i = 0
    · rw [h2, add_zero]; linarith [hi' h1]
    linarith [ψ.add y h1 h2 h0, ih' h2, hi' h1]

theorem aux_lem_504 (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → AuxStruct302 B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have key := exp_sum_le_of_finset_lem_4 ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  have hc : (0 : ℝ) < Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with _ | _
    · simp at h0
    · exact_mod_cast Fintype.card_pos
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ _ hG.ne'] at key
  linarith

theorem aux_lem_351 (hG : 0 < G) (T : AuxStruct302 B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]; exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  have := aux_lem_504 ψ hG (fun i => aux_sym_201 i (T i.1 i.2.1 i.2.2)) y (s := 0)
    (fun i _ => (aux_le_lem_8051 ψ (aux_lem_17520 i _ y Empty.elim)).trans (aux_eq_zero_lem_2148 ψ _ _).le) (by rwa [← sum_eq_lem_445])
  rwa [← sum_eq_lem_445, zero_add] at this

theorem aux_ne_zero_lem_132 {Y : V → Type} {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z' W' V Y} (hS : S ≠ 0) (hT : T ≠ 0) :
    S.aux_sym_6806 T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := aux_iff_lem_484.1 hS
  obtain ⟨z', w', b, hb⟩ := aux_iff_lem_484.1 hT
  exact aux_iff_lem_484.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), fun v => (a v, b v), mul_ne_zero ha hb⟩

theorem aux_lem_7034 {Y : V → Type} [∀ v, Fintype (Y v)] (S : AuxStruct302 B Z W V X) (T : AuxStruct302 B Z' W' V Y) (y : V → P) :
    aux_sym_7606 (S.aux_sym_6806 T) y (auxDef_9584 S T) (Sum.elim y y) :=
  aux_sym_7606.aux_sym_724 (.refl _) id (g := fun a => aux_sym_229 (fun v => (a v).1) fun v => (a v).2)
    (fun v a a' H => by rcases v with v | v <;> simp [H v rfl]) fun _ _ _ => rfl

theorem aux_lem_23280 {Y : V → Type} [∀ v, Fintype (Y v)] (S : AuxStruct302 B Z W V X) (T : AuxStruct302 B Z' W' V Y) (y : V → P) :
    aux_sym_7606 (auxDef_9584 S T) (Sum.elim y y) (S.aux_sym_6806 T) y :=
  aux_sym_7606.aux_sym_724 (.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v a a' H => by simp only [H (.inl v) rfl, H (.inr v) rfl]) fun _ _ _ => rfl

theorem aux_lem_1874 (h : V → V') (T : AuxStruct302 B Z W V X) (y : V' → P) : aux_sym_7606 (T.push h) y T (y ∘ h) :=
  aux_sym_7606.aux_sym_724 (.refl _) id (AuxNs1591.aux_lem_51 (h := h) (fun _ => rfl) fun v (a : ∀ v, X v) => a v) fun _ _ _ => rfl

theorem aux_lem_1794 (h : V → V') (T : AuxStruct302 B Z W V X) (y : V' → P) : aux_sym_7606 T (y ∘ h) (T.push h) y := by
  by_cases h0 : T = 0
  · exact Or.inl h0
  obtain ⟨-, -, x₀, -⟩ := aux_iff_lem_484.1 h0
  refine aux_sym_7606.aux_sym_724 (.refl _) id (g := fun a => aux_sym_10485 h x₀ a) (fun v' a a' H => funext fun v => ?_) fun _ _ _ => ?_
  · by_cases aux_sym_6589 : h v = v'
    · simp only [aux_sym_10485, aux_sym_6589, ite_true]; exact H v (congrArg y aux_sym_6589)
    · simp only [aux_sym_10485, aux_sym_6589, ite_false]
  · simp [AuxStruct302.push, aux_sym_4249.push, aux_sym_10485]

theorem aux_eq_lem_10557 {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P) (y' : V' → P) :
    ψ.val (auxDef_9584 S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have l := aux_lem_1794 (Sum.inl : V → V ⊕ V') S (Sum.elim y y')
  have r := aux_lem_1794 (Sum.inr : V' → V ⊕ V') T (Sum.elim y y')
  have := ψ.mul (Sum.elim y y') (l.aux_sym_356 hS) (r.aux_sym_356 hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  refine Eq.trans (aux_lem_24248 ψ ?_ ?_) this
  · exact (l.aux_lem_5790.trans r.aux_lem_12725).trans (aux_lem_23280 ..)
  · exact (aux_lem_7034 ..).trans ((aux_lem_1874 ..).aux_lem_5790.trans (aux_lem_1874 ..).aux_lem_12725)

def aux_decl_611 {n : ℕ} (T : Fin n → AuxStruct302 B Z W V X) : AuxStruct302 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem aux_ne_zero_lem_34 {n : ℕ} {T : Fin n → AuxStruct302 B Z W V X} (h : ∀ i, T i ≠ 0) : aux_decl_611 T ≠ 0 := by
  choose z w x hx using fun i => aux_iff_lem_484.1 (h i)
  exact aux_iff_lem_484.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem sum_eq_lem_595 {n : ℕ} (T : Fin n → AuxStruct302 B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (aux_decl_611 T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    refine le_antisymm ?_ (aux_sym_189 ..)
    refine (aux_le_lem_8051 ψ ?_).trans (aux_eq_zero_lem_2148 ψ 1 Empty.elim).le
    exact aux_sym_7606.aux_sym_724 (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
      simp [aux_decl_611, aux_sym_5205, AuxStruct302.auxDef_12120]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h i.succ, ← ψ.mul y (h 0) (aux_ne_zero_lem_34 fun i => h i.succ)]
    refine aux_lem_24248 ψ ?_ ?_
    · refine aux_sym_7606.aux_sym_724 (Fin.consEquiv fun _ => Z).symm (fun w => (w 0, Fin.tail w))
        (AuxNs1591.aux_lem_51 (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a)) fun _ _ _ => ?_
      simp only [aux_decl_611, Fin.prod_univ_succ]; rfl
    · refine aux_sym_7606.aux_sym_724 (Fin.consEquiv fun _ => Z) (fun w => Fin.cons w.1 w.2)
        (AuxNs1591.aux_lem_51 (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) => Fin.cons a.1 a.2)
        fun _ _ _ => ?_
      simp only [aux_decl_611, Fin.prod_univ_succ]; rfl

theorem pow (T : AuxStruct302 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.aux_sym_9569 n) y = n * ψ.val T y := by
  by_cases h0 : T = 0
  · rcases n with _ | n
    · exact (sum_eq_lem_595 ψ (fun _ : Fin 0 => T) Fin.elim0 y).trans (by simp)
    · have : T.aux_sym_9569 (n + 1) = 0 := by funext z w x; simp [h0, AuxStruct302.aux_sym_9569]
      rw [this, h0, ψ.zero, ψ.zero, mul_zero]
  · exact (sum_eq_lem_595 ψ (fun _ : Fin n => T) (fun _ => h0) y).trans (by simp)

theorem aux_lem_21994 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → AuxNs5882 P B G) : ∃ ψ : AuxNs5882 P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : AuxStruct302 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have lim : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : AuxStruct302 B Z W V X) (y : V → P),
      ∃ a, Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 a) := fun T y => by
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (Ψ i).val T y)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => ⟨aux_sym_189 (Ψ i) T y, aux_lem_351 (Ψ i) hG T y⟩)))
    exact ⟨a, ha⟩
  choose val lim using @lim
  have ex : ∀ {f : ι → ℝ} {a}, Tendsto f 𝒰 (𝓝 a) →
      Tendsto (fun i => Real.exp (f i / G)) 𝒰 (𝓝 (Real.exp (a / G))) := fun h => (h.div_const G).rexp
  refine ⟨⟨@val, fun y => ?_, fun y h h0 => ?_, fun y h h0 => ?_, fun y hS hT => ?_, fun h _ y h0 => ?_,
    fun T y h => ?_, fun y hS hT h => ?_⟩, @lim⟩
  · exact tendsto_nhds_unique (lim _ y) (by simp only [AuxNs5882.zero]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).res y h h0
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).step y h h0
  · exact tendsto_nhds_unique (lim _ y) (by simp only [AuxNs5882.mul _ y hS hT]; exact (lim _ y).add (lim _ y))
  · exact tendsto_nhds_unique (lim _ y) (by simp only [AuxNs5882.push _ h y h0]; exact lim _ _)
  · exact tendsto_nhds_unique (lim _ y) (by simp only [AuxNs5882.aux_sym_10984 _ T y h]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (ex (lim _ y)) ((ex (lim _ y)).add (ex (lim _ y)))
      fun i => (Ψ i).add y hS hT h

end aux_sym_4249.AuxNs65.AuxNs6390
