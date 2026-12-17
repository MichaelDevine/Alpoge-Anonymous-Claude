module

public import Proofs.Topology.FilterFinsetSum6

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : AuxNs5882 P B G)


private theorem aux_ne_zero_lem_164 {T : AuxStruct302 B Z W V X} (h : V → V') (hT : T ≠ 0) : T.push h ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := aux_iff_lem_484.1 hT
  exact aux_iff_lem_484.2 ⟨z, w, fun _ => x, hx⟩

theorem aux_le_lem_5966 {S : AuxStruct302 B Z' W' V' X'} {T : AuxStruct302 B Z W V X} {y' : V' → P} {y : V → P}
    (h : aux_sym_7606 S y' T y) (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  rcases h with h | ⟨f, κ, c, K, hK, rfl⟩
  · exact absurd h h0
  have hs : sumProdDef_11 f κ c T ≠ 0 := fun e => h0 (by rw [e, aux_eq_zero_lem_1288])
  obtain ⟨-, -, x₀, -⟩ := aux_iff_lem_484.1 hs
  obtain ⟨s, α, β, L, hα, hβ, hL⟩ := hK.aux_lem_10510 x₀
  subst hα hβ
  exact (ψ.push α _ h0).symm.trans_le
    ((ψ.res _ (by exact ⟨L, fun _ _ x => hL _ x⟩) (aux_ne_zero_lem_164 α h0)).trans
    ((ψ.push β _ hs).trans_le (ψ.step _ (aux_lem_18911 f κ c T) hs)))

def aux_sym_5205 (B : Type) (c : ℚ) : AuxStruct302 B Unit Unit Empty fun _ => Unit := AuxStruct302.auxDef_12120 B fun _ => c

theorem aux_eq_zero_lem_2148 (c : ℚ) (y : Empty → P) : ψ.val (aux_sym_5205 B c) y = 0 :=
  ψ.aux_sym_10984 _ y fun u => u.elim

theorem aux_lem_19014 (T : AuxStruct302 B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    aux_sym_7606 (aux_sym_5205 B (T z w x)) y₀ T y := by
  classical
  refine aux_sym_7606.trans (aux_sym_7606.aux_sym_724 (Equiv.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl)
    fun _ _ _ => ?_)
    (aux_sym_7606.aux_decl_17 (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  simp [aux_sym_5205, AuxStruct302.auxDef_12120, AuxStruct302.aux_decl_17, prod_ite_zero, ← funext_iff]

open Classical in
def aux_sym_201 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : AuxStruct302 B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem sum_eq_lem_445 (T : AuxStruct302 B Z W V X) : T = ∑ i, aux_sym_201 i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [aux_sym_201, Finset.sum_apply]

theorem aux_lem_17520 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    aux_sym_7606 (aux_sym_201 i c) y (aux_sym_5205 B c) y₀ := by
  classical
  refine Or.inr ⟨fun b _ => i.1 b, fun _ _ _ => (), fun b _ a => if a = i.2.1 b then 1 else 0,
    fun a _ => ∏ v, if a v = i.2.2 v then 1 else 0,
    Loc.aux_decl_100 univ fun v _ => AuxNs3781.aux_decl_367 (p := y v) fun a a' _ _ ha _ => by simp only [ha v rfl], ?_⟩
  funext z w x
  obtain ⟨z₀, w₀, x₀⟩ := i
  simp only [aux_sym_201, aux_decl_667, aux_decl_539, sumProdDef_11, aux_sym_5205, AuxStruct302.auxDef_12120, Fintype.sum_unique,
    prod_ite_zero, prod_const_one,
    mem_univ, forall_const, Prod.mk.injEq]
  simp only [← funext_iff]
  split_ifs <;> simp_all [eq_comm]

theorem aux_sym_189 (T : AuxStruct302 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
  obtain ⟨z, w, x, hx⟩ := aux_iff_lem_484.1 hT
  simpa [aux_eq_zero_lem_2148] using aux_le_lem_5966 ψ (aux_lem_19014 T y (fun e => e.elim) z w x)
    (aux_iff_lem_1009.2 (Function.ne_iff.2 ⟨fun e => e.elim, hx⟩))

theorem aux_le_lem_8051 {S : AuxStruct302 B Z' W' V' X'} {T : AuxStruct302 B Z W V X} {y' : V' → P} {y : V → P}
    (h : aux_sym_7606 S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases hS : S = 0
  · rw [hS, ψ.zero]
    exact aux_sym_189 ψ T y
  · exact aux_le_lem_5966 ψ h hS

theorem aux_lem_24248 {S : AuxStruct302 B Z' W' V' X'} {T : AuxStruct302 B Z W V X} {y' : V' → P} {y : V → P}
    (h : aux_sym_7606 S y' T y) (h' : aux_sym_7606 T y S y') : ψ.val S y' = ψ.val T y :=
  le_antisymm (aux_le_lem_8051 ψ h) (aux_le_lem_8051 ψ h')

theorem aux_le_lem_2032 (T : AuxStruct302 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (AuxStruct302.auxDef_12120 B (T.aux_decl_17 u θ)) y ≤ ψ.val T y :=
  aux_le_lem_8051 ψ (aux_sym_7606.aux_decl_17 u θ)

theorem exp_sum_le_of_finset_lem_4 {ι : Type} (t : Finset ι) (T : ι → AuxStruct302 B Z W V X) (y : V → P) {e : ℝ}
    (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert a s ha ih =>
    have ih := fun h0 => ih (fun i hi => h i (mem_insert_of_mem hi)) h0
    rw [sum_insert ha] at h0 ⊢
    rw [card_insert_of_notMem ha, Nat.cast_succ]
    by_cases hA : T a = 0
    · rw [hA, zero_add] at h0 ⊢
      linarith [ih h0]
    by_cases hR : ∑ i ∈ s, T i = 0
    · rw [hR, add_zero]
      linarith [h a (mem_insert_self a s) hA, mul_nonneg s.card.cast_nonneg he]
    linarith [ψ.add y hA hR h0, h a (mem_insert_self a s) hA, ih hR]

theorem aux_lem_504 (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → AuxStruct302 B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have := exp_sum_le_of_finset_lem_4 ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ s hG.ne'] at this
  linarith

theorem aux_lem_351 (hG : 0 < G) (T : AuxStruct302 B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
    exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  rw [sum_eq_lem_445 T] at hT ⊢
  simpa using aux_lem_504 ψ hG _ y (s := 0)
    (fun i _ => (aux_le_lem_8051 ψ (aux_lem_17520 i _ y fun e => e.elim)).trans (aux_eq_zero_lem_2148 ψ _ _).le) hT

theorem aux_ne_zero_lem_132 {Y : V → Type} {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z' W' V Y}
    (hS : S ≠ 0) (hT : T ≠ 0) : S.aux_sym_6806 T ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := aux_iff_lem_484.1 hS
  obtain ⟨z', w', x', hx'⟩ := aux_iff_lem_484.1 hT
  exact aux_iff_lem_484.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), fun v => (x v, x' v),
    mul_ne_zero hx hx'⟩

theorem aux_lem_7034 {Y : V → Type} [∀ v, Fintype (Y v)] (S : AuxStruct302 B Z W V X) (T : AuxStruct302 B Z' W' V Y)
    (y : V → P) :
    aux_sym_7606 (S.aux_sym_6806 T) y (auxDef_9584 S T) (Sum.elim y y) :=
  aux_sym_7606.aux_sym_724 (Equiv.refl _) id (g := fun a => aux_sym_229 (fun v => (a v).1) fun v => (a v).2)
    (by rintro (v | v) a a' H <;> simp only [aux_sym_229, H v rfl]) fun _ _ _ => rfl

theorem aux_lem_23280 {Y : V → Type} [∀ v, Fintype (Y v)] (S : AuxStruct302 B Z W V X) (T : AuxStruct302 B Z' W' V Y)
    (y : V → P) :
    aux_sym_7606 (auxDef_9584 S T) (Sum.elim y y) (S.aux_sym_6806 T) y :=
  aux_sym_7606.aux_sym_724 (Equiv.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v _ _ H => Prod.ext (H (.inl v) rfl) (H (.inr v) rfl)) fun _ _ _ => rfl

theorem aux_lem_1874 (h : V → V') (T : AuxStruct302 B Z W V X) (y : V' → P) : aux_sym_7606 (T.push h) y T (y ∘ h) :=
  aux_sym_7606.aux_sym_724 (Equiv.refl _) id (AuxNs1591.aux_lem_51 (fun _ => rfl) fun v (a : ∀ v, X v) => a v)
    fun _ _ _ => rfl

theorem aux_lem_1794 (h : V → V') (T : AuxStruct302 B Z W V X) (y : V' → P) : aux_sym_7606 T (y ∘ h) (T.push h) y := by
  by_cases hT : T = 0
  · exact Or.inl hT
  obtain ⟨-, -, x₀, -⟩ := aux_iff_lem_484.1 hT
  refine aux_sym_7606.aux_sym_724 (Equiv.refl _) id (g := aux_sym_10485 h x₀) (fun v a a' H => funext fun u => ?_)
    fun _ _ x => ?_
  · unfold aux_sym_10485
    split_ifs with e
    exacts [H u (by simp [e]), rfl]
  · simp [AuxStruct302.push, aux_sym_4249.push, aux_sym_10485]

theorem aux_eq_lem_10557 {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) : ψ.val (auxDef_9584 S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have := ψ.mul (Sum.elim y y') (aux_ne_zero_lem_164 Sum.inl hS) (aux_ne_zero_lem_164 Sum.inr hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  exact (aux_lem_24248 ψ (((aux_lem_1794 Sum.inl S _).aux_lem_5790.trans
    (aux_lem_1794 Sum.inr T _).aux_lem_12725).trans
    (aux_lem_23280 _ _ _)) ((aux_lem_7034 _ _ _).trans ((aux_lem_1874 Sum.inr T _).aux_lem_12725.trans
    (aux_lem_1874 Sum.inl S _).aux_lem_5790))).trans this

def aux_decl_611 {n : ℕ} (T : Fin n → AuxStruct302 B Z W V X) :
    AuxStruct302 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem aux_ne_zero_lem_34 {n : ℕ} {T : Fin n → AuxStruct302 B Z W V X} (h : ∀ i, T i ≠ 0) : aux_decl_611 T ≠ 0 := by
  choose z w x hx using fun i => aux_iff_lem_484.1 (h i)
  exact aux_iff_lem_484.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v,
    prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem sum_eq_lem_595 {n : ℕ} (T : Fin n → AuxStruct302 B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (aux_decl_611 T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    refine le_antisymm ((aux_le_lem_8051 ψ (aux_sym_7606.aux_sym_724 (Equiv.ofUnique _ Unit) (fun _ => ())
      (g := fun _ e => e.elim) (fun v => v.elim) fun _ _ _ => ?_
      : aux_sym_7606 _ _ (aux_sym_5205 B 1) fun e => e.elim)).trans
      (aux_eq_zero_lem_2148 ψ 1 _).le) (aux_sym_189 ψ _ y)
    simp [aux_decl_611, aux_sym_5205, AuxStruct302.auxDef_12120]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h _, ← ψ.mul y (h 0) (aux_ne_zero_lem_34 fun i => h _)]
    refine aux_lem_24248 ψ (aux_sym_7606.aux_sym_724 (Fin.consEquiv fun _ => Z).symm (fun a => (a 0, Fin.tail a))
      (AuxNs1591.aux_lem_51 (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a))
      fun _ _ _ => ?_)
      (aux_sym_7606.aux_sym_724 (Fin.consEquiv fun _ => Z) (fun a => Fin.cons a.1 a.2)
      (AuxNs1591.aux_lem_51 (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) =>
        (Fin.cons a.1 a.2 : Fin (n + 1) → X v)) fun _ _ _ => ?_) <;>
    simp [aux_decl_611, AuxStruct302.aux_sym_6806, aux_sym_4249.aux_sym_6806, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

theorem pow (T : AuxStruct302 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.aux_sym_9569 n) y = n * ψ.val T y := by
  by_cases hT : T = 0
  · subst hT
    rcases n with _ | n
    · exact (sum_eq_lem_595 ψ (fun _ => (0 : AuxStruct302 B Z W V X)) Fin.elim0 y).trans (by simp)
    · have : (0 : AuxStruct302 B Z W V X).aux_sym_9569 (n + 1) = 0 := by
        funext z w x
        simp [AuxStruct302.aux_sym_9569, Fin.prod_univ_succ]
      simp [this, ψ.zero]
  · rw [show T.aux_sym_9569 n = aux_decl_611 fun _ => T from rfl, sum_eq_lem_595 ψ _ fun _ => hT]
    simp

theorem aux_lem_21994 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → AuxNs5882 P B G) :
    ∃ ψ : AuxNs5882 P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : AuxStruct302 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have key : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : AuxStruct302 B Z W V X) (y : V → P),
      Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (limUnder 𝒰 fun i => (Ψ i).val T y)) := fun T y => by
    obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => (Ψ i).val T y)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i => ⟨aux_sym_189 (Ψ i) T y, aux_lem_351 (Ψ i) hG T y⟩))
    exact tendsto_nhds_limUnder ⟨L, by rwa [Ultrafilter.coe_map] at hL⟩
  refine ⟨⟨fun T y => limUnder 𝒰 fun i => (Ψ i).val T y, fun y => ?_, fun y hr h0 => ?_,
    fun y hr h0 => ?_, fun y hS hT => ?_, fun h T y hT => ?_, fun T y hy => ?_,
    fun y hS hT h0 => ?_⟩, key⟩
  · exact tendsto_nhds_unique (key 0 y) (tendsto_const_nhds.congr fun i => ((Ψ i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).res y hr h0
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).step y hr h0
  · exact tendsto_nhds_unique (key _ y)
      (((key _ y).add (key _ y)).congr fun i => ((Ψ i).mul y hS hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      ((key _ (y ∘ h)).congr fun i => ((Ψ i).push h y hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      (tendsto_const_nhds.congr fun i => ((Ψ i).aux_sym_10984 T y hy).symm)
  · exact le_of_tendsto_of_tendsto' ((key _ y).div_const G).rexp
      (((key _ y).div_const G).rexp.add ((key _ y).div_const G).rexp)
      fun i => (Ψ i).add y hS hT h0

end aux_sym_4249.AuxNs65.AuxNs6390
