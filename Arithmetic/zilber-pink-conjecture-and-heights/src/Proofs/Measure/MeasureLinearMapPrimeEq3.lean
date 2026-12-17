module

public import Proofs.Measure.MeasureZmodPrimeNe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.MeasurePrimeNs7
open aux_sym_10020 AuxNs355 AuxNs112 AuxNs5992
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
  {b : AuxStruct247 (AuxNs6406 p) N}
theorem aux_eq_lem_13598 {d : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ aux_decl_593 g (finsuppDef_53 p 0) = φ := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 (n := 1) (fun _ => (φ d)⁻¹ • d) (fun _ => φ) (fun _ => hφ)
    fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ hd]
  exact ⟨g, hg 0⟩
theorem mem_of_nnreal_lem_3 (Y : AuxNs112 a) {𝒦 : Set M.F} (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦) (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ)
    (h : ∀ l > n, ∀ s, a.aux_sym_4638 (primeDef_163 p 1 l) (Y.aux_sym_9018 s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  obtain ⟨t₀, t₁⟩ := zmod_tendsto_lem_2 Y n
  have m : ∀ s k, aux_sym_5842 (fun l => a.aux_sym_4638 (primeDef_163 p 1 (l + n + 1)) (Y.aux_sym_9018 s)) k ∈ 𝒦 := fun s k => by
    induction k with
    | zero => simpa [aux_sym_5842] using hs 0 _ (h (n + 1) (by omega) s)
    | succ k ih => exact hb _ ih _ (h _ (by omega) s)
  have aux_sym_8482 : ∀ y : M.F, (1 / 2 : ℝ≥0) • y ∈ 𝒦 → y ∈ 𝒦 := fun y hy => by
    simpa [_root_.smul_smul] using hs 2 _ hy
  refine ⟨aux_sym_8482 _ (hc.mem_of_tendsto t₀ ?_), aux_sym_8482 _ (hc.mem_of_tendsto t₁ ?_)⟩ <;>
    exact .of_forall fun k => by rw [nnreal_eq_lem_61]; exact hs _ _ (m _ _)
theorem le_of_nnreal_lem_77 (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ aux_sym_6129 z u}, c • z ∈ {z | 0 ≤ aux_sym_6129 z u} :=
  fun z hz => by rw [Set.mem_setOf_eq, aux_sym_1725]; exact mul_nonneg c.coe_nonneg hz
theorem aux_le_lem_8417 (u : M.F) :
    ∀ z ∈ {z | 0 ≤ aux_sym_6129 z u}, ∀ w ∈ {z | 0 ≤ aux_sym_6129 z u}, z ⊞₂ w ∈ {z | 0 ≤ aux_sym_6129 z u} :=
  fun z hz w hw => (add_nonneg hz hw).trans (by simpa only [aux_sym_876 u] using aux_lem_27896 u z w)
theorem aux_eq_zero_lem_183 (X : AuxNs112 a) (g : AuxNs6406 p) {u : M.F}
    (h : ∀ s t, s ≠ t → aux_sym_6129 u (X.F (g.1 (zmodDef_275 s))) + aux_sym_6129 u (X.H (aux_decl_593 g (auxDef_13650 t))) = 0) (s) :
    aux_sym_6129 u (a.aux_sym_4638 g (X.aux_sym_9018 s)) = 0 := by
  have pair : ∀ s t, s ≠ t → aux_sym_6129 u (a.aux_sym_4638 g (X.aux_sym_9018 s)) + aux_sym_6129 u (a.aux_sym_4638 g (X.aux_sym_9018 t)) = 0 :=
    fun s t hst => by
    refine le_antisymm (aux_le_lem_7342 (by rw [← aux_eq_lem_15705, X.aux_lem_15396 hst]; exact aux_eq_zero_lem_1355 _ _) u) ?_
    rw [nnreal_eq_lem_79, nnreal_eq_lem_79, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359]
    push_cast
    linarith [h s t hst, h t s hst.symm, aux_lem_27896 u (X.F (g.1 (zmodDef_275 s))) (X.H (aux_decl_593 g (auxDef_13650 s))),
      aux_lem_27896 u (X.F (g.1 (zmodDef_275 t))) (X.H (aux_decl_593 g (auxDef_13650 t)))]
  obtain ⟨t, w, h₁, h₂, h₃⟩ := ne_of_zmod_lem_8 s
  linarith [pair s t h₁, pair s w h₂, pair t w h₃]
theorem aux_lem_3416 (g : AuxNs6406 p) {n : ℕ} (hn : ∀ i < n, aux_decl_593 g (finsuppDef_53 p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, aux_decl_593 (g * primeDef_163 p 1 l) (auxDef_13650 s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((AuxNs6406.eventually_filter_eq_lem_18 g).and (eventually_gt_atTop n))
  refine ⟨N, fun l hl s i hi => ?_⟩
  obtain ⟨hg, hln⟩ := hN l hl.le
  have c₀ : aux_decl_593 g (aux_decl_593 (primeDef_163 p 1 l) (finsuppDef_53 p 0)) (e p i) = 0 := by
    rw [primeDef_163, aux_eq_lem_11173, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega)]
    exact hn i hi
  have c₁ : aux_decl_593 g (aux_decl_593 (primeDef_163 p 1 l) (finsuppDef_53 p 1)) (e p i) = 0 := by
    rw [primeDef_163, aux_eq_lem_11173, Equiv.swap_apply_left, hg, aux_sym_928]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  change aux_decl_593 g (aux_decl_593 (primeDef_163 p 1 l) (auxDef_13650 s)) (e p i) = 0
  induction s using OnePoint.rec with
  | infty => exact c₀
  | coe c =>
    simp only [auxDef_13650, aux_decl_593, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.sub_apply,
      LinearMap.smul_apply] at c₀ c₁ ⊢
    rw [c₀, c₁, _root_.smul_zero, sub_zero]
section Descent
variable (i : AuxNs651 a b)
theorem aux_injective_lem_110 : Function.Injective i.aux_sym_4638 := (aux_lem_22905 _ _).injective
theorem aux_mem_lem_934 {z : N.F} (h : z ∈ Set.range i.aux_sym_4638) (g : AuxNs6406 p) :
    b.aux_sym_4638 g z ∈ Set.range i.aux_sym_4638 := by
  obtain ⟨x, rfl⟩ := h; exact ⟨a.aux_sym_4638 g x, i.aux_eq_lem_14431 g x⟩
theorem aux_lem_463 : IsClosed (Set.range i.aux_sym_4638) :=
  (aux_lem_22905 _ _).isClosedEmbedding.isClosed_range
theorem mem_of_nnreal_lem_4 (c : ℝ≥0) : ∀ z ∈ Set.range i.aux_sym_4638, c • z ∈ Set.range i.aux_sym_4638 := by
  rintro _ ⟨x, rfl⟩; exact ⟨c • x, aux_sym_10195 _ _ c x⟩
theorem aux_mem_lem_1659 : ∀ z ∈ Set.range i.aux_sym_4638, ∀ w ∈ Set.range i.aux_sym_4638, z ⊞₂ w ∈ Set.range i.aux_sym_4638 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊞₂ y, aux_sym_1736 _ _ x y⟩
variable {Y : AuxNs112 b} (hf : Y.f 0 ∈ Set.range i.aux_sym_4638) (hh : Y.h 0 ∈ Set.range i.aux_sym_4638)
include hf in
theorem aux_mem_lem_1576 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : Y.F v ∈ Set.range i.aux_sym_4638 := by
  obtain ⟨j, hj : finsuppDef_53 p j v ≠ 0⟩ := Finsupp.ne_iff.1 aux_sym_6589
  obtain ⟨g, hg, -⟩ := aux_eq_lem_13598 (aux_lem_23404 j) hj
  have := aux_mem_lem_934 i hf g
  rwa [Y.fld_196 g _ (aux_ne_zero_lem_5 0), hg, Y.aux_sym_3689 _ _ (inv_ne_zero hj)] at this
include hh in
theorem aux_mem_lem_978 {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) : Y.H φ ∈ Set.range i.aux_sym_4638 := by
  obtain ⟨v, aux_sym_6589⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := aux_eq_lem_13598 hφ (d := v) aux_sym_6589
  have := aux_mem_lem_934 i hh g
  rw [Y.fld_2958 g _ (aux_lem_23404 0)] at this
  exact hg ▸ this
include hf hh in
theorem aux_lem_22906 :
    AuxNs3814 a (fun v => Function.invFun i.aux_sym_4638 (Y.F v)) fun φ => Function.invFun i.aux_sym_4638 (Y.H φ) := by
  have F' : ∀ {v}, v ≠ 0 → i.aux_sym_4638 (Function.invFun i.aux_sym_4638 (Y.F v)) = Y.F v :=
    fun aux_sym_6589 => Function.invFun_eq (aux_mem_lem_1576 i hf aux_sym_6589)
  have H' : ∀ {φ}, AuxNs5229 p φ → i.aux_sym_4638 (Function.invFun i.aux_sym_4638 (Y.H φ)) = Y.H φ :=
    fun hφ => Function.invFun_eq (aux_mem_lem_978 i hh hφ)
  have h_step_45123 : ∀ x y, aux_sym_6129 (i.aux_sym_4638 x) (i.aux_sym_4638 y) = aux_sym_6129 x y := aux_eq_lem_5471 _ _
  have aux_sym_9387 : ∀ x y, i.aux_sym_4638 (x ⊞₂ y) = i.aux_sym_4638 x ⊞₂ i.aux_sym_4638 y := aux_sym_1736 _ _
  have mean' : ∀ x, (i.aux_sym_4638 x).aux_sym_181 = x.aux_sym_181 := aux_eq_lem_761 _ _
  have aux_sym_1109 : ∀ {x y}, aux_sym_6440.aux_sym_9799 (i.aux_sym_4638 x) (i.aux_sym_4638 y) → aux_sym_6440.aux_sym_9799 x y := (aux_lem_8935 _ _).1
  have e₂ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (finsuppDef_53 p 0) h
  have s₂ : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p 1) := by
    rw [← aux_eq_lem_14017, ← aux_eq_lem_14017, ← aux_eq_lem_5412]; exact aux_lem_29642 e₂
  refine
    { fld_196 := fun g v aux_sym_6589 => aux_injective_lem_110 i (by
        rw [i.aux_eq_lem_14431, F' aux_sym_6589, F' (g.1.map_ne_zero_iff.2 aux_sym_6589), Y.fld_196 g v aux_sym_6589])
      fld_2958 := fun g φ hφ => aux_injective_lem_110 i (by rw [i.aux_eq_lem_14431, H' hφ, H' (hφ.aux_decl_593 g), Y.fld_2958 g φ hφ])
      aux_sym_3689 := fun c v hc => by simp only [Y.aux_sym_3689 c v hc]
      aux_sym_6056 := fun c φ hc => by simp only [Y.aux_sym_6056 c φ hc]
      mean := (mean' _).symm.trans ?_
      aux_sym_2786 := aux_sym_1109 ?_
      aux_sym_4337 := (h_step_45123 _ _).symm.trans ?_
      fld_2261 := (h_step_45123 _ _).symm.trans ?_
      fld_1046 := (h_step_45123 _ _).symm.trans ?_
      aux_sym_4246 := aux_injective_lem_110 i ?_
      fld_2887 := aux_injective_lem_110 i ?_ }
  all_goals simp only [aux_sym_9387, F' (aux_ne_zero_lem_5 0), F' (aux_ne_zero_lem_5 1), F' e₂, H' (aux_lem_23404 0),
    H' (aux_lem_23404 1), H' s₂, Y.mean, Y.aux_sym_2786, Y.aux_sym_4337, Y.fld_2261, Y.fld_1046, Y.aux_sym_4246, Y.fld_2887]
end Descent
theorem aux_exists_lem_454 (i : AuxNs651 a b) {Y : AuxNs112 b} (h : ∀ s, Y.aux_sym_9018 s ∈ Set.range i.aux_sym_4638) :
    ∃ Z : AuxNs112 a, (Z.aux_decl_668 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := mem_of_nnreal_lem_3 Y (aux_lem_463 i) (mem_of_nnreal_lem_4 i) (aux_mem_lem_1659 i) 0
    fun _ _ s => aux_mem_lem_934 i (h s) _
  exact ⟨(aux_lem_22906 i hf hh).aux_sym_7810, ⟨Function.invFun_eq hf, Function.invFun_eq hh⟩⟩
end aux_sym_4249.aux_sym_1256.MeasurePrimeNs7
