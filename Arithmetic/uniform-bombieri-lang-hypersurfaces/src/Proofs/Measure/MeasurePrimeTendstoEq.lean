module

public import Proofs.Measure.MeasureZmodPrimeNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.MeasurePrimeNs7
open aux_sym_10020 AuxNs355 AuxNs112 AuxNs5992
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}

theorem aux_eq_lem_13598 {d : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ aux_decl_593 g (finsuppDef_53 p 0) = φ := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![(φ d)⁻¹ • d] ![φ] (by simpa using hφ) (by simp [hd])
  exact ⟨g, hg 0⟩

theorem mem_of_nnreal_lem_3 (Y : AuxNs112 a) {𝒦 : Set M.F} (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ) (h : ∀ l > n, ∀ s, a.aux_sym_4638 (primeDef_163 p 1 l) (Y.aux_sym_9018 s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  have lim : ∀ s z, Tendsto (auxDef_12919 fun l => a.aux_sym_4638 (primeDef_163 p 1 (l + n + 1)) (Y.aux_sym_9018 s)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • z)) → z ∈ 𝒦 := fun s z hz => by
    have aux_sym_8482 := hc.mem_of_tendsto hz (.of_forall fun k =>
      aux_mem_lem_418 (of_nnreal_lem_23 hs hb) k fun l _ => h _ (by omega) s)
    simpa [← mul_smul] using hs 2 _ aux_sym_8482
  exact ⟨lim _ _ (Y.zmod_tendsto_lem_2 n).1, lim _ _ (Y.zmod_tendsto_lem_2 n).2⟩

theorem le_of_nnreal_lem_77 (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ aux_sym_6129 z u}, c • z ∈ {z | 0 ≤ aux_sym_6129 z u} := fun z hz => by
  rw [Set.mem_ofPred_eq, aux_sym_1725]
  exact mul_nonneg c.2 hz
theorem aux_le_lem_8417 (u : M.F) : ∀ z ∈ {z | 0 ≤ aux_sym_6129 z u}, ∀ w ∈ {z | 0 ≤ aux_sym_6129 z u}, z ⊞₂ w ∈ {z | 0 ≤ aux_sym_6129 z u} :=
  fun _ hz _ hw => mem_of_nnreal_lem_8 (aux_le_lem_4333 u).2 (le_of_nnreal_lem_77 u) hz hw

theorem aux_eq_zero_lem_183 (X : AuxNs112 a) (g : AuxNs6406 p) {u : M.F}
    (h : ∀ s t, s ≠ t → aux_sym_6129 u (X.F (g.1 (zmodDef_275 s))) + aux_sym_6129 u (X.H (aux_decl_593 g (auxDef_13650 t))) = 0) (s) :
    aux_sym_6129 u (a.aux_sym_4638 g (X.aux_sym_9018 s)) = 0 := by
  have pair : ∀ s t, s ≠ t → aux_sym_6129 u (a.aux_sym_4638 g (X.aux_sym_9018 s)) + aux_sym_6129 u (a.aux_sym_4638 g (X.aux_sym_9018 t)) = 0 := fun s t hst => by
    refine le_antisymm (aux_sym_6440.aux_sym_9799.aux_le_lem_6218 ((aux_lem_8935 _ _).2 (X.aux_lem_15396 hst)) u) ?_
    rw [nnreal_eq_lem_79, nnreal_eq_lem_79, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    linarith [h s t hst, h t s hst.symm, aux_lem_27896 u (X.F (g.1 (zmodDef_275 s))) (X.H (aux_decl_593 g (auxDef_13650 s))),
      aux_lem_27896 u (X.F (g.1 (zmodDef_275 t))) (X.H (aux_decl_593 g (auxDef_13650 t)))]
  obtain ⟨t, v, h₁, h₂, h₃⟩ := ne_of_zmod_lem_8 s
  linarith [pair _ _ h₁, pair _ _ h₂, pair _ _ h₃]

theorem aux_lem_3416 (g : AuxNs6406 p) {n : ℕ} (hn : ∀ i < n, aux_decl_593 g (finsuppDef_53 p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, aux_decl_593 (g * primeDef_163 p 1 l) (auxDef_13650 s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (AuxNs6406.eventually_filter_eq_lem_18 g)
  refine ⟨N + n, fun l hl s i hi => ?_⟩
  have mul : ∀ j, aux_decl_593 (g * primeDef_163 p 1 l) (finsuppDef_53 p j) = aux_decl_593 g (finsuppDef_53 p (Equiv.swap 1 l j)) := fun j => by
    rw [← aux_eq_lem_11173 _ (eventually_filter_eq_lem_16 1 l)]
    rfl
  have h₀ : aux_decl_593 (g * primeDef_163 p 1 l) (finsuppDef_53 p 0) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), hn i hi]
  have h₁ : aux_decl_593 (g * primeDef_163 p 1 l) (finsuppDef_53 p 1) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_left, hN l (by omega), aux_sym_928, ite_eq_right (by omega)]
  rcases s with _ | s
  · exact h₀
  · change s • aux_decl_593 (g * primeDef_163 p 1 l) (finsuppDef_53 p 0) (e p i) - aux_decl_593 (g * primeDef_163 p 1 l) (finsuppDef_53 p 1) (e p i) = 0
    rw [h₀, h₁, _root_.smul_zero, sub_zero]

section Descent
variable (i : AuxNs651 a b)
theorem aux_injective_lem_110 : Function.Injective i.aux_sym_4638 := (aux_lem_22905 _ _).injective
theorem aux_mem_lem_934 {z : N.F} (h : z ∈ Set.range i.aux_sym_4638) (g : AuxNs6406 p) : b.aux_sym_4638 g z ∈ Set.range i.aux_sym_4638 := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, i.aux_eq_lem_14431 g x⟩
theorem aux_lem_463 : IsClosed (Set.range i.aux_sym_4638) := (aux_lem_22905 _ _).isClosedEmbedding.isClosed_range
theorem mem_of_nnreal_lem_4 (c : ℝ≥0) : ∀ z ∈ Set.range i.aux_sym_4638, c • z ∈ Set.range i.aux_sym_4638 := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, aux_sym_10195 _ _ c x⟩
theorem aux_mem_lem_1659 : ∀ z ∈ Set.range i.aux_sym_4638, ∀ w ∈ Set.range i.aux_sym_4638, z ⊞₂ w ∈ Set.range i.aux_sym_4638 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, aux_sym_1736 _ _ x y⟩
variable {Y : AuxNs112 b} (hf : Y.f 0 ∈ Set.range i.aux_sym_4638) (hh : Y.h 0 ∈ Set.range i.aux_sym_4638)
include hf in
theorem aux_mem_lem_1576 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : Y.F v ∈ Set.range i.aux_sym_4638 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 aux_sym_6589
  obtain ⟨g, hg, -⟩ := aux_eq_lem_13598 (d := v) (aux_lem_23404 j) hj
  rw [← Y.aux_sym_3689 _ v (inv_ne_zero hj), show (v j)⁻¹ • v = g.1 (e p 0) from hg.symm, ← Y.fld_196 g _ (aux_ne_zero_lem_5 0)]
  exact aux_mem_lem_934 i hf g
include hh in
theorem aux_mem_lem_978 {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) : Y.H φ ∈ Set.range i.aux_sym_4638 := by
  obtain ⟨v, aux_sym_6589⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := aux_eq_lem_13598 (d := v) hφ aux_sym_6589
  rw [← hg, ← Y.fld_2958 g _ (aux_lem_23404 0)]
  exact aux_mem_lem_934 i hh g
include hf hh in
theorem aux_lem_22906 :
    AuxNs3814 a (fun v => Function.invFun i.aux_sym_4638 (Y.F v)) fun φ => Function.invFun i.aux_sym_4638 (Y.H φ) := by
  have F : ∀ {v}, v ≠ 0 → i.aux_sym_4638 (Function.invFun i.aux_sym_4638 (Y.F v)) = Y.F v := fun aux_sym_6589 =>
    Function.invFun_eq (aux_mem_lem_1576 i hf aux_sym_6589)
  have H : ∀ {φ}, AuxNs5229 p φ → i.aux_sym_4638 (Function.invFun i.aux_sym_4638 (Y.H φ)) = Y.H φ := fun hφ =>
    Function.invFun_eq (aux_mem_lem_978 i hh hφ)
  have aux_sym_4277 : ∀ x y, aux_sym_6129 x y = aux_sym_6129 (i.aux_sym_4638 x) (i.aux_sym_4638 y) := fun x y => (aux_eq_lem_5471 _ _ x y).symm
  have box : ∀ x y, i.aux_sym_4638 (x ⊞₂ y) = i.aux_sym_4638 x ⊞₂ i.aux_sym_4638 y := aux_sym_1736 _ _
  have F₀ := F (aux_ne_zero_lem_5 0)
  have F₁ := F (aux_ne_zero_lem_5 1)
  have H₀ := H (aux_lem_23404 0)
  have H₁ := H (aux_lem_23404 1)
  have F₀₁ : e p 0 + e p 1 ≠ 0 := zmod_eq_lem_157 (p := p) ▸ ne_zero_of_zmod_lem_21 _
  have h_step_5224 : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p 1) := by simpa [aux_eq_lem_5412] using aux_lem_29642 F₀₁
  refine ⟨fun g d hd => aux_injective_lem_110 i ?_, fun g φ hφ => aux_injective_lem_110 i ?_, fun c d hc => by rw [Y.aux_sym_3689 c d hc],
    fun c φ hc => by rw [Y.aux_sym_6056 c φ hc], ?_, ?_, ?_, ?_, ?_, aux_injective_lem_110 i ?_, aux_injective_lem_110 i ?_⟩
  · rw [i.aux_eq_lem_14431, F hd, F (g.1.map_ne_zero_iff.2 hd), Y.fld_196 g d hd]
  · rw [i.aux_eq_lem_14431, H hφ, H (hφ.aux_decl_593 g), Y.fld_2958 g φ hφ]
  · exact (aux_eq_lem_761 _ (i.aux_sym_6360 Unit) _).symm.trans (F₀.symm ▸ Y.mean :)
  · exact (aux_lem_8935 _ (i.aux_sym_6360 Unit)).1 (F₀.symm ▸ H₀.symm ▸ Y.aux_sym_2786 :)
  · rw [aux_sym_4277, F₀, F₁, Y.aux_sym_4337]
  · rw [aux_sym_4277, F₀, H₁, Y.fld_2261]
  · rw [aux_sym_4277, H₀, H₁, Y.fld_1046]
  · rw [box, box, F F₀₁, F₀, F₁, Y.aux_sym_4246]
  · rw [box, box, H h_step_5224, H₀, H₁, Y.fld_2887]
end Descent
theorem aux_exists_lem_454 (i : AuxNs651 a b) {Y : AuxNs112 b} (h : ∀ s, Y.aux_sym_9018 s ∈ Set.range i.aux_sym_4638) :
    ∃ Z : AuxNs112 a, (Z.aux_decl_668 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := mem_of_nnreal_lem_3 Y (aux_lem_463 i) (mem_of_nnreal_lem_4 i) (aux_mem_lem_1659 i) 0
    fun l _ s => aux_mem_lem_934 i (h s) _
  exact ⟨(aux_lem_22906 i hf hh).aux_sym_7810, Function.invFun_eq hf, Function.invFun_eq hh⟩

end aux_sym_4249.aux_sym_1256.MeasurePrimeNs7
