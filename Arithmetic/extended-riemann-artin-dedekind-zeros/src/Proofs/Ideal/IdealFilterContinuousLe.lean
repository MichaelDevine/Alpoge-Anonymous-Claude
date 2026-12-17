module
public import Proofs.Measure.MeasureIdealTendsto

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223

section Closed

variable {T : aux_sym_223} {Λ : T.Sub Unit} (h : AuxNs311 T Λ) {Γ Γ' : Type} [Group Γ] [Group Γ'] (a : T.AuxStruct247 Γ')
  (f : Γ →* Γ')

private theorem aux_le_lem_3098 (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) : a.app g (Λ₀.pow ι) ≤ Λ₁.pow ι := by
  have key : ∀ i : ι, a.app g (Λ₀.pow ι) ≤ Λ₁.aux_sym_254 (aux_sym_10991 ℤ fun _ : Unit => i) := by
    intro i
    have hle : Λ₀.pow ι ≤ Λ₀.aux_sym_254 (aux_sym_10991 ℤ fun _ : Unit => i) := by
      rw [AuxStruct26.Sub.aux_lem_486]
      exact Finset.inf_le (Finset.mem_univ i)
    have e := a.aux_sym_1331 g (aux_sym_10991 ℤ fun _ : Unit => i) (Λ₀.pow ι) hP Λ₀ h₀
    rw [inf_eq_left.mpr hle, hg] at e
    rw [e]
    exact inf_le_right
  rw [AuxStruct26.Sub.aux_lem_486 Λ₁]
  exact Finset.le_inf fun i _ => key i

private theorem aux_eq_lem_2008 (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) (hP' : Λ₁.pow ι ∈ T.C ι) :
    a.app g (Λ₀.pow ι) = Λ₁.pow ι := by
  apply le_antisymm (aux_le_lem_3098 a g h₀ hg ι hP)
  have h₁ : Λ₁ ∈ T.C Unit := hg ▸ a.mem g Λ₀ h₀
  have hg' : a.app g⁻¹ Λ₁ = Λ₀ := by
    rw [← hg]
    exact a.aux_eq_lem_111 g h₀
  have hle := aux_le_lem_3098 a g⁻¹ h₁ hg' ι hP'
  calc Λ₁.pow ι = a.app g (a.app g⁻¹ (Λ₁.pow ι)) := (a.aux_eq_lem_249 g hP').symm
    _ ≤ a.app g (Λ₀.pow ι) := (a.aux_sym_85 g (a.mem g⁻¹ _ hP') hP).mpr hle

include h in
theorem aux_eq_lem_14836 {g : Γ'} (hg : a.app g Λ = Λ) (ι : Type) [Fintype ι] : a.app g (Λ.pow ι) = Λ.pow ι := by
  have hΛ : Λ ∈ T.C Unit := T.fld_1412 Unit h.1
  have hP : Λ.pow ι ∈ T.C ι := T.fld_1412 ι (aux_mem_lem_358 h ι)
  exact aux_eq_lem_2008 a g hΛ hg ι hP hP

def auxDef_6618 (hf : ∀ g, a.app (f g) Λ = Λ) : (T.aux_sym_4025 Λ h).AuxStruct247 Γ where
  app g := a.app (f g)
  mem g := a.mem (f g)
  one := fun S hS => by rw [map_one]; exact a.one S hS
  mul := fun g g' _ _ S hS => by rw [map_mul]; exact a.mul _ _ S hS
  rel g := a.rel (f g)
  o := fun g ι _ => aux_eq_lem_14836 h a (hf g) ι
  sup g := a.sup (f g)
  map g := a.map (f g)
  aux_sym_1331 g := a.aux_sym_1331 (f g)
  aux_sym_6126 g := a.aux_sym_6126 (f g)
  aux_sym_9569 g := a.aux_sym_9569 (f g)

private theorem aux_lem_5900 (g : Γ') {Λ₀ : T.Sub Unit} (h₀ : AuxNs311 T Λ₀) : AuxNs311 T (a.app g Λ₀) := by
  obtain ⟨hL, φ, h₁, h₂⟩ := h₀
  have hC : Λ₀ ∈ T.C Unit := T.fld_1412 Unit hL
  have ho : T.o.pow Unit = T.o := aux_sym_4249.aux_sym_223.aux_eq_lem_16223 T.o
  have hφ : T.aux_sym_9569 φ (T.o.pow Unit) ∈ T.C Unit := T.aux_sym_7336 φ _ aux_sym_4249.aux_sym_223.aux_mem_lem_2553
  have hφ' : T.aux_sym_9569 (-φ) (T.o.pow Unit) ∈ T.C Unit := T.aux_sym_7336 (-φ) _ aux_sym_4249.aux_sym_223.aux_mem_lem_2553
  refine ⟨a.aux_mem_lem_2427 g hL, φ, ?_, ?_⟩
  · have e := (a.aux_sym_85 g hφ hC).mpr (by rw [ho]; exact h₁)
    rw [a.aux_eq_lem_2090, ho] at e
    exact e
  · have e := (a.aux_sym_85 g hC hφ').mpr (by rw [ho]; exact h₂)
    rw [a.aux_eq_lem_2090, ho] at e
    exact e

private theorem aux_lem_1321 (g : Γ') {Λ₀ : T.Sub Unit} (hC : Λ₀ ∈ T.C Unit) (h₀ : AuxNs311 T (a.app g Λ₀)) :
    AuxNs311 T Λ₀ := by
  have e := aux_lem_5900 a g⁻¹ h₀
  rwa [a.aux_eq_lem_111 g hC] at e

end Closed

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓) {Γ : Type} [Group Γ] (a : B.T.AuxStruct247 Γ)
  (aux_sym_2996 : aux_sym_3844.AuxStruct247 Γ M)

private theorem aux_eq_lem_997 (g : Γ) (z : M.F) : (aux_sym_2996.aux_sym_4638 g z).aux_sym_2728 = aux_sym_2996.aux_sym_4638 g z.aux_sym_2728 := by
  have hm : (aux_sym_2996.aux_sym_4638 g z).aux_sym_181 = z.aux_sym_181 := by
    unfold aux_sym_6440.aux_sym_181
    rw [show (aux_sym_2996.aux_sym_4638 g z).aux_decl_3 = z.aux_decl_3 from aux_sym_3844.aux_eq_lem_3425 (aux_sym_2996.hom g) (aux_sym_2996.aux_sym_6360 g Unit) z]
  unfold aux_sym_6440.aux_sym_2728
  rw [hm]
  apply aux_sym_6440.aux_eq_lem_550 dense_univ
  intro c _
  simp [aux_sym_6440.aux_sym_3903, aux_sym_3844.AuxStruct247.aux_sym_1662]

private theorem aux_lem_10774 (h_step_36098 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.aux_sym_2528 S) = B.aux_sym_2528 ((aux_sym_2996.hom g).app κ S))
    (g : Γ) {n : B.T.toAuxStruct262.X} (hn : AuxNs311 B.T n.pt.1) (hn' : AuxNs311 B.T (a.aux_decl_812 g n).pt.1)
    (y : M.F) (hy : (Set.range y.step).Finite) :
    aux_sym_79 hn' ((B.aux_sym_4025 (a.aux_decl_812 g n).pt.1 hn').aux_sym_195.fld_2693 (aux_sym_2996.aux_sym_4638 g y)) =
      a.aux_decl_812 g (aux_sym_79 hn ((B.aux_sym_4025 n.pt.1 hn).aux_sym_195.fld_2693 y)) := by
  set v₁ := (B.aux_sym_4025 n.pt.1 hn).aux_sym_195 with hv₁
  set v₂ := (B.aux_sym_4025 (a.aux_decl_812 g n).pt.1 hn').aux_sym_195 with hv₂
  have hfy : (Set.range (aux_sym_2996.aux_sym_4638 g y).step).Finite := by
    have e : (aux_sym_2996.aux_sym_4638 g y).step = (aux_sym_2996.hom g).app Unit ∘ y.step := funext fun c => aux_sym_2996.aux_sym_1662 g y c
    rw [e, Set.range_comp]
    exact hy.image _
  have l₁ := v₁.fld_791 y hy
  have l₂ := v₂.fld_791 (aux_sym_2996.aux_sym_4638 g y) hfy
  have hmem : ∀ β : ℝ, B.T.aux_sym_9569 (-β) (auxDef_10758 hn (B.aux_sym_2528 (y.step β))) ∈ B.T.C Unit := fun β =>
    B.T.aux_sym_7336 (-β) _ (v₁.pure (y.step β)).1
  have h_step_10179 : ∀ β : ℝ, B.T.aux_sym_9569 (-β) (auxDef_10758 hn' (B.aux_sym_2528 ((aux_sym_2996.hom g).app Unit (y.step β)))) =
      a.app g (B.T.aux_sym_9569 (-β) (auxDef_10758 hn (B.aux_sym_2528 (y.step β)))) := by
    intro β
    have hX := (B.fld_288 (y.step β)).1
    have hX' := (B.fld_288 ((aux_sym_2996.hom g).app Unit (y.step β))).1
    set E := max (aux_sym_2926 hn) (aux_sym_2926 hn')
    rw [← aux_eq_lem_14340 hn hX (le_max_left _ _), ← aux_eq_lem_14340 hn' hX' (le_max_right _ _), ← h_step_36098,
      aux_sym_4249.aux_sym_223.aux_eq_lem_16223, aux_sym_4249.aux_sym_223.aux_eq_lem_16223]
    have hXC : B.aux_sym_2528 (y.step β) ∈ B.T.C Unit := hX.1
    have h_step_20001 : B.T.aux_sym_9569 (-E) (B.aux_sym_2528 (y.step β)) ∈ B.T.C Unit := B.T.aux_sym_7336 (-E) _ hXC
    have aux_sym_10309 : n.pt.1 ∈ B.T.C Unit := B.T.fld_1412 Unit n.pt.2
    rw [a.aux_sym_9569 g (-β) _ ((B.T.C Unit).inf_mem aux_sym_10309 h_step_20001), a.aux_decl_208 g aux_sym_10309 h_step_20001, a.aux_sym_9569 g (-E) _ hXC]
    rfl
  have hℓ₁ : (v₁.fld_2693 y).pt.1 ∈ B.T.C Unit := B.T.fld_1412 Unit (v₁.fld_2693 y).pt.2
  have hℓ₂ : (v₂.fld_2693 (aux_sym_2996.aux_sym_4638 g y)).pt.1 ∈ B.T.C Unit := B.T.fld_1412 Unit (v₂.fld_2693 (aux_sym_2996.aux_sym_4638 g y)).pt.2
  apply AuxNs423.ext
  apply Subtype.ext
  change (aux_sym_79 hn' (v₂.fld_2693 (aux_sym_2996.aux_sym_4638 g y))).pt.1 = a.app g (aux_sym_79 hn (v₁.fld_2693 y)).pt.1
  have e₁ : (aux_sym_79 hn' (v₂.fld_2693 (aux_sym_2996.aux_sym_4638 g y))).pt.1 = (v₂.fld_2693 (aux_sym_2996.aux_sym_4638 g y)).pt.1 := aux_eq_lem_5090 hn' _
  have e₂ : (aux_sym_79 hn (v₁.fld_2693 y)).pt.1 = (v₁.fld_2693 y).pt.1 := aux_eq_lem_5090 hn _
  rw [e₁, e₂]
  apply le_antisymm
  · apply l₂.2
    rintro _ ⟨β, rfl⟩
    change B.T.aux_sym_9569 (-β) (auxDef_10758 hn' (B.aux_sym_2528 ((aux_sym_2996.aux_sym_4638 g y).step β))) ≤ _
    rw [aux_sym_3844.AuxStruct247.aux_sym_1662, h_step_10179 β]
    exact (a.aux_sym_85 g (hmem β) hℓ₁).mpr (l₁.1 ⟨β, rfl⟩)
  · have aux_sym_10764 : (v₁.fld_2693 y).pt.1 ≤ a.app g⁻¹ (v₂.fld_2693 (aux_sym_2996.aux_sym_4638 g y)).pt.1 := by
      apply l₁.2
      rintro _ ⟨β, rfl⟩
      change B.T.aux_sym_9569 (-β) (auxDef_10758 hn (B.aux_sym_2528 (y.step β))) ≤ _
      rw [← a.aux_eq_lem_111 g (hmem β)]
      apply (a.aux_sym_85 g⁻¹ (a.mem g _ (hmem β)) hℓ₂).mpr
      rw [← h_step_10179 β]
      have hβ := l₂.1 ⟨β, rfl⟩
      change B.T.aux_sym_9569 (-β) (auxDef_10758 hn' (B.aux_sym_2528 ((aux_sym_2996.aux_sym_4638 g y).step β))) ≤ _ at hβ
      rwa [aux_sym_3844.AuxStruct247.aux_sym_1662] at hβ
    have e := (a.aux_sym_85 g hℓ₁ (a.mem g⁻¹ _ hℓ₂)).mpr aux_sym_10764
    rwa [a.aux_eq_lem_249 g hℓ₂] at e

theorem aux_eq_lem_12628 (h_step_36098 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.aux_sym_2528 S) = B.aux_sym_2528 ((aux_sym_2996.hom g).app κ S))
    (g : Γ) (n : B.T.toAuxStruct262.X) (z : M.F) : a.aux_decl_812 g (aux_sym_7026 B n z) = aux_sym_7026 B (a.aux_decl_812 g n) (aux_sym_2996.aux_sym_4638 g z) := by
  by_cases hn : AuxNs311 B.T n.pt.1
  · have hn' : AuxNs311 B.T (a.aux_decl_812 g n).pt.1 := aux_lem_5900 a g hn
    rw [aux_eq_lem_1595 hn, aux_eq_lem_1595 hn']
    have h_step_5932 : Isometry (aux_sym_2996.aux_sym_4638 g) := aux_sym_3844.aux_lem_16599 (aux_sym_2996.hom g) (aux_sym_2996.aux_sym_6360 g Unit)
    have aux_sym_3246 : (fun y => aux_sym_79 hn' ((B.aux_sym_4025 (a.aux_decl_812 g n).pt.1 hn').aux_sym_195.fld_2693 (aux_sym_2996.aux_sym_4638 g y))) =
        fun y => a.aux_decl_812 g (aux_sym_79 hn ((B.aux_sym_4025 n.pt.1 hn).aux_sym_195.fld_2693 y)) :=
      Continuous.ext_on aux_sym_6440.aux_lem_30340
        ((aux_sym_79 hn').continuous.comp ((B.aux_sym_4025 (a.aux_decl_812 g n).pt.1 hn').aux_sym_195.continuous_fld.comp h_step_5932.continuous))
        ((a.aux_lem_24831 g).continuous.comp ((aux_sym_79 hn).continuous.comp (B.aux_sym_4025 n.pt.1 hn).aux_sym_195.continuous_fld))
        (fun y hy => aux_lem_10774 B a aux_sym_2996 h_step_36098 g hn hn' y hy)
    unfold aux_sym_9762.aux_sym_344
    rw [aux_eq_lem_997 aux_sym_2996 g z]
    exact (congrFun aux_sym_3246 z.aux_sym_2728).symm
  · have hn' : ¬ AuxNs311 B.T (a.aux_decl_812 g n).pt.1 := fun h' =>
      hn (aux_lem_1321 a g (B.T.fld_1412 Unit n.pt.2) h')
    unfold aux_sym_7026
    rw [dif_neg hn, dif_neg hn']

end Block

end aux_sym_10207.AuxNs1824
