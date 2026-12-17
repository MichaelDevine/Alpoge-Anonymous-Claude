import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable (G : AuxStruct184) (l : aux_sym_3875)
include G l
theorem aux_sym_9938 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : aux_sym_47 γ.1 T ∈ aux_sym_10858 g r := by
  rw [(G.f.fld_1768 (g + r)).1]; exact ((l.aux_sym_8447 g r T hT).2.2.2 _ ((l.fld_164 g r).2.2.1 γ h).1).1
theorem aux_sym_10662 {γ δ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) (h' : AuxNs3229 δ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_47 (δ * γ).1 T = aux_sym_47 δ.1 (aux_sym_47 γ.1 T) := by
  simp only [(G.f.fld_1768 (g + r)).1, aux_sym_2869]
  exact ((l.aux_sym_8447 g r T hT).2.2.2 _ ((l.fld_164 g r).2.2.1 γ h).1).2.2 _ ((l.fld_164 g r).2.2.1 δ h').1
omit G in
theorem aux_sym_7901 {γ δ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) (h' : AuxNs3229 δ) : AuxNs3229 (γ * δ) :=
  let ⟨P, hP⟩ := (l.fld_164 g r).2.1
  (hP _).1 (P.mul_mem ((hP _).2 h) ((hP _).2 h'))
omit G in
theorem aux_lem_7420 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) : AuxNs3229 γ⁻¹ :=
  let ⟨P, hP⟩ := (l.fld_164 g r).2.1
  (hP _).1 (P.inv_mem ((hP _).2 h))
omit G in
theorem aux_sym_9218 {M : ℕ} {γ : aux_sym_5458 (g + r)} (h : γ ∈ aux_sym_5353 g r M) : AuxNs3229 γ :=
  let ⟨P, hP⟩ := (l.fld_164 g r).2.1
  (hP _).1 ((Subgroup.closure_le P).2 (fun _ a => (hP _).2 a.1) h)
theorem aux_sym_3653 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : aux_sym_47 γ⁻¹.1 (aux_sym_47 γ.1 T) = T := by
  rw [← aux_sym_10662 G l h (aux_lem_7420 l h) hT, inv_mul_cancel, aux_sym_324]
omit l in
theorem aux_exists_lem_379 (γ : aux_sym_5458 (g + r)) (𝔩 : Lie (g + r)) : ∃ h_step_24355, aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355 :=
  (G.f.fld_2676 (g + r) _ ((G.f.fld_1768 (g + r)).2.1 γ).1).1 𝔩
theorem aux_lem_4573 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) {𝔩 h_step_24355 : Lie (g + r)} (c : aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) :
    (∀ N, aux_sym_1601 𝔩 N → aux_sym_1601 h_step_24355 N) ∧ (∀ 𝔲, aux_decl_215 g 𝔲 ≤ 𝔩 → aux_decl_215 g 𝔲 ≤ h_step_24355) ∧ ∀ T ∈ aux_sym_10858 g r, (aux_sym_5787 𝔩 T → aux_sym_5787 h_step_24355 (aux_sym_47 γ.1 T)) ∧
      (aux_sym_7570 𝔩 T → aux_sym_7570 h_step_24355 (aux_sym_47 γ.1 T)) ∧ aux_sym_47 γ.1 '' aux_sym_179 𝔩 T = aux_sym_179 h_step_24355 (aux_sym_47 γ.1 T) ∧ aux_sym_5355 h_step_24355 (aux_sym_47 γ.1 T) = aux_sym_5355 𝔩 T := by
  obtain ⟨-, a, -, b⟩ := l.fld_664 g r _ ((l.fld_164 g r).2.2.1 γ h).1
  have e : aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) := funext ((G.f.fld_1768 (g + r)).1 γ.1)
  rw [e]
  exact ⟨(b _ _ c).1 γ rfl, fun 𝔲 hu A hA => (aux_lem_2776 γ c A).2 (hu ((aux_lem_2776 γ (a 𝔲) A).1 hA)), (b _ _ c).2.2⟩
theorem aux_lem_30314 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) (𝔲 : Sub r) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_8668 (aux_sym_345 γ.1) (aux_sym_2974 𝔲 T) (aux_sym_2974 𝔲 (aux_sym_47 γ.1 T)) := by
  rw [(G.f.fld_1768 (g + r)).1]; exact (l.fld_664 g r _ ((l.fld_164 g r).2.2.1 γ h).1).2.2.1 𝔲 T hT
theorem AuxNs462.aux_lem_21341 {M : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) {γ : aux_sym_5458 (g + r)} (h : γ ∈ aux_sym_5353 g r M) {T : aux_sym_3628 (g + r)}
    (hT : T ∈ aux_sym_10858 g r) : aux_sym_5591 (D.θ T) (D.θ (aux_sym_47 γ.1 T)) :=
  (D.sep T hT _ (aux_sym_9938 G l (aux_sym_9218 l h) hT)).2 ⟨γ, h, T, aux_mem_lem_1481 _ hT, rfl⟩
omit G in
theorem aux_sym_7570.aux_sym_9307 {𝔥 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (h : aux_sym_7570 𝔥 T) : aux_sym_5787 𝔥 T := (((l.fld_1691 g r).2.2 T h.1).2.2.1 𝔥 h).1
omit G in
theorem aux_sym_7570.aux_eq_lem_13396 {𝔥 : Lie (g + r)} {T T' : aux_sym_3628 (g + r)} (h : aux_sym_7570 𝔥 T) (h' : aux_sym_7570 𝔥 T') : aux_sym_5355 𝔥 T' = aux_sym_5355 𝔥 T :=
  ((l.fld_256 g r 𝔥 T (h.aux_sym_9307 l)).2.1 T' (h.aux_lem_26489.2 h')).2.2
omit G in
theorem aux_sym_7570.aux_le_lem_7911 {𝔥 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (h : aux_sym_7570 𝔥 T) : aux_decl_364 T ≤ 𝔥 := ((l.fld_1691 g r).2.2 T h.1).2.1 𝔥 h.2.2
omit G in
theorem aux_sym_7570.aux_lem_23197 {𝔮 𝔟 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (h : aux_sym_7570 𝔮 T) (hb : aux_sym_5787 𝔟 T) : aux_sym_7570 (𝔮 ⊓ 𝔟.normalizer) T :=
  ((l.fld_1691 g r).2.2 T h.1).1.up (le_inf (h.aux_le_lem_7911 l) ((((l.fld_1691 g r).2.2 T h.1).2.2.2.1 𝔟 hb.2.1).1 hb))
    fun A a => h.2.1 A a.1
omit G in
theorem aux_le_lem_9442 {𝔩 𝔨 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (h : aux_sym_5787 𝔩 T) (h' : aux_sym_5787 𝔨 T) (s : aux_sym_179 𝔩 T ⊆ aux_sym_179 𝔨 T) :
    aux_sym_5355 𝔩 T ≤ aux_sym_5355 (𝔩 ⊓ 𝔨) T := ((l.fld_256 g r 𝔩 T h).2.2.2.1 𝔨 h').2.2.2.1.1 s

theorem aux_lem_10257 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hg : aux_sym_8606 g M c 𝒯) (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯)
    {𝔮 : Lie (g + r)} {T₀ : aux_sym_3628 (g + r)} (h₀ : aux_sym_7570 𝔮 T₀) (N : ℕ) : ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧
    ∀ p ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T₀), ∀ 𝔫, aux_sym_5787 𝔫 p → aux_sym_1601 𝔫 N → ∃ h_step_31483 ∈ 𝒩, ∃ γ ∈ aux_sym_5353 g r M, aux_sym_7570 𝔮 (aux_sym_47 γ.1 p) ∧
      aux_sym_5787 h_step_31483 (aux_sym_47 γ.1 p) ∧ aux_sym_179 h_step_31483 (aux_sym_47 γ.1 p) = aux_sym_47 γ.1 '' aux_sym_179 𝔫 p ∧ ∀ 𝔲, aux_decl_215 g 𝔲 ≤ 𝔫 → aux_decl_215 g 𝔲 ≤ h_step_31483 := by
  classical
  obtain ⟨N₀, hN₀⟩ := (l.aux_sym_3307 g r).1 𝔮
  obtain ⟨𝒩, hf, hN⟩ := (l.aux_sym_3307 g r).2.1 c (max N N₀) hg.red.1
  obtain ⟨S, hS⟩ := aux_sym_9404.fin
  choose aux_sym_4629 hcj using aux_exists_lem_379 (g := g) (r := r) G
  let dl : Lie (g + r) × aux_sym_5458 (g + r) → aux_sym_5458 (g + r) := fun x =>
    if h : ∃ δ, AuxNs3229 δ ∧ x.2⁻¹ * δ ∈ aux_sym_5353 g r M ∧ aux_sym_8668 (aux_sym_345 δ.1) 𝔮 x.1 then h.choose else 1
  refine ⟨(fun x : (Lie (g + r) × aux_sym_5458 (g + r)) × Lie (g + r) => aux_sym_4629 (dl x.1)⁻¹ x.2) '' ((𝒩 ×ˢ (S : Set _)) ×ˢ 𝒩),
    ((hf.prod S.finite_toSet).prod hf).image _, ?_⟩
  rintro p ⟨γ₁, h₁, T, hT, rfl⟩ 𝔫 hn hz
  have i₁ := aux_sym_9218 l h₁
  obtain ⟨δ, hδ, hr⟩ := (l.fld_558 g r).2.2.2.2.2.2 c hg.red.2 T hT.1
  have hε : AuxNs3229 (δ * γ₁⁻¹) := aux_sym_7901 l hδ (aux_lem_7420 l i₁)
  have h_step_52731 : aux_sym_47 (δ * γ₁⁻¹).1 (aux_sym_47 γ₁.1 T) = aux_sym_47 δ.1 T := by
    rw [aux_sym_10662 G l (aux_lem_7420 l i₁) hδ hn.1, aux_sym_3653 G l i₁ hT.1]
  have aux_sym_2003 := aux_lem_4573 G l hδ (hcj δ 𝔮)
  have aux_sym_6480 := (aux_sym_2003.2.2 T hT.1).2.1 (h₀.aux_lem_26489.1 hT)
  have aux_sym_3042 := (hN _ _ hr (aux_lem_21235 (aux_sym_2003.1 _ hN₀) (le_max_right _ _))).1 aux_sym_6480
  have aux_sym_5630 := aux_lem_4573 G l hε (hcj _ 𝔫)
  obtain ⟨n1, -, aux_sym_6544, -⟩ := aux_sym_5630.2.2 _ hn.1
  rw [h_step_52731] at n1 aux_sym_6544
  obtain ⟨𝔩, aux_sym_2765, -, aux_sym_1545, wl, ul⟩ := (hN _ _ hr (aux_lem_21235 (aux_sym_5630.1 _ hz) (le_max_left _ _))).2 (n1 hn)
  obtain ⟨γ', hγ', -, hc⟩ := (hS δ hδ).2
  have ex : ∃ δ', AuxNs3229 δ' ∧ γ'⁻¹ * δ' ∈ aux_sym_5353 g r M ∧ aux_sym_8668 (aux_sym_345 δ'.1) 𝔮 (aux_sym_4629 δ 𝔮) := ⟨δ, hδ, hc, hcj δ 𝔮⟩
  have e0 : dl (aux_sym_4629 δ 𝔮, γ') = ex.choose := dif_pos ex
  obtain ⟨d1, d2, d3⟩ := ex.choose_spec
  rw [← e0] at d1 d2 d3
  generalize hδ₀ : dl (aux_sym_4629 δ 𝔮, γ') = δ₀ at d1 d2 d3
  have i0 := aux_lem_7420 l d1
  have e1 : aux_sym_47 (δ₀⁻¹ * (δ * γ₁⁻¹)).1 (aux_sym_47 γ₁.1 T) = aux_sym_47 δ₀⁻¹.1 (aux_sym_47 δ.1 T) := by rw [aux_sym_10662 G l hε i0 hn.1, h_step_52731]
  have aux_sym_4070 := aux_lem_4573 G l i0 (hcj δ₀⁻¹ 𝔩)
  refine ⟨aux_sym_4629 δ₀⁻¹ 𝔩, ⟨((aux_sym_4629 δ 𝔮, γ'), 𝔩), ⟨⟨aux_sym_3042, hγ'⟩, aux_sym_2765⟩, by simp only [hδ₀]⟩, δ₀⁻¹ * (δ * γ₁⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · have : δ₀⁻¹ * (δ * γ₁⁻¹) = (γ'⁻¹ * δ₀)⁻¹ * (γ'⁻¹ * δ) * γ₁⁻¹ := by group
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ d2) hc) (Subgroup.inv_mem _ h₁)
  · rw [e1]; exact ((aux_lem_4573 G l i0 (aux_lem_2776 δ₀ d3)).2.2 _ aux_sym_6480.1).2.1 aux_sym_6480
  · rw [e1]; exact (aux_sym_4070.2.2 _ aux_sym_6480.1).1 aux_sym_1545
  · rw [e1, ← (aux_sym_4070.2.2 _ aux_sym_6480.1).2.2.1, wl, ← aux_sym_6544, Set.image_image]
    exact Set.image_congr fun x hx => (aux_sym_10662 G l hε i0 hx.1).symm
  · exact fun 𝔲 hu => aux_sym_4070.2.1 𝔲 (ul 𝔲 (aux_sym_5630.2.1 𝔲 hu))
end

namespace AuxNs462
variable {M : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → aux_sym_3628 (g + r)} {q q' : aux_sym_3628 (g + r)}
theorem aux_sym_82 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : D.θ T ≠ 0 := D.model.ne T h
variable {D}
theorem AuxNs6770.congr (h : D.AuxNs6770 K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.aux_decl_367 K (p m) ∧ p m ∈ D.aux_decl_367 K (a m)) :
    D.AuxNs6770 K 𝒰 a q := ⟨h.1, fun f hf => (h.2 f hf).trans
  ⟨fun x => (x.and e).mono fun _ y => y.2.1.2 f hf y.1, fun x => (x.and e).mono fun _ y => y.2.2.2 f hf y.1⟩⟩
theorem AuxNs6770.up (h : D.AuxNs6770 K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.aux_decl_367 K q ∧ p m ∈ D.aux_decl_367 K (a m)) :
    D.AuxNs6770 K 𝒰 a q := ⟨h.1, fun f hf => ⟨fun x => e.mono fun _ y => y.1.2 f hf x,
  fun x => (h.2 f hf).2 ((x.and e).mono fun _ y => y.2.2.2 f hf y.1)⟩⟩
theorem AuxNs6770.aux_sym_187 (h : D.AuxNs6770 K 𝒰 p q) (hq : q' ∈ aux_sym_10858 g r) (e : aux_sym_5591 (D.θ q) (D.θ q')) : D.AuxNs6770 K 𝒰 p q' :=
  ⟨hq, fun f hf => (aux_lem_28813 hf e).trans (h.2 f hf)⟩
theorem AuxNs6770.aux_eq_lem_3253 (h : D.AuxNs6770 K 𝒰 p q) (h' : D.AuxNs6770 K 𝒰 p q') : D.aux_decl_367 K q' = D.aux_decl_367 K q := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [h.2 f hf, h'.2 f hf]
theorem AuxNs6770.aux_sym_208 (h : D.AuxNs6770 K 𝒰 p q) {V : Set (aux_sym_3628 (g + r))} (hV : F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 D.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem AuxNs6770.aux_decl_44 (h : D.AuxNs6770 K 𝒰 p q) {E : Subfield ℂ} (hE : E ≤ K) : D.AuxNs6770 E 𝒰 p q :=
  ⟨h.1, fun f hf => h.2 f (aux_sym_10542 _ hE hf)⟩
abbrev Spec (D : AuxNs462 g r M 𝔲) : Prop := F.Spec (aux_sym_10858 g r) D.θ D.aux_sym_1043 D.aux_sym_251 D.AuxStruct232 (ex (1 / (2 * M ^ 2)))
abbrev aux_sym_3558 (D : AuxNs462 g r M 𝔲) (W : Set (aux_sym_3628 (g + r))) : ℕ := F.dim (aux_sym_10858 g r) D.aux_sym_4243 W
def aux_sym_9507 (D : AuxNs462 g r M 𝔲) : Prop := D.Spec ∧ ∀ 𝔥 T, aux_sym_7570 𝔥 T → aux_decl_215 g 𝔲 ≤ 𝔥 →
  F.dim (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) + Module.finrank ℚ 𝔲 = aux_sym_5355 𝔥 T
theorem aux_eq_lem_8918 (G : AuxStruct184) (hs : D.Spec) (K : Subfield ℂ) [hK : IsAlgClosed K] {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    D.aux_sym_4047 (D.aux_decl_367 K T) = D.aux_sym_3558 (D.aux_sym_251 T) - D.aux_sym_3558 (D.aux_decl_367 K T) :=
  ((G.f.fld_2746 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K hK T hT).2 _ (mem_of_complex_lem_189 _ _ hT) subset_rfl
theorem finrank_eq_lem_9 (l : aux_sym_3875) (ha : D.aux_sym_9507) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    D.aux_sym_3558 (D.aux_sym_251 T) + Module.finrank ℚ 𝔲 = aux_sym_5355 (aux_sym_2974 𝔲 T) T :=
  ha.2 _ T (((l.fld_1691 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1 le_sup_right
theorem aux_sym_3806 (G : AuxStruct184) (D : AuxNs462 g r M 𝔲) : F.AuxStruct322 (aux_sym_10858 g r) D.aux_sym_4243 := (G.f.fld_1818 _ _ _ D.θ D.𝒯 D.model).1
theorem aux_lem_17863 (G : AuxStruct184) (D : AuxNs462 g r M 𝔲) {W W' : Set (aux_sym_3628 (g + r))} (h : W ⊆ W') : D.aux_sym_3558 W ≤ D.aux_sym_3558 W' :=
  (G.f.fld_1254 _ _ _ (D.aux_sym_3806 G)).2.2.2.1 W W' h
theorem of_scheme_lem_475 (G : AuxStruct184) (hs : D.Spec) {S : Set (aux_sym_3628 (g + r))} (h : D.aux_sym_1043 S) :
    F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 D.θ F.aux_sym_4014) S :=
  ((G.f.fld_560 _ _ (aux_sym_10858 g r) D.θ).1 S (hs.sub S h).1.1).2.1 _ (hs.sub S h).2
end AuxNs462

theorem complex_subset_lem_6 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.AuxStruct322 X (F.aux_sym_4243 θ)) {K : Set ℂ} {V : Set A}
    (hV : F.aux_sym_223 X (F.mvpolyComplexCoeffDef_14 θ K) V) (h0 : (0 : ℂ) ∈ K) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ K ∧ F.aux_sym_223 X (F.mvpolyComplexCoeffDef_14 θ t) V := by
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩
    (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, (hs.trans hT).trans (aux_sym_10542 θ (Set.subset_univ _)), rfl⟩)
  have hc : ∀ f : s, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
      f.1 = fun τ => eval (θ τ) P := fun f => hT (hs f.2)
  choose k P h1 h2 h3 using hc
  have := hf.to_subtype
  refine ⟨insert 0 (⋃ f, (fun m => (P f).coeff m) '' ((P f).support : Set _)),
    (Set.finite_iUnion fun f => (Finset.finite_toSet _).image _).insert 0, ?_, s, fun f hf' => ?_, ?_⟩
  · rintro _ (rfl | h)
    · exact h0
    · obtain ⟨f, m, -, rfl⟩ := Set.mem_iUnion.1 h
      exact h2 f m
  · refine ⟨_, P ⟨f, hf'⟩, h1 _, fun m => ?_, h3 ⟨f, hf'⟩⟩
    by_cases h : (P ⟨f, hf'⟩).coeff m = 0
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨_, m, mem_support_iff.2 h, rfl⟩)
  · refine Set.Subset.antisymm (fun τ h => ⟨h.1, fun f hf' => h.2 f (hs hf')⟩) fun τ h => ⟨h.1, fun f hf' => ?_⟩
    have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
      fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
    exact (this h).2 f (Or.inl rfl)

theorem mem_of_ring_hom_complex_lem_3 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.AuxNs39 X θ σ p p')
    (hp : ∀ c₀ i, θ p i / θ p c₀ ∈ F.aux_sym_4014) (c₀ i : κ) : θ p' i / θ p' c₀ ∈ F.aux_sym_4014 := by
  obtain ⟨s, hs, e⟩ := h.2.2
  have : θ p' i / θ p' c₀ = σ (θ p i / θ p c₀) := by
    simp only [e, Pi.smul_apply, smul_eq_mul, map_div₀, mul_div_mul_left _ _ hs]
  rw [this]; exact mem_of_ring_hom_complex_lem_4 σ (hp c₀ i)

theorem of_subfield_complex_lem_10 {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → κ → ℂ} {y : ℕ → κ' → ℂ} {ξ : κ → ℂ}
    {υ : κ' → ℂ} (h : AuxNs6773 K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)) :
    AuxNs6773 K 𝒰 (fun m (k : κ × κ') => x m k.1 * y m k.2) fun k => ξ k.1 * υ k.2 := by
  simpa using h.aux_decl_5 (fun k : κ × κ' => X (.inl k.1) * X (.inr k.2)) fun k => (mvpoly_complex_of_subfield_lem_2 K _).mul (mvpoly_complex_of_subfield_lem_2 K _)
theorem eval_eq_of_mvpoly_complex_lem_21 {κ : Type} {P : MvPolynomial (κ × κ) ℂ} {k : ℕ} (h : P.IsHomogeneous k) (x y : κ → ℂ) (s t : ℂ) :
    eval (fun e => x e.1 / s * (y e.2 / t)) P = (s * t)⁻¹ ^ k * eval (fun e => x e.1 * y e.2) P := by
  rw [← aux_lem_5346 h]; congr 2; ext e; simp only [Pi.smul_apply, smul_eq_mul]; ring
end aux_sym_2832
