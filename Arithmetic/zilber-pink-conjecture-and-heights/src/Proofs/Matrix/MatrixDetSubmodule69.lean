import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq30
import Proofs.Matrix.MatrixFinrankSubmoduleEq8

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs2628
open aux_sym_6671 AuxNs6218 Filter Topology Matrix AuxNs1671.L
open aux_sym_9078 (aux_sym_3628)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem aux_lem_16416 {D E : AuxStruct54} {f : Fin D.n → Fin E.n} (h : AuxNs1671.L.aux_sym_6119 E D f) {u : aux_sym_3583 E.n ℝ} (hy : u ∘ f ∈ D.X) (m : E.aux_sym_7570 (E.aux_decl_364 u) u)
    (cm : E.aux_sym_3590 u) : D.aux_sym_3590 (u ∘ f) := by
  have aux_sym_1303 : ∀ a ∈ (E.aux_decl_364 u).map (LinearMap.funLeft ℚ ℚ f), ∀ b ∈ (E.aux_decl_364 u).map (LinearMap.funLeft ℚ ℚ f), ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    have : ad E.L ℚ a *ᵥ b = 0 := (Submodule.mem_bot ℚ).1 (cm.2.le (Submodule.subset_span ⟨a, p, b, q, rfl⟩))
    exact (h ℚ a b).symm.trans (by rw [this]; rfl)
  have le : D.aux_decl_364 (u ∘ f) ≤ (E.aux_decl_364 u).map (LinearMap.funLeft ℚ ℚ f) := sInf_le ⟨fun a p b q => by rw [aux_sym_1303 a p b q]; exact zero_mem _,
    aux_iff_lem_2020.1 (aux_sym_6671.L.aux_sym_2070.2 (Submodule.le_comap_map _ _) m.2.2)⟩
  exact ⟨hy, le_bot_iff.1 (Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact aux_sym_1303 a (le p) b (le q)))⟩
theorem continuous_eq_lem_2 (B : AuxNs6218 g) : ∃ ψ : aux_sym_3583 B.aux_sym_9779.n ℝ → aux_sym_3628 g, ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, ψ (B.π τ) = τ ∧ ContinuousAt ψ (B.π τ) := by
  obtain ⟨C, c, e⟩ : ∃ C : aux_sym_3583 B.aux_sym_9779.n ℝ → aux_sym_9078.AuxNs196 g ℝ, Continuous C ∧ ∀ τ ∈ aux_sym_9078.aux_sym_5808 g, C (B.π τ) = aux_sym_9078.aux_sym_822 τ :=
    ⟨fun y => (2 : ℝ) • ∑ i, y i • aux_sym_9078.toR (B.ρ (Pi.single i 1)), by fun_prop, fun τ h => (B.aux_sym_10830.2.2.2.2.2 τ h).symm⟩
  refine ⟨fun y => ((C y).toBlocks₁₁ * (C y).toBlocks₂₁⁻¹).map Complex.ofReal + Complex.I • ((C y).toBlocks₂₁⁻¹).map Complex.ofReal,
    fun τ h => ?_⟩
  have d : IsUnit (τ.map Complex.im).det := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  constructor
  · simp only [e τ h, aux_sym_9078.aux_sym_822, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ d,
      nonsing_inv_mul_cancel_right _ _ d]
    ext i j
    exact (congrArg (_ + ·) (mul_comm _ _)).trans (Complex.re_add_im (τ i j))
  have c1 : Continuous fun y => (C y).toBlocks₁₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have c2 : Continuous fun y => (C y).toBlocks₂₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have aux_sym_10146 : ContinuousAt (fun y => (C y).toBlocks₂₁⁻¹) (B.π τ) := (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv', e τ h, aux_sym_9078.aux_sym_822, toBlocks_fromBlocks₂₁]
    exact continuousAt_inv₀ (isUnit_nonsing_inv_det _ d).ne_zero)).comp (f := fun y => (C y).toBlocks₂₁) c2.continuousAt
  have k : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map Complex.ofReal := continuous_id.matrix_map Complex.continuous_ofReal
  have := (k.continuousAt.comp (c1.continuousAt.mul aux_sym_10146)).add ((k.continuousAt.comp aux_sym_10146).const_smul Complex.I)
  exact this
section
open aux_sym_9078 aux_sym_2832 aux_sym_2832.C
theorem aux_eq_lem_12362 (G : AuxStruct184) (l : aux_sym_3875) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) :
    ∃ V S, T = aux_sym_283 (aux_sym_358 T) V S ∧ ∀ τ, aux_sym_9078.aux_sym_7570 (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) τ → aux_sym_2832.aux_sym_7570 (aux_sym_2832.aux_decl_364 T) (aux_sym_283 τ V S) := by
  obtain ⟨v₀, s₀, aux_sym_4960, hw⟩ := (l.fld_2166 g r T h).1
  obtain ⟨m₁, -, mul⟩ := (l.aux_sym_8447 g r T h).2.2.2 _ (aux_lem_23128 l v₀ aux_sym_4960)
  have pβ := aux_lem_23128 l (-v₀) aux_sym_4960.neg
  have e := mul _ pβ
  rw [(((l.fld_164 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show aux_sym_175 (1 * 1) _ _ = aux_sym_175 1 (0 : aux_sym_8656 g r ℚ) 0 by simp [aux_sym_2832.aux_sym_6869],
    ((l.fld_164 g r).1 ℚ).2.1, ((G.f.fld_1768 _).2.2.1 T).1] at e
  generalize complexDef_601 (aux_sym_175 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.fld_1691 g r).2.2 T₁ m₁).1
  obtain ⟨aux_sym_9805, -, eq, -⟩ := (l.fld_2166 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, a1, a2⟩ := ((l.fld_2166 g r T₁ m₁).2.1 _ _ _ aux_sym_9805).1.1 (eq hw ▸ am)
  have up := (aux_eq_lem_4801 l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, aux_sym_8929, -⟩ := (l.fld_558 g r).1 T₁ m₁
  rw [← e1, aux_eq_lem_13894 G l _ aux_sym_4960.neg (τ := aux_sym_358 T₁) m₁.2 _ aux_sym_8929] at e
  have aux_sym_4369 : aux_sym_358 T = aux_sym_358 T₁ := (congrArg aux_sym_358 e).trans (aux_eq_lem_6941 _ _ _)
  rw [aux_sym_4369]
  refine ⟨_, _, e, fun τ hτ => ?_⟩
  obtain ⟨m₂, -, e2, aux_sym_7858, -⟩ := (l.fld_558 g r).2.1 τ hτ.1 (aux_sym_4028 T₁) _ aux_sym_8929
  rw [← aux_eq_lem_13894 G l _ aux_sym_4960.neg hτ.1 _ aux_sym_8929]
  refine up _ (eq hw ▸ ((l.fld_2166 g r _ m₂).2.1 _ _ _ aux_sym_9805).1.2 ?_)
  rw [aux_eq_lem_6941, e2, aux_sym_7858, (l.fld_2166 g r T₁ m₁).2.2.2 hw]
  exact ⟨hτ, a1, a2⟩
end
theorem aux_lem_11787 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) : auxDef_12661 := fun g r B M c 𝒯 hg l x h => by
  obtain ⟨ψ, hψ⟩ := continuous_eq_lem_2 B
  obtain ⟨V, S, e, li⟩ := aux_eq_lem_12362 a.G a.l h.1.1
  have am : ∀ D : AuxStruct54, ∀ u ∈ D.X, D.aux_sym_7570 (D.aux_decl_364 u) u := fun D u m => (y.aux_sym_10256 D ⊥ u (aux_lem_18342 m)).2.2.2.2.1
  have t0 : aux_sym_2832.aux_sym_358 x.1 ∈ aux_sym_9078.aux_sym_5808 g := h.1.1.2
  let f : aux_sym_3583 B.E.n ℝ → B.P r := fun u => (aux_sym_2832.aux_sym_283 (ψ (u ∘ (B.e ∘ .inl))) V S, u ∘ (B.e ∘ .inr))
  have fx : x = f (B.aux_decl_311 x) := Prod.ext (by simp only [f]; rwa [aux_sym_8685, (hψ _ t0).1]) (aux_sym_4129 _ _).symm
  have cf : ContinuousAt f (B.aux_decl_311 x) := ((a.l.fld_558 g r).2.2.2.2.2.1.continuousAt.comp
    (f := fun u : aux_sym_3583 B.E.n ℝ => (ψ (u ∘ (B.e ∘ .inl)), V, S)) (((hψ _ t0).2.comp_of_eq (f := fun u : aux_sym_3583 B.E.n ℝ => u ∘ (B.e ∘ .inl))
      (continuous_pi fun _ => continuous_apply _).continuousAt aux_sym_8685).prodMk continuousAt_const)).prodMk
    (continuous_pi fun _ => continuous_apply _).continuousAt
  refine closure_closure.le (Set.mem_of_eq_of_mem fx
    (cf.continuousWithinAt.mem_closure ((y.aux_sym_1033 B.E).2.2 _ _ (am _ _ h.2.1)) ?_))
  rintro u ⟨hu, cm⟩
  obtain ⟨u1, aux_sym_8753, rfl⟩ := aux_eq_lem_12433 B.e u
  obtain ⟨m1, aux_sym_1112⟩ := (B.aux_sym_10405.2.1 _ _).1 hu.1
  have c1 := aux_lem_16416 (aux_sym_6636 B.aux_sym_10405) (by rwa [aux_sym_6641]) (am _ _ hu.1) cm
  have c2 := aux_lem_16416 (aux_lem_3101 B.aux_sym_10405) (by rwa [aux_sym_4129]) (am _ _ hu.1) cm
  rw [aux_sym_6641] at c1
  rw [aux_sym_4129] at c2
  have a0 := ((a.G.f.fld_1852 g).2.2.2.2 _ t0).1
  obtain ⟨d1, d2⟩ := (d g _ _ _ B.aux_sym_10830).2 _ t0
  have w := aux_iff_lem_2020.1 (aux_sym_6671.L.aux_sym_2070.2 ((aux_sym_6636 B.aux_sym_10405).aux_decl_364 (y := B.aux_decl_311 x) (aux_sym_8685 (x := x) ▸ aux_mem_lem_2124 h.1.1)) hu.2)
  rw [Pi.sub_comp, aux_sym_8685, aux_sym_6641, d1] at w
  obtain ⟨τ, w', rfl⟩ := (Set.ext_iff.1 (d2 _ a0.2.1).2.1 u1).2 ⟨m1, w⟩
  have aux_sym_5420 := (li τ ⟨w'.1, a0.2.1, by simpa using add_mem w'.2 a0.2.2⟩).up (h.1.aux_le_lem_7911 a.l) h.1.2.1
  have am' := ((a.l.fld_1691 g r).2.2 _ aux_sym_5420.1).1
  have aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 (⊥ : aux_sym_2832.Sub r) := fun S u => by rw [(Submodule.mem_bot ℚ).1 u]; exact isSymm_zero
  have nm := aux_eq_lem_559 (B := B) a d ((aux_lem_23028 a aux_sym_4960 aux_sym_5420.1).aux_sym_9307 a.l)
  rw [aux_eq_lem_11440 a d aux_sym_4960 aux_sym_5420.1, aux_sym_2832.C.aux_eq_lem_6941] at nm
  have q := ((y.aux_sym_5791 _ ⊥ _ (aux_lem_18342 m1)).2.1 _ nm.1 (aux_subset_lem_45 bot_le)).2 ((((y.aux_sym_1033 _).2.1 _ m1).1 c1).le.trans (Nat.zero_le _))
  simp only [f, aux_sym_6641, aux_sym_4129, (hψ τ w'.1).1]
  refine map_mem_closure (f := fun T => ((T, aux_sym_8753) : B.P r)) (continuous_id.prodMk continuous_const) (a.b.aux_sym_7630 g r M c 𝒯 hg _ _ am')
    fun T hT => ⟨⟨h.1.aux_lem_26489.2 ((am'.aux_lem_26489.1 hT.1).up (aux_sym_5420.aux_le_lem_7911 a.l) h.1.2.1), ?_⟩, hT.2, c2⟩
  have k := (q.ge (nm.2.2 T (aux_sym_2832.aux_subset_lem_45 le_sup_left _ hT.1))).2
  rw [aux_lem_2528, Submodule.mem_bot, sub_eq_zero] at k
  show aux_sym_2902.aux_sym_297 B.e (B.π (aux_sym_2832.aux_sym_358 T)) aux_sym_8753 ∈ _
  rw [k]
  exact aux_subset_lem_45 (show B.E.aux_decl_364 (B.aux_decl_311 x) ≤ l.2 from sInf_le ⟨h.2.2.1, h.2.2.2⟩) hu
end AuxNs1671.AuxNs2628
