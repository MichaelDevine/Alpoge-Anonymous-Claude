import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_6501
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)

variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}

theorem aux_iff_lem_372 (h : y ∈ D.X) {a : aux_sym_3583 D.n ℚ} : a ∈ D.aux_sym_5619 (D.aux_decl_364 y) ↔ aux_sym_8701 D y a := by
  refine ⟨fun e => aux_iff_lem_1689.1 (aux_sym_7515 e) y (aux_lem_32166 h).2.2, fun e => aux_iff_lem_1823.2 fun x hx => ?_⟩
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [aux_sym_211, b, c, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ aux_sym_4713 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := aux_lem_33201.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [aux_eq_lem_10312, ← aux_eq_lem_3564, show ad D.L ℝ y *ᵥ aux_sym_8218 a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.aux_decl_364 y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [aux_eq_lem_10312, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem aux_sym_9739 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) : AuxNs81 := by
  refine fun D => ⟨fun U t y x aux_sym_1530 le ne hx p => lt_of_le_of_ne (sInf_le ⟨(aux_lem_32166 aux_sym_1530.1.1).2.1, ?_⟩) fun e => ne ?_,
    fun y hy => ⟨?_, fun N ⟨U, a, b, d⟩ => ⟨fun γ hγ => ?_, U, a, ?_, d⟩⟩⟩
  · exact sub_add_cancel x y ▸ add_mem (aux_sym_2070.2 le hx.2) (aux_lem_32166 aux_sym_1530.1.1).2.2
  · have c := aux_iff_lem_1823.1 ((aux_iff_lem_372 hx.1).2 (p.2 _ p.1 (aux_sym_6513 _)))
    have k : ∀ w ∈ aux_sym_4713 U, ad D.L ℝ x *ᵥ w ∈ (⊥ : Submodule ℝ (aux_sym_3583 D.n ℝ)) :=
      aux_sym_10238 fun a ha => p.2 a ha (c a (e.ge (le ha)))
    refine le_bot_iff.1 ((((aux_sym_5655 D U y).2 aux_sym_1530).1 x hx).2 ⊥ (aux_sym_122.aux_lem_18342 hx.1).2.1 fun w hw => ?_)
    have := aux_eq_lem_12914 hx.1 hw.2
    rw [(Submodule.mem_bot ℝ).1 (k w hw.1), mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _
  · obtain ⟨N, d⟩ := (aux_sym_10256 D _ y (aux_lem_4423 (aux_lem_32166 hy))).1
    exact ⟨N, _, aux_lem_32166 hy, (aux_lem_32166 hy).2.1, d⟩
  · have aux_sym_1524 := (((lv D 3).1 γ).1 hγ).1
    have is := (lv D 3).2 γ aux_sym_1524
    obtain ⟨c1, -, -, c2, -⟩ := aux_sym_6849 D D _ U y is (aux_lem_4423 a)
    rw [aux_sym_122.aux_eq_lem_9447] at c1 c2
    refine ⟨_, ⟨c1.1, c1.2.1, aux_sym_122.aux_mem_lem_127 a.2.2⟩, ?_, aux_sym_122.aux_lem_17073 aux_sym_1524 d⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    refine c2.ge ⟨_, b z hz w hw, ?_⟩
    simp only [mulVecLin_apply]
    rw [mulVec_mulVec, is.2.2.1, mulVec_mulVec]
  · have l : D.aux_decl_364 y ≤ U := sInf_le a.2
    have e : aux_sym_4713 U ⊓ D.pp y = aux_sym_4713 (D.aux_decl_364 y) ⊓ D.pp y := by
      refine le_antisymm (fun w hw => ⟨?_, hw.2⟩) (inf_le_inf_right _ (aux_sym_2070.2 l))
      have := mem_of_submodule_lem_51 (L := D.L) (W := aux_sym_4713 (D.aux_decl_364 y)) (fun z hz w hw => aux_sym_7515 (b z hz w hw)) y a.2.2 _
        (aux_sym_10238 (aux_lem_4423 a).2.2 w hw.1)
      rw [aux_eq_lem_12914 hy hw.2] at this
      exact neg_mem_iff.1 this
    rw [sd, aux_sym_5355, aux_sym_5355, e]

theorem aux_lem_26092 {κ : Type} {a b : κ → ℂ} (h : aux_sym_5591 a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0

theorem aux_sym_8421 (f1 : aux_sym_2859.aux_sym_5369) : aux_sym_3388 := by
  classical
  intro D C k y ⟨hy, aux_sym_3939, hζ, hr⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  have one : ∀ x ∈ D.X, ∀ γ ∈ D.aux_sym_5807 3, C.AuxNs1714 (RingEquiv.refl ℂ) x (aux_sym_47 γ x) fun _ => γ.1 := fun x hx γ hγ =>
    (C.one x hx _ _).2 ⟨γ, hγ, rfl, fun N _ i j => by rw [sub_self]; exact dvd_zero _⟩
  have aux_sym_4629 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ x x' v, C.AuxNs1714 σ x x' v → aux_sym_5591 (fun i => σ (C.θ 3 x i)) (C.θ 3 x') :=
    fun σ h x x' v m => ((C.ex 3 σ three_pos dvd_rfl (h _ hζ)).2 x x' v m (C.wf _ _ _ _ m).2.2.1).2.2
  refine ⟨fun γ hγ => ?_, fun σ h => ?_, fun x S H => ?_⟩
  · have m := (C.wf _ _ _ _ (one y hy γ hγ)).2.1
    exact ⟨m, aux_sym_3939, hζ, fun i j => aux_lem_26092 ((B.sep y hy _ m).2 ⟨γ, hγ, rfl⟩) i j ▸ hr i j⟩
  · obtain ⟨y', u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl (h _ hζ)).1 y hy
    have m' := (C.wf _ _ _ _ m).2.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y' m')
    have e : ∀ i, C.θ 3 y' i / C.θ 3 y' j = C.θ 3 y i / C.θ 3 y j := fun i =>
      (aux_lem_26092 (aux_sym_4629 σ h _ _ _ m) i j).trans ((map_div₀ σ _ _).symm.trans (h _ (hr i j)))
    replace hj : C.θ 3 y' j ≠ 0 := hj
    have aux_sym_3336 : C.θ 3 y j ≠ 0 := fun z => by
      have := e j
      rw [div_self hj, z, div_zero] at this
      exact one_ne_zero this
    obtain ⟨γ, hγ, e'⟩ := (B.sep y' m' y hy).1 ⟨C.θ 3 y j / C.θ 3 y' j, div_ne_zero aux_sym_3336 hj, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ aux_sym_3336]⟩
    have := C.mul _ _ _ _ _ _ _ m (one y' m' γ hγ)
    rw [← e'] at this
    exact ⟨_, this⟩
  · obtain ⟨_, -, _, m⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
    obtain ⟨k₁, a1, a2, a3, aux_sym_6438⟩ := f1 k (Fin (C.r 3) × Fin (C.r 3)) (fun p => C.θ 3 x p.1 / C.θ 3 x p.2)
      (S.image fun z p => C.θ 3 z p.1 / C.θ 3 z p.2) fun σ hσ => by
        obtain ⟨x', hS, v, m⟩ := H σ hσ
        exact Finset.mem_image.2 ⟨x', hS, funext fun p => (aux_lem_26092 (aux_sym_4629 σ hσ _ _ _ m) _ _).trans (map_div₀ σ _ _).symm⟩
    exact ⟨k₁, ⟨(C.wf _ _ _ _ m).1, a1, a2 hζ, fun i j => aux_sym_6438 (i, j)⟩, a3.trans (Nat.mul_le_mul_left _ Finset.card_image_le)⟩

end aux_sym_6671.aux_sym_2902.aux_sym_6501
