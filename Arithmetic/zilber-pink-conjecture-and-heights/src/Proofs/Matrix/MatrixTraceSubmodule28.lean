import Proofs.Matrix.MatrixComplex25
import Proofs.Matrix.MatrixFinrankSubmoduleEq8
import Proofs.Matrix.MatrixLinearMapRingHom20
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq22
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AuxNs1671.D
open Matrix Module aux_sym_6671 aux_sym_6671.L AuxNs1671.L
open aux_sym_6671.aux_sym_2902.AuxNs2056 (aux_sym_74 eq_of_linear_map_lem_29 aux_sym_6412 AuxStruct24 aux_sym_6157 aux_sym_8403 aux_eq_lem_10359 aux_sym_3459 aux_iff_lem_342)
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_5458 aux_sym_2941 auxDef_7669 aux_sym_5808 aux_sym_822 aux_sym_345 toR AuxNs1940 aux_sym_8668 aux_sym_7418)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_sym_7690 (y : AuxStruct119) : auxDef_7238 := fun g D =>
  let ⟨aux_sym_9779, ρ, π, s⟩ := y.aux_sym_8210 g
  let ⟨E, e, p⟩ := y.pd aux_sym_9779 D
  ⟨⟨D, aux_sym_9779, E, ρ, π, e, s, p⟩, rfl⟩

theorem aux_sym_3798 (a : AuxStruct182) : auxDef_4049 := by
  rintro g D _ π s
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  have i : Function.Injective (aux_sym_74 ℝ b) := h.aux_sym_9417
  have ex : ∀ U, D.Sub U → ∃ 𝔥 : aux_sym_9078.Lie g, auxDef_7669 𝔥 ∧ U = 𝔥.toSubmodule.comap (aux_sym_74 ℚ b) := fun U u =>
    ⟨⟨U.map (aux_sym_74 ℚ b), by rintro _ _ ⟨x, p, rfl⟩ ⟨x', p', rfl⟩; exact ⟨_, u x p x' p', h.aux_sym_1028 x x'⟩⟩,
      by rintro _ ⟨x, -, rfl⟩; exact h.aux_sym_2041 x, (Submodule.comap_map_eq_of_injective h.aux_sym_9417 U).symm⟩
  have sub : ∀ 𝔥 : aux_sym_9078.Lie g, D.Sub (𝔥.toSubmodule.comap (aux_sym_74 ℚ b)) := fun 𝔥 x p x' p' => by
    show aux_sym_74 ℚ b _ ∈ 𝔥
    rw [h.aux_sym_1028]; exact 𝔥.lie_mem p p'
  have mp : ∀ 𝔥 : aux_sym_9078.Lie g, auxDef_7669 𝔥 → (aux_sym_4713 (𝔥.toSubmodule.comap (aux_sym_74 ℚ b))).map (aux_sym_74 ℝ b) = aux_sym_9078.aux_sym_4713 𝔥 := fun 𝔥 q => by
    rw [aux_sym_4713, Submodule.map_span, Set.image_image]
    refine congrArg _ (Set.ext fun Y => ⟨?_, ?_⟩)
    · rintro ⟨x, p, rfl⟩; exact ⟨_, p, aux_sym_8403 x⟩
    · rintro ⟨A, p, rfl⟩
      obtain ⟨x, rfl⟩ := h.aux_eq_lem_4432 (q A p)
      exact ⟨x, p, (aux_sym_8403 x).symm⟩
  have m : ∀ 𝔥 : aux_sym_9078.Lie g, auxDef_7669 𝔥 → ∀ y, (2 : ℝ) • aux_sym_74 ℝ b y ∈ aux_sym_9078.aux_sym_4713 𝔥 ↔ y ∈ aux_sym_4713 (𝔥.toSubmodule.comap (aux_sym_74 ℚ b)) := fun 𝔥 q y => by
    rw [Submodule.smul_mem_iff _ two_ne_zero, ← mp 𝔥 q]
    exact ⟨fun ⟨z, p, e⟩ => i e ▸ p, fun p => ⟨y, p, rfl⟩⟩
  refine ⟨ex, fun τ t => ⟨?_, fun 𝔥 q => ⟨?_, Set.ext fun y => ⟨?_, fun u => ?_⟩, ?_⟩⟩⟩
  · obtain ⟨l, l'⟩ := (a.G.f.fld_1852 g).2.2.2.2 τ t
    refine le_antisymm (sInf_le ⟨sub _, (m _ l.2.1 _).1 (h.aux_sym_822 τ t ▸ l.2.2)⟩) ?_
    obtain ⟨-, u, v⟩ := aux_lem_32166 (h.bij.1 t)
    obtain ⟨𝔥, q, e⟩ := ex _ u
    rw [e] at v ⊢
    exact Submodule.comap_mono (l' 𝔥 (h.aux_sym_822 τ t ▸ (m _ q _).2 v))
  · have e : ∀ x, aux_sym_822 τ * toR (aux_sym_74 ℚ b x) - toR (aux_sym_74 ℚ b x) * aux_sym_822 τ = (2 : ℝ) • aux_sym_74 ℝ b (ad D.L ℝ (π τ) *ᵥ aux_sym_8218 x) := fun x => by
      rw [h.aux_sym_1028, aux_sym_8403, h.aux_sym_822 τ t, smul_sub, smul_mul_assoc, mul_smul_comm]
    refine ⟨fun n => ⟨h.bij.1 t, sub _, fun x p => (m _ q _).1 (e x ▸ n.2.2 _ p)⟩, fun n => ⟨t, q, fun A p => ?_⟩⟩
    obtain ⟨x, rfl⟩ := h.aux_eq_lem_4432 (q A p)
    exact e x ▸ (m _ q _).2 (n.2.2 x p)
  · rintro ⟨τ', u, rfl⟩
    exact ⟨h.bij.1 u.1, (m _ q _).1 (by rw [map_sub, smul_sub, ← h.aux_sym_822 τ t, ← h.aux_sym_822 τ' u.1]; exact u.2)⟩
  · obtain ⟨τ', t', rfl⟩ := h.bij.2.2 u.1
    exact ⟨τ', ⟨t', by rw [h.aux_sym_822 τ t, h.aux_sym_822 τ' t', ← smul_sub, ← map_sub]; exact (m _ q _).2 u.2⟩, rfl⟩
  · have j := (((a.G.f.fld_267 g).1 τ t).1)
    have aux_sym_5420 : ∀ w, aux_sym_74 ℝ b w ∈ aux_sym_9078.aux_sym_19 τ ↔ w ∈ D.pp (π τ) := fun w => by
      show aux_sym_822 τ * aux_sym_74 ℝ b w + aux_sym_74 ℝ b w * aux_sym_822 τ = 0 ↔ _
      rw [h.aux_sym_822 τ t] at j ⊢
      refine ⟨fun k => ⟨-(ad D.L ℝ (π τ) *ᵥ w), i ?_⟩, ?_⟩
      · have aux_sym_5336 := congrArg (aux_sym_74 ℝ b (π τ) * ·) k
        have aux_sym_5555 := congrArg (· * aux_sym_74 ℝ b (π τ)) k
        have aux_sym_3657 := congrArg (· * aux_sym_74 ℝ b w) j
        simp only [mulVecLin_apply, h.aux_sym_1028, map_neg, mul_add, add_mul, mul_sub, sub_mul, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, mul_zero, zero_mul, one_mul] at aux_sym_5336 aux_sym_5555 aux_sym_3657 ⊢
        linear_combination (norm := module) (3 / 2 : ℝ) • aux_sym_5336 - (1 / 2 : ℝ) • aux_sym_5555 - aux_sym_3657
      · rintro ⟨z, rfl⟩
        have aux_sym_5336 := congrArg (aux_sym_74 ℝ b z * ·) j
        have aux_sym_5555 := congrArg (· * aux_sym_74 ℝ b z) j
        simp only [mulVecLin_apply, h.aux_sym_1028, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
          mul_assoc, one_mul, mul_one] at aux_sym_5336 aux_sym_5555 ⊢
        linear_combination (norm := module) (1 / 2 : ℝ) • aux_sym_5555 - (1 / 2 : ℝ) • aux_sym_5336
    rw [aux_sym_9078.aux_sym_5355, AuxStruct54.aux_sym_5355, (Submodule.equivMapOfInjective _ i _).finrank_eq, ← mp 𝔥 q,
      show D.pp (π τ) = (aux_sym_9078.aux_sym_19 τ).comap (aux_sym_74 ℝ b) from Submodule.ext fun w => (aux_sym_5420 w).symm, Submodule.map_inf_eq_map_inf_comap]

section
variable {g r : ℕ} (a : AuxStruct182)
theorem aux_lem_11961 {G : ℕ} (γ : aux_sym_5458 G) {𝔩 𝔨 h_step_22272 : aux_sym_9078.Lie G} (c : aux_sym_8668 (aux_sym_345 γ.1) 𝔩 𝔨) (c' : aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_22272) : 𝔨 = h_step_22272 :=
  LieSubalgebra.ext _ _ fun A => (aux_sym_2832.aux_lem_2776 γ c A).trans (aux_sym_2832.aux_lem_2776 γ c' A).symm
theorem aux_lem_27253 {n : ℕ} (η : aux_sym_5527 n) : Function.Injective (aux_sym_47 η) := fun u v e => by
  have := congrArg (aux_sym_7426 ℝ η⁻¹ *ᵥ ·) (show aux_sym_7426 ℝ η *ᵥ u = aux_sym_7426 ℝ η *ᵥ v from e)
  simpa only [mulVec_mulVec, (aux_eq_lem_10532 η).2, one_mulVec] using this
theorem aux_eq_lem_9447 {n : ℕ} (η : aux_sym_5527 n) : (aux_sym_4062 (aux_sym_5088 η)).mulVec = aux_sym_47 η := funext fun y =>
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
include a
theorem aux_eq_lem_8636 {γ : aux_sym_5458 (g + r)} (h : aux_sym_2832.AuxNs3229 γ) {β : aux_sym_5458 g} {v c} (e : aux_sym_345 γ.1 = aux_sym_2832.aux_sym_175 (aux_sym_345 β.1) v c) :
    (∀ T ∈ aux_sym_2832.aux_sym_10858 g r, aux_sym_2832.aux_sym_358 (aux_sym_9078.aux_sym_47 γ.1 T) = aux_sym_9078.aux_sym_47 β.1 (aux_sym_2832.aux_sym_358 T)) ∧
      ∀ A, aux_sym_2832.auxDef_2505 A → aux_sym_2832.aux_sym_8626 (aux_sym_345 γ.1 * A * (aux_sym_345 γ.1)⁻¹) = aux_sym_345 β.1 * aux_sym_2832.aux_sym_8626 A * (aux_sym_345 β.1)⁻¹ := by
  obtain ⟨g1, -, g2⟩ := (a.l.fld_164 g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.fld_558 g r
  have q := ((a.l.fld_164 g r).2.2.1 γ h).1
  obtain ⟨β', s, v', c', aux_sym_4960, e'⟩ := (g1 _).1 q
  obtain rfl : β' = aux_sym_345 β.1 := by rw [← (g2 _ s v' c').1, ← e', e, (g2 _ ((a.G.f.fld_1768 g).2.1 β).1 v c).1]
  refine ⟨fun T u => ?_, fun A u => ?_⟩
  · have k := (c2 (aux_sym_2832.aux_sym_358 T) u.2 (aux_sym_2832.aux_sym_4028 T) _ (c1 T u).2.1).2.2.2.2 _ s v' c' aux_sym_4960
    rw [(c1 T u).1, ← e', ← (a.G.f.fld_1768 _).1, ← (a.G.f.fld_1768 _).1] at k
    rw [k]
    ext i j
    simp [aux_sym_2832.aux_sym_358, aux_sym_2832.aux_sym_283]
  · obtain ⟨t, b, w, S, u', -, rfl⟩ := (aux_iff_lem_698 a).1 u
    have d := SymplecticGroup.symplectic_det q.1
    rw [e'] at d ⊢
    rw [(g2 _ s v' c').2.2 t b w S u', mul_nonsing_inv_cancel_right _ _ d, aux_eq_lem_15271 a, aux_eq_lem_15271 a]
end
open AuxNs6218

theorem aux_sym_8424 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (d : auxDef_4049) : auxDef_6380 := by
  rintro g r ⟨D, aux_sym_9779, E, _, π, e, s, p⟩
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  obtain ⟨l1, aux_sym_1247, -⟩ := y.lp aux_sym_9779 D E e p
  have h_step_32988 := a.G.f.fld_1768
  have fa : ∀ (γ : aux_sym_5458 (g + r)) (β : aux_sym_5458 g) v c (u : aux_sym_5527 aux_sym_9779.n) δ (η : aux_sym_5527 E.n), aux_sym_2832.AuxNs3229 γ → aux_sym_345 γ.1 = aux_sym_2832.aux_sym_175 (aux_sym_345 β.1) v c → aux_sym_6157 b β.1 u.1 →
      η.1 = aux_sym_2902.aux_sym_3452 e u.1 δ.1 → ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, ∀ z, aux_sym_2902.aux_sym_297 e (π (aux_sym_2832.aux_sym_358 (aux_sym_9078.aux_sym_47 γ.1 T))) (aux_sym_47 δ z) = aux_sym_47 η (aux_sym_2902.aux_sym_297 e (π (aux_sym_2832.aux_sym_358 T)) z) :=
    fun γ β v c u δ η i q t k T m z => by rw [(aux_eq_lem_8636 a i q).1 T m, h.aux_sym_47 h_step_32988 t (τ := aux_sym_2832.aux_sym_358 T) m.2, aux_sym_2902.AuxStruct26.aux_sym_2493 k]
  refine ⟨fun γ i δ o => ?_, fun η o => ?_⟩
  swap
  · obtain ⟨u, aux_sym_9003, δ, aux_sym_6212, k⟩ := (l1 3 η dvd_rfl).1 o
    obtain ⟨β, t⟩ := h.aux_sym_2719 h_step_32988 a.G.f.fld_267 (((x.lv aux_sym_9779 3).1 u).1 aux_sym_9003).1
    obtain ⟨γ, i, c, q, -⟩ := (a.l.fld_164 g r).2.2.2 β 0 0 isSymm_zero
    exact ⟨γ, i, δ, aux_sym_6212, fun z m => fa γ β _ _ u δ η i q t k _ m.1 _⟩
  obtain ⟨-, β, v, c, q', q⟩ := (a.l.fld_164 g r).2.2.1 γ i
  obtain ⟨u, aux_sym_1524, t⟩ := h.aux_sym_5902 h_step_32988 β
  obtain ⟨η, k⟩ := aux_sym_1247 u δ
  have h_step_5060 := (((x.lv D 3).1 δ).1 o).1
  have h_step_4962 : aux_sym_6671.auxDef_4889 E.L E.y₀ η := ⟨fun z => by
    obtain ⟨z, z', rfl⟩ := aux_eq_lem_12433 e z
    rw [k, aux_eq_lem_9546, p.1, p.1, aux_sym_2902.AuxStruct26.aux_eq_lem_13952, aux_sym_2902.AuxStruct26.aux_eq_lem_13952, aux_sym_1524.1, h_step_5060.1], Set.ext fun z => by
    constructor
    · rintro ⟨w, m, rfl⟩
      obtain ⟨w, w', rfl⟩ := aux_eq_lem_12433 e w
      rw [aux_sym_2902.AuxStruct26.aux_sym_2493 k]
      exact (p.2.1 _ _).2 ⟨aux_sym_1524.2.le ⟨w, ((p.2.1 _ _).1 m).1, rfl⟩, h_step_5060.2.le ⟨w', ((p.2.1 _ _).1 m).2, rfl⟩⟩
    · intro m
      obtain ⟨z, z', rfl⟩ := aux_eq_lem_12433 e z
      obtain ⟨w, m1, rfl⟩ := aux_sym_1524.2.ge ((p.2.1 _ _).1 m).1
      obtain ⟨w', aux_sym_1112, rfl⟩ := h_step_5060.2.ge ((p.2.1 _ _).1 m).2
      exact ⟨_, (p.2.1 _ _).2 ⟨m1, aux_sym_1112⟩, aux_sym_2902.AuxStruct26.aux_sym_2493 k⟩⟩
  have f := fa γ β _ _ u δ η i q t k
  refine ⟨η, h_step_4962, fun cg => (l1 3 η dvd_rfl).2 ⟨u, ((x.lv aux_sym_9779 3).1 u).2 ⟨aux_sym_1524, aux_iff_lem_342.2 ?_⟩, δ, o, k⟩,
    fun z m => ⟨⟨aux_sym_2832.aux_sym_9938 a.G a.l i m.1, h_step_5060.2.le ⟨_, m.2, rfl⟩⟩, f _ m.1 _⟩, fun l => ?_⟩
  · have t' := t.aux_sym_27 3
    rw [q'] at t'
    rw [map_one]
    refine aux_sym_6157.aux_lem_361 (h.aux_sym_3339 three_pos) (mul_one 1) (fun z => ?_) .aux_sym_62
    rcases cg with cg | cg <;> simpa [aux_sym_9078.aux_sym_918.aux_sym_4059.1 cg] using t' z
  obtain ⟨𝔩, aux_sym_4629⟩ := aux_sym_2832.aux_exists_lem_379 a.G γ l.1
  obtain ⟨t1, -, t2⟩ := aux_sym_2832.aux_lem_4573 a.G a.l i aux_sym_4629
  refine ⟨(𝔩, l.2.map (aux_sym_5088 η).mulVecLin), aux_sym_4629, rfl, fun N ⟨aux_sym_7014, N', aux_sym_619, aux_sym_2634⟩ => ⟨t1 N aux_sym_7014, N', aux_sym_619, aux_sym_122.aux_lem_17073 h_step_4962 aux_sym_2634⟩, fun z n => ?_⟩
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := t2 z.1 n.1.1
  have L := fun U => x.aux_sym_6849 E E _ U (aux_sym_2902.aux_sym_297 e (π (aux_sym_2832.aux_sym_358 z.1)) z.2) ((x.lv E 3).2 η h_step_4962)
  simp only [aux_eq_lem_9447, ← f _ n.1.1] at L
  obtain ⟨m1, aux_sym_1112, -, aux_sym_9946, -⟩ := L _ n.2
  refine ⟨⟨n1 n.1, m1⟩, fun w => ⟨aux_sym_6544 w.1, m1.1, m1.2.1, (aux_lem_7492 _).ge ⟨_, w.2.2.2, (congrFun (aux_eq_lem_9447 η) _).trans (f _ n.1.1 _).symm⟩⟩,
    Set.ext fun w => ⟨?_, fun m => ?_⟩, ?_, ?_⟩
  · rintro ⟨w, m, rfl⟩
    exact ⟨aux_sym_1186.le ⟨_, m.1, rfl⟩, aux_sym_1112.le ⟨_, m.2, (f _ m.1.1 _).symm⟩⟩
  · obtain ⟨T, w⟩ := w
    obtain ⟨T, aux_sym_9003, rfl⟩ := aux_sym_1186.ge m.1
    obtain ⟨w, -, rfl⟩ := h_step_5060.2.ge ((p.2.1 _ _).1 m.2.1).2
    obtain ⟨w', aux_sym_6212, aux_sym_2337⟩ := aux_sym_1112.ge m.2
    obtain rfl := aux_lem_27253 η (aux_sym_2337.trans (f _ aux_sym_9003.1 _))
    exact ⟨(T, w), ⟨aux_sym_9003, aux_sym_6212⟩, rfl⟩
  · have n' := n1 n.1
    have sβ := ((h_step_32988 g).2.1 β).1
    have h_step_27517 := SymplecticGroup.symplectic_det sβ
    have cp : aux_sym_8668 (aux_sym_345 β.1) (aux_sym_68 l.1) (aux_sym_68 𝔩) := fun A => by
      rw [aux_iff_lem_1789 a n.1.2.1, aux_iff_lem_1789 a n'.2.1]
      refine ⟨?_, fun ⟨A', aux_sym_9003, aux_sym_6212⟩ => ?_⟩
      · rintro ⟨A, aux_sym_9003, rfl⟩
        exact ⟨_, (aux_sym_4629 A).1 aux_sym_9003, (aux_eq_lem_8636 a i q).2 A (n.1.2.1 A aux_sym_9003)⟩
      · have aux_sym_2337 := (aux_sym_2832.aux_lem_2776 γ aux_sym_4629 A').1 aux_sym_9003
        have h_step_45792 := SymplecticGroup.symplectic_det ((h_step_32988 _).2.1 γ).1
        have := (aux_eq_lem_8636 a i q).2 _ (n.1.2.1 _ aux_sym_2337)
        rw [aux_sym_2832.aux_eq_lem_16242, nonsing_inv_nonsing_inv _ h_step_45792] at aux_sym_2337 this
        rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ h_step_45792, mul_nonsing_inv_cancel_right _ _ h_step_45792, aux_sym_6212] at this
        refine ⟨_, aux_sym_2337, ?_⟩
        have := congrArg (fun X => (aux_sym_345 β.1)⁻¹ * (X * aux_sym_345 β.1)) this
        simpa only [nonsing_inv_mul_cancel_right _ _ h_step_27517, nonsing_inv_mul_cancel_left _ _ h_step_27517] using this.symm
    have e1 := (((a.G.f.fld_2676 g _ sβ).2.2 _ _ cp).2.2 (aux_sym_2832.aux_sym_358 z.1) n.1.1.2).2.2.2.2
    rw [← (h_step_32988 g).1, ← (aux_eq_lem_8636 a i q).1 _ n.1.1] at e1
    have e2 := (aux_lem_13849 a n.1).2.1
    have aux_sym_7858 := (aux_lem_13849 a n').2.1
    have aux_sym_755 := (L _ (aux_eq_lem_16618 a d n).1).2.2.1
    rw [aux_eq_lem_13396 a n.1.2.1, aux_eq_lem_13396 a (by exact n'.2.1)]
    refine congrArg₂ _ (show aux_sym_2832.aux_sym_5355 (𝔩 ⊓ aux_sym_6 g r) (aux_sym_9078.aux_sym_47 γ.1 z.1) = _ by omega) (Eq.trans (congrArg (E.aux_sym_5355 · _) ?_) aux_sym_755)
    rw [aux_sym_4565, aux_sym_4565, Submodule.map_inf_eq_map_inf_comap]
    refine congrArg (fun V => Submodule.map _ (_ ⊓ V)) (Submodule.ext fun w => ?_)
    obtain ⟨w, w', rfl⟩ := aux_eq_lem_12433 e w
    show aux_sym_74 ℚ b ((aux_sym_5088 η *ᵥ aux_sym_2902.aux_sym_297 e w w') ∘ (e ∘ .inl)) ∈ aux_sym_68 𝔩 ↔ aux_sym_74 ℚ b (aux_sym_2902.aux_sym_297 e w w' ∘ (e ∘ .inl)) ∈ aux_sym_68 l.1
    rw [aux_sym_5088, k, aux_sym_2902.AuxStruct26.aux_eq_lem_12761 _ Int.cast_zero, aux_eq_lem_9546, aux_sym_6641, aux_sym_6641, cp,
      show aux_sym_345 β.1 * _ = _ * aux_sym_345 β.1 from t.map (Int.castRingHom ℚ) w, mul_nonsing_inv_cancel_right _ _ h_step_27517]
    rfl
  · rintro 𝔲 rfl
    exact Prod.ext (aux_lem_11961 γ aux_sym_4629 (aux_sym_2832.aux_lem_30314 a.G a.l i 𝔲 n.1.1)) aux_sym_9946.symm

theorem matrix_lt_lem_8 (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → aux_sym_7418 c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → aux_sym_7418 c' R χ := by
  have aux_sym_5336 : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  refine ⟨c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1)), by positivity, fun f Q R χ s ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ e => ?_⟩
  have p : ∀ i, 0 < χ i := s.forall.2 aux_sym_2416
  refine ⟨aux_lem_10768 fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, aux_sym_3055, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ aux_sym_9490 a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (aux_sym_4648 (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le aux_sym_5336) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem aux_sym_8406 {n : ℕ} (P Q : aux_sym_5046 n ℝ) (u v : aux_sym_3583 n ℝ) : u ⬝ᵥ (Pᵀ * Q * P) *ᵥ v = (P *ᵥ u) ⬝ᵥ Q *ᵥ P *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem aux_lem_31129 (D : AuxStruct54) (y u v : aux_sym_3583 D.n ℝ) : u ⬝ᵥ D.aux_sym_6532 y *ᵥ v =
    -(ad D.L ℝ u * ad D.L ℝ v).trace - 2 * (ad D.L ℝ u * ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)).trace := by
  rw [← trace_eq_lem_82, ← trace_eq_lem_82, AuxStruct54.aux_sym_6532, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul, neg_add']
theorem aux_lt_lem_487 (aux_sym_7098 : aux_sym_9078.aux_sym_9301) {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : aux_sym_2902.auxDef_688 e) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧
    ∀ P P' (η : aux_sym_5527 E.n) y y', η.1 = aux_sym_2902.aux_sym_3452 e P.1 P'.1 → D.aux_sym_22 P c y → D'.aux_sym_22 P' c y' → E.aux_sym_22 η c' (aux_sym_2902.aux_sym_297 e y y') := by
  obtain ⟨c', p, k⟩ := matrix_lt_lem_8 (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine ⟨c', p, fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, aux_sym_2902.aux_sym_297 e χ χ', k e _ _ _ e.surjective
    ((funext aux_eq_lem_13510 : aux_sym_2902.aux_sym_297 e χ χ' ∘ e = _).symm ▸ ((aux_sym_7098 _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩⟩
  obtain ⟨u, u', rfl⟩ := aux_eq_lem_12433 e u
  obtain ⟨v, v', rfl⟩ := aux_eq_lem_12433 e v
  have t : ∀ (A : aux_sym_5046 D.n ℝ) B, (aux_sym_2902.aux_sym_3452 e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, aux_eq_lem_5667]
  rw [(funext aux_eq_lem_13510 : aux_sym_2902.aux_sym_297 e u u' ∘ e = _), (funext aux_eq_lem_13510 : aux_sym_2902.aux_sym_297 e v v' ∘ e = _), fromBlocks_mulVec, aux_sym_8406, q,
    aux_sym_2902.AuxStruct26.aux_eq_lem_12761 _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, aux_sym_8406, aux_lem_31129, h.1, aux_eq_lem_9546,
    aux_sym_2902.AuxStruct26.aux_eq_lem_13952, t]
  ring
section
variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem aux_lem_30529 (F : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ) : LinearMap.trace ℝ _ F = ∑ p, ∑ q, F (single p q 1) p q := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (stdBasis ℝ κ κ), trace, Fintype.sum_prod_type]
  simp only [diag, LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis]
theorem aux_sym_178 (A B : Matrix κ κ ℝ) (i j p q) : (A * (single i j (1 : ℝ) * B)) p q = A p i * B j q := by
  simp [mul_apply, single, ite_and]
omit [DecidableEq κ] in
theorem aux_sym_6806 (S S' Q : Matrix κ κ ℝ) :
    (fun p : κ × κ => S p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = (Sᵀ * (Q * S' * Qᵀ)).trace := by
  rw [show kroneckerMap (· * ·) Q Q *ᵥ (fun p => S' p.1 p.2) = fun p => (Q * S' * Qᵀ) p.1 p.2 from funext fun p => by
    simp only [mulVec, dotProduct, mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, kroneckerMap_apply, transpose_apply,
      mul_right_comm], dotProduct, Fintype.sum_prod_type_right]
  rfl
end
section
variable {g n : ℕ} {L : MatrixSumStruct n} {b : Fin n → AuxNs196 g ℤ}
theorem aux_eq_lem_13170 {R : Type} [CommRing R] {A : AuxNs196 g R} (h : aux_sym_2941 A) : Aᵀ = J (Fin g) R * A * J (Fin g) R := by
  have j := J_squared (Fin g) R
  unfold aux_sym_2941 at h
  have := congrArg (· * J (Fin g) R) h
  simp only [add_mul, mul_assoc, j, mul_neg, mul_one, zero_mul] at this
  rw [mul_assoc, neg_add_eq_zero.1 this]
theorem trace_eq_lem_20 (h : AuxStruct24 L b) (u v : aux_sym_3583 n ℝ) : (ad L ℝ u * ad L ℝ v).trace = (2 * g + 2) * (aux_sym_74 ℝ b u * aux_sym_74 ℝ b v).trace := by
  obtain ⟨l, hl⟩ := (aux_sym_74 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.aux_sym_9417)
  have j := J_squared (Fin g) ℝ
  have j' : ∀ X : AuxNs196 g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, j, neg_one_mul]
  let pj : AuxNs196 g ℝ →ₗ[ℝ] AuxNs196 g ℝ := (2 : ℝ)⁻¹ • (LinearMap.id + LinearMap.mulLeft ℝ (J (Fin g) ℝ) ∘ₗ
    LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap)
  have p : ∀ X, pj X = (2 : ℝ)⁻¹ • (X + J (Fin g) ℝ * (Xᵀ * J (Fin g) ℝ)) := fun _ => rfl
  have p1 : ∀ x, l (pj (aux_sym_74 ℝ b x)) = x := fun x => by
    rw [p, aux_eq_lem_13170 (h.aux_sym_2041 x), mul_assoc, mul_assoc, j', j, mul_neg, neg_neg, mul_one, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
    exact LinearMap.congr_fun hl x
  have p2 : ∀ X, aux_sym_74 ℝ b (l (pj X)) = pj X := fun X => by
    obtain ⟨x, e⟩ := h.aux_eq_lem_4432 (A := pj X) (by
      simp only [aux_sym_2941, p, transpose_smul, transpose_add, transpose_mul, J_transpose, transpose_transpose, smul_mul_assoc, mul_smul_comm,
        add_mul, mul_add, mul_assoc, j', j, neg_mul, mul_neg, mul_one, neg_neg]
      module)
    rw [← e]; exact congrArg _ (LinearMap.congr_fun hl x)
  have e : toLin' (ad L ℝ u * ad L ℝ v) = (toLin' (ad L ℝ u * ad L ℝ v) ∘ₗ l ∘ₗ pj) ∘ₗ aux_sym_74 ℝ b := LinearMap.ext fun x => congrArg _ (p1 x).symm
  have aux_sym_6470 := aux_eq_lem_13170 (h.aux_sym_2041 u)
  have aux_sym_1948 := aux_eq_lem_13170 (h.aux_sym_2041 v)
  have z : (aux_sym_74 ℝ b u).trace = 0 := by
    have := trace_transpose (aux_sym_74 ℝ b u)
    rw [aux_sym_6470, trace_mul_comm, j', trace_neg] at this
    linarith
  rw [← trace_toLin'_eq, e, LinearMap.trace_comp_comm', aux_lem_30529]
  simp only [LinearMap.comp_apply, toLin'_apply, ← mulVec_mulVec, h.aux_sym_1028, p2]
  generalize aux_sym_74 ℝ b u = A at *
  generalize aux_sym_74 ℝ b v = B at *
  have t1 : ∀ A B : AuxNs196 g ℝ, ∑ p : aux_sym_6975 g, ∑ q : aux_sym_6975 g, (A * (single p q (1 : ℝ) * B)) p q = A.trace * B.trace := fun A B => by
    simp only [aux_sym_178, trace, diag, Finset.sum_mul_sum]
  have t2 : ∀ A B : AuxNs196 g ℝ, ∑ p : aux_sym_6975 g, ∑ q : aux_sym_6975 g, (A * (single q p (1 : ℝ) * B)) p q = (A * Bᵀ).trace := fun A B => by
    simp only [aux_sym_178]; rfl
  have k : ∀ X, A * (B * pj X - pj X * B) - (B * pj X - pj X * B) * A = (2 : ℝ)⁻¹ • (A * B * (X * 1) - A * (X * B) - B * (X * A) +
      1 * (X * (B * A)) + (A * B * J _ ℝ * (Xᵀ * J _ ℝ) - A * J _ ℝ * (Xᵀ * (J _ ℝ * B)) - B * J _ ℝ * (Xᵀ * (J _ ℝ * A)) +
        J _ ℝ * (Xᵀ * (J _ ℝ * B * A)))) := fun X => by
    simp only [p, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_sub, sub_mul, mul_assoc, mul_one, one_mul]
    module
  simp only [k]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, transpose_single, t1, t2, z]
  simp only [transpose_mul, J_transpose, aux_sym_6470, aux_sym_1948, mul_assoc, j', j, neg_mul, mul_neg, neg_neg, mul_one, trace_neg, trace_mul_comm B A,
    trace_one, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring
theorem aux_eq_lem_9969 (h : AuxStruct24 L b) : ∃ (f : aux_sym_6975 g × aux_sym_6975 g → Fin n) (P : aux_sym_5527 n), f.Surjective ∧ (∀ χ : aux_sym_6975 g → ℝ, ∃ χ' : Fin n → ℝ,
    χ' ∘ f = fun p => χ p.1 * χ p.2) ∧ ∀ m, aux_sym_74 ℝ b (P.1.map Int.cast *ᵥ m) * J (Fin g) ℝ = of fun p q => m (f (p, q)) := by
  have j := J_squared (Fin g) ℤ
  have aux_sym_4960 : ∀ i, (b i * J (Fin g) ℤ)ᵀ = b i * J (Fin g) ℤ := fun i => by
    rw [transpose_mul, J_transpose, aux_eq_lem_13170 (h.sp i), ← mul_assoc, ← mul_assoc, neg_mul, j, neg_neg, one_mul]
  let B : Matrix (Sym2 (aux_sym_6975 g)) (Fin n) ℤ := of fun k i => Sym2.lift ⟨b i * J (Fin g) ℤ, fun p q => congrFun₂ (aux_sym_4960 i) q p⟩ k
  have hB : ∀ (R : Type) [CommRing R] x p q, (B.map Int.cast *ᵥ x) s(p, q) = (aux_sym_74 R b x * J (Fin g) R) p q := fun R _ x p q => by
    have e : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by ext (i | i) (j | j) <;> simp [J, one_apply]
    rw [aux_sym_2902.AuxNs2056.aux_eq_lem_14167, Finset.sum_mul, Matrix.sum_apply, ← e, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_comm]
    exact congrArg (x i * ·) (congrFun₂ (Matrix.map_mul (L := b i) (M := J (Fin g) ℤ) (f := Int.castRingHom R)) p q)
  have ex : ∀ k : Sym2 (aux_sym_6975 g), ∃ c, B *ᵥ c = Pi.single k 1 := fun k => by
    obtain ⟨S, s, e⟩ : ∃ S : AuxNs196 g ℤ, Sᵀ = S ∧ ∀ p q, S p q = (Pi.single k 1 : _ → ℤ) s(p, q) :=
      ⟨of fun p q => (Pi.single k 1 : _ → ℤ) s(p, q), Matrix.ext fun p q => congrArg (Pi.single k 1 : _ → ℤ) Sym2.eq_swap, fun _ _ => rfl⟩
    obtain ⟨c, hc⟩ := h.aux_sym_625 (-(S * J (Fin g) ℤ)) (by simp [aux_sym_2941, s, J_transpose, mul_assoc])
    refine ⟨c, funext (Sym2.ind fun p q => (hB ℤ c p q).trans ?_)⟩
    rw [hc, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one, e]
  choose c hc using ex
  have aux_sym_10091 : B * (of fun i k => c k i) = 1 := Matrix.ext fun k k' => (congrFun (hc k') k).trans (by rw [Pi.single_apply, one_apply])
  have aux_sym_3044 : (of fun i k => c k i) * B = 1 := aux_sym_2902.AuxNs2056.aux_decl_794 fun x => h.inj (aux_sym_2902.AuxNs2056.aux_decl_336 (w' := -J (Fin g) ℤ) (by rw [mul_neg, j, neg_neg])
    (Matrix.ext fun p q => by
      rw [← hB, ← hB]
      show (B *ᵥ _) _ = (B *ᵥ _) _
      rw [mulVec_mulVec, ← Matrix.mul_assoc, aux_sym_10091, Matrix.one_mul, one_mulVec]))
  generalize (of fun i k => c k i) = C at aux_sym_10091 aux_sym_3044
  let e := indexEquivOfInv aux_sym_3044 aux_sym_10091
  refine ⟨fun p => e.symm s(p.1, p.2), ⟨C.submatrix id e, B.submatrix e id, by rw [submatrix_mul_equiv, aux_sym_3044, submatrix_id_id],
    by rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, aux_sym_10091, submatrix_one_equiv]⟩,
    e.symm.surjective.forall.2 (Sym2.ind fun p q => ⟨(p, q), rfl⟩),
    fun χ => ⟨fun i => Sym2.lift ⟨fun p q => χ p * χ q, fun _ _ => mul_comm _ _⟩ (e i), funext fun p => by simp⟩,
    fun m => Matrix.ext fun p q => ?_⟩
  have : B.map (Int.cast : ℤ → ℝ) * C.map (Int.cast : ℤ → ℝ) = 1 :=
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [aux_sym_10091]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
  rw [← hB, Units.val_mk, ← submatrix_map, submatrix_mulVec_equiv, Function.comp_id, mulVec_mulVec, this, one_mulVec]
  rfl
end
theorem aux_lem_28324 (a : AuxStruct182) {g : ℕ} {D : AuxStruct54} {b : Fin D.n → AuxNs196 g ℤ} {π} (h : aux_sym_6412 D b π) {c : ℝ} (hc : 0 < c) :
    ∃ (c' : ℝ) (P : aux_sym_5527 D.n), 0 < c' ∧ ∀ τ, aux_sym_9078.AuxNs143 c τ → D.aux_sym_22 P c' (π τ) := by
  obtain ⟨c₁, p₁, k₁⟩ := a.G.f.fld_1888 g c hc
  obtain ⟨c₂, p₂, k₂⟩ := matrix_lt_lem_8 (Fin D.n) (aux_sym_6975 g × aux_sym_6975 g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := aux_eq_lem_9969 h.toAuxStruct24
  refine ⟨c₂, P, p₂, fun τ t => ⟨h.bij.1 t.1, ?_⟩⟩
  have w := (k₁ τ t).1
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.fld_92 _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.fld_267 g).1 τ t.1).1)
  have j' : ∀ X : AuxNs196 g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [aux_sym_8406, aux_lem_31129, trace_eq_lem_20 h.toAuxStruct24, trace_eq_lem_20 h.toAuxStruct24, h.aux_sym_1028, h.aux_sym_1028, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from aux_sym_6806 (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, aux_eq_lem_13170 (h.aux_sym_2041 _), J_transpose, aux_sym_9078.aux_sym_9137, h.aux_sym_822 τ t.1]
  rw [h.aux_sym_822 τ t.1] at j
  generalize aux_sym_74 ℝ b (π τ) = Y at *
  generalize aux_sym_74 ℝ b (_ *ᵥ u) = A
  generalize aux_sym_74 ℝ b (_ *ᵥ v) = B
  have aux_sym_5336 := congrArg (fun X => (A * (X * B)).trace) j
  have aux_sym_5555 := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at aux_sym_5336 aux_sym_5555 ⊢
  linear_combination (-(g : ℝ) - 1) * (aux_sym_5336 + aux_sym_5555)

theorem aux_lem_17362 (a : AuxStruct182) {D : AuxStruct54} {P c c' z} (u : 0 < c') (v : c' ≤ c) : D.aux_sym_22 P c z → D.aux_sym_22 P c' z := fun ⟨m, χ, w⟩ =>
  ⟨m, χ, (a.G.f.fld_92 _ Unit _ _ χ (u.trans_le v) w).1 _ u v⟩
theorem aux_lem_23304 (a : AuxStruct182) {g r : ℕ} {c c' : ℝ} {T : aux_sym_3628 (g + r)} (u : 0 < c') (v : c' ≤ c) (h : aux_sym_2832.auxDef_12497 c T) : aux_sym_2832.auxDef_12497 c' T :=
  ⟨h.1, (a.G.f.fld_268 g).2.1 _ _ _ u v h.2.1, h.2.2⟩

theorem aux_sym_976 (a : AuxStruct182) (y : AuxStruct119) : auxDef_5763 := fun D D' E e h P P' _ hc =>
  let ⟨η, k⟩ := (y.lp D D' E e h).2.1 P P'
  let ⟨c', p, q⟩ := aux_lt_lem_487 a.G.f.fld_92 h hc
  ⟨η, c', p, fun z z' => q P P' η z z' k⟩

theorem aux_sym_1306 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) : auxDef_11374 := by
  rintro g r ⟨D, aux_sym_9779, E, _, π, e, s, p⟩ P c hc
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  obtain ⟨c₁, P₁, p₁, k₁⟩ := aux_lem_28324 a h hc
  obtain ⟨η, c₂, p₂, k₂⟩ := aux_sym_976 a y aux_sym_9779 D E e p P₁ P _ (lt_min p₁ hc)
  obtain ⟨𝒞, f, k₃⟩ := x.aux_sym_807 D P c hc
  refine ⟨min c c₂, Prod.mk η '' 𝒞, lt_min hc p₂, f.image _, fun z m q => ?_⟩
  obtain ⟨t, u, v⟩ := k₃ _ q
  exact ⟨(η, t), ⟨t, u, rfl⟩, aux_lem_23304 a (lt_min hc p₂) (min_le_left _ _) m, v, aux_lem_17362 a (lt_min hc p₂) (min_le_right _ _)
    (k₂ _ _ (aux_lem_17362 a (lt_min p₁ hc) (min_le_left _ _) (k₁ _ m.2.1)) (aux_lem_17362 a (lt_min p₁ hc) (min_le_right _ _) q))⟩

theorem aux_sym_5138 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) : auxDef_3978 := fun g r B => by
  obtain ⟨c₀, p₀, k₀⟩ := a.G.red g
  obtain ⟨c₂, PP, p₂, k₂⟩ := x.red B.D
  have p := lt_min p₀ p₂
  choose c F p' f k using fun P => aux_sym_1306 a x y g r B P _ p
  obtain ⟨c', p₃, k₃⟩ : ∃ c' : ℝ, 0 < c' ∧ ∀ P ∈ PP, c' ≤ c P := PP.eq_empty_or_nonempty.elim
    (fun e => ⟨1, one_pos, by simp [e]⟩) fun e => let ⟨P, _, u⟩ := PP.exists_min_image c e; ⟨c P, p' P, u⟩
  refine ⟨c', ⋃ P ∈ PP, F P, p₃, PP.finite_toSet.biUnion fun P _ => f P, fun z m => ?_⟩
  obtain ⟨γ, i, m'⟩ := (a.l.fld_558 g r).2.2.2.2.2.2 c₀ k₀ _ m.1
  obtain ⟨δ, o, P, o', q⟩ := k₂ _ m.2
  obtain ⟨t, u, v1, v2, v3⟩ := k P (aux_sym_192 γ δ z) (aux_lem_23304 a p (min_le_left _ _) m') (aux_lem_17362 a p (min_le_right _ _) q)
  exact ⟨γ, i, δ, o, t, Set.mem_biUnion o' u, aux_lem_23304 a p₃ (k₃ P o') v1, v2, aux_lem_17362 a p₃ (k₃ P o') v3⟩
end AuxNs1671.D
