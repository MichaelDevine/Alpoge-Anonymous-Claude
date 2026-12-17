import Proofs.Matrix.MatrixDetIdeal9
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Derivation.DerivationMatrixIdeal3
import Proofs.Matrix.MatrixIdealLocalRing19
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.Y
open Matrix K A MvPowerSeries IsLocalRing
open aux_sym_6424 (of_ring_hom_lem_48 aux_lem_28887 det_lem_27 aux_lem_31527 aux_lem_28096 aux_decl_667 aux_sym_3805 aux_lem_100 aux_lem_25977 eq_of_ring_hom_lem_222)
open aux_sym_10933 hiding aux_lem_33302
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121)
abbrev primeDef_4 {h_step_10426 Sₜ} {Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop} (_ : AuxNs5550 h_step_10426 Sₜ Q) {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ}
  [Fact p.Prime] (e : aux_sym_6649 D C p) : Prop := Q e 0
abbrev auxDef_5208 {h_step_10426 Sₜ} {Q : ∀ (_ : ℕ) {n l : ℕ}, aux_sym_7836.AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop} (_ : AuxNs3454 h_step_10426 Sₜ Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p N N' m : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {P Q : aux_sym_3628 e} {Λ : aux_sym_5566.AuxStruct24 e.l} {h h' h₃ b : aux_sym_5046 e.s.N e.K}
  {r : aux_sym_7723 e.toLoc} {G G' Γ k k' : aux_sym_5046 e.s.N (aux_sym_4890 m e.W)} {G₀ γ : aux_sym_5046 e.s.N e.W} {ε : aux_sym_4890 m e.W →+* e.w.V} {φ : aux_sym_4890 m e.W →+* aux_sym_4890 m e.W}
variable (E : aux_sym_2532 e) (aux_sym_6886 : powerSeriesIdealRingHomDef)
include E
theorem aux_lem_18305 {aux_sym_1652 : ringHomDef_161} (nb : auxDef_5208 aux_sym_1652 e.toLoc) (Δ : AuxNs444 Λ P) (φ i) : derivationRingHomSumDef e.H Δ.a (e.aux_sym_78 Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, aux_sym_2616, aux_sym_9157⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.aux_sym_3947
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.ringHomDef_149 Δ.a.φ (.id _) Δ.F Δ.a.G G _ (aux_lem_7800 e u.1 f) (aux_lem_17123 E Δ)
    ⟨1, (E.K Λ).aux_sym_62 o (ideal_of_prime_lem_6 aux_decl_168 E.aux_lem_226 o.pad.1) Δ.a.φ, (one_mul _).symm⟩ aux_sym_2616 (aux_lem_28022 aux_sym_9157 ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (aux_eq_zero_lem_574 (aux_sym_3329 E) (E.aux_sym_7314.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
include aux_sym_6886
theorem ideal_eq_lem_5 {aux_sym_445 : idealRingHomDef_8} (aux_sym_4233 : auxDef_5208 aux_sym_445 e.toLoc) (Δ : AuxNs444 Λ P) (aux_sym_3055 : e.aux_sym_7879 Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.AuxNs4741 h₃ Δ.h)
    {G : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)} (wn : aux_sym_1456 p e.H e.μ Λ G) (w : e.aux_sym_7879 Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, AuxStruct302 p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ aux_sym_6522 e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ aux_sym_3755 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ aux_sym_5566.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * aux_sym_4323 e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, aux_sym_7098⟩ := sl
  obtain ⟨j, aux_sym_7167, rfl⟩ := E.aux_sym_10449.1 s2
  have o := Δ.ok.1
  have aux_sym_4350 : aux_sym_4323 e j ∈ aux_sym_5566.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (aux_sym_4323 e j) (aux_sym_9835 w.1), ← aux_sym_7098]; exact mul_mem (aux_lem_2822 e.hH.1 w.1).1 aux_sym_3055.1
  have cm : AuxNs4985 e.ringHomDef_149 (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := aux_lem_22595 ((E.aux_decl_336 (aux_sym_2467 w.1) w.2.2).1.mul_left_cancel (by
    have := aux_sym_3055.2.2
    rw [aux_sym_7098, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : aux_sym_7528 p e.H Δ.a e.ringHomDef_149 constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [aux_sym_135 aux_sym_6886 aux_decl_168 (aux_lem_17123 E Δ)]; exact (E.K Λ).aux_sym_62 o E.aux_decl_266 _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := aux_sym_4233 Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.aux_sym_9569.1 (aux_decl_983 E aux_sym_6886) fb wn
    ⟨(E.aux_decl_416 (.id _) aux_sym_7167).1.1, fun a b c => aux_lem_29800 aux_sym_4350 a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, h_step_28263, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.aux_decl_266 y.1).2 Y y
  obtain ⟨_, aux_sym_3525, aux_sym_1959⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, aux_sym_3408 E aux_sym_6886 a1 ?_, aux_sym_7167, aux_sym_7098⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (det_lem_27 y2), map_mul]
  exact mul_mem aux_sym_4350 ((E.aux_decl_416 (.id _) (aux_sym_3525.aut aux_sym_1959 (aux_sym_3525.aux_sym_3679 aux_sym_1959 y2 (E.aux_sym_4537 ▸ h_step_28263))).2).2.2 _)
theorem ideal_ring_hom_mem_lem_2 {aux_sym_1652 : ringHomDef_161} (nb : auxDef_5208 aux_sym_1652 e.toLoc) {aux_sym_445 : idealRingHomDef_8} (aux_sym_4233 : auxDef_5208 aux_sym_445 e.toLoc) (aux_sym_4960 : ∀ P Q : aux_sym_3628 e, aux_sym_7106 P Q → aux_sym_7106 Q P) (Δ : AuxNs444 Λ P)
    (m : aux_sym_7954 P h b) (sl : e.AuxNs4741 h h₃) {G : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)} (wn : aux_sym_1456 p e.H e.μ Λ G) (w : e.aux_sym_7879 Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : aux_sym_4890 Δ.m e.W →+* aux_sym_4890 1 e.W) (κ : aux_sym_5046 e.s.N (aux_sym_4890 1 e.W)) (P' : aux_sym_3628 e), auxDef_3608 e.H Λ κ ∧ AuxNs6441 e.H e.μ κ ∧ aux_sym_3755 0 Λ κ ∧
      AuxNs462 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ aux_sym_7106 P P' ∧ P'.a ∈ aux_sym_8795 D p 3 ∧ aux_sym_2504 P' h₃ b ∧
      auxDef_12272 Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨aux_sym_5336, s1, aux_sym_3055⟩ := aux_sym_3947 E aux_sym_6886 aux_sym_4960 Δ m
  obtain ⟨ξ, κ, Y, fa, y, h_step_30214, aux_sym_7167, aux_sym_7098⟩ := ideal_eq_lem_5 (r := r) E aux_sym_6886 aux_sym_4233 Δ aux_sym_3055 (aux_lem_2684 (aux_lem_1623 sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, aux_sym_2616, aux_sym_9157⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.aux_sym_3947
  have o := Δ.ok.1
  have K := E.K Λ
  have aux_sym_1197 : auxDef_3608 e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := aux_sym_6886 p 1 _ _ aux_decl_168 E.aux_decl_88 (aux_sym_3329 E)
  have q := aux_sym_135 aux_sym_6886 aux_decl_168 r.aux_sym_9569.1
  have aux_sym_425 := aux_lem_9779 K o (E.K ⊤) (aux_lem_7800 e u.1 f) aux_sym_1197 (aux_lem_18305 E nb Δ φ) f2 aux_sym_2616 aux_sym_9157 le_top z.2.2.1 (z.2.1 _ r.aux_sym_9569.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ aux_sym_6522 e.H (aux_sym_78 Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, aux_lem_27110 (pull K o (E.K ⊤) (aux_lem_7800 e u.1 f) aux_sym_1197 (aux_lem_18305 E nb Δ φ) E.aux_decl_266 y.1 y) (aux_sym_78 Δ.c).φ (aux_sym_78 Δ.c).G⟩
  have aux_sym_2778 := E.aux_sym_3679 u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (det_lem_27 (of_ring_hom_lem_48 aux_sym_1197 _)))
  obtain ⟨P', r', v⟩ := aux_exists_lem_293 E.aux_lem_226 u (iff_of_ring_hom_lem_3.1 t.aux_sym_117) (aux_sym_3549 e (h₃ * aux_sym_4323 e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : aux_sym_7106 P P' := E.trans n (aux_lem_1942 r' (by
    rw [show aux_sym_3836 e (Y'.map e.ι) = aux_sym_3549 e (aux_sym_4323 e Y') from rfl, ← map_mul (aux_sym_3549 e), Matrix.mul_assoc, ← map_mul (aux_sym_4323 e), e1, map_mul (aux_sym_4323 e) (_ * _),
      ← Matrix.mul_assoc, ← aux_sym_7098, map_mul (aux_sym_3549 e)]
    exact u) v t)
  obtain ⟨y', a', E', s, aux_sym_5702, on⟩ := aux_mem_lem_1410 v
  have aux_sym_5555 : (κ * Δ.k.map ξ).map constantCoeff ∈ aux_sym_5566.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (det_lem_27 (E.aux_decl_416 (.id _) aux_sym_2778).1), e1]
    exact mul_mem (mul_mem aux_sym_7167 aux_sym_5336) (E.aux_decl_416 (.id _) aux_sym_2778).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, h_step_30214, y.1, aux_lem_1231 n' s, aux_sym_5702, ?_, ⟨φ, f, aux_sym_425⟩, E', on, rfl⟩
  obtain ⟨-, aux_sym_6691, F', aux_sym_5404, aux_sym_9087⟩ := aux_sym_425
  exact ⟨_, E.aux_sym_10449.2 ⟨_, aux_sym_5555, rfl⟩, aux_decl_667 (aux_decl_667 aux_sym_6691 _) _, mul_mem (aux_sym_2467 w.1) ((E.aux_decl_416 (.id _) aux_sym_5555).2.2 _), Δ.c, _, aux_sym_4737 v s, φ, _, f,
    of_ring_hom_lem_119 aux_sym_5404 _ q, aux_sym_7737 w.2.2 (aux_decl_902 aux_sym_9087 _ q)⟩
end aux_sym_6671.aux_sym_4504.Y
