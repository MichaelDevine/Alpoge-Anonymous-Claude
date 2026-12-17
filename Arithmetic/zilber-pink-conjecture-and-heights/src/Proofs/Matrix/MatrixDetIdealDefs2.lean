import Proofs.Matrix.MatrixDetIdeal10
import Proofs.MvPolynomial.MvpolyMatrixDetLt2
import Proofs.MvPolynomial.MvpolyPolyLaurent11
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.Derivation.DerivationMatrixDetDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs3591
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_4504.K aux_sym_4504.X AuxNs4163 IsLocalRing
open Lie (AuxNs120)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over)
open aux_sym_5566 (G T)
open aux_sym_5566.AuxNs3190 (mem_of_ring_hom_subring_lem)

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : aux_sym_9729 e L} {b : aux_sym_9729 e L'}
  {c : aux_sym_9729 e L''} {α β θ : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {E E' : AuxStruct153 e} {ξ : a.R →+* e.w.V}
variable (e) in
structure aux_sym_3214 : Prop extends AuxStruct224 e where
  aux_sym_8905 : ∃ c, IsUnit (c.factorial : e.W) ∧ aux_sym_3755 e.H c
theorem aux_sym_8706 (k : aux_sym_9184 AuxStruct224) (aut : aux_sym_5566.auxDef_11238) : aux_sym_9184 aux_sym_3214 := (k.aux_decl_400 (aux_lt_lem_938 (Q := fun H c _ => aux_sym_3755 H c) fun _ _ _ σ =>
  (aux_sym_8905 aut σ).imp fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, of_prime_lem_152 aux_decl_168 l (AuxNs4163.aux_sym_211 κ.aux_sym_5994), u⟩
variable (e) in
abbrev aux_sym_7980 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem aux_sym_3131 : Function.Injective (aux_sym_7980 e) := e.w.V.subtype_injective.comp (aux_injective_lem_259 e.toLoc)
theorem aux_sym_561 {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : aux_sym_4323 e (g * h) = aux_sym_4323 e g * aux_sym_4323 e h :=
  Matrix.map_mul (f := aux_sym_7980 e)
theorem aux_eq_lem_4373 : aux_sym_4323 e (1 : aux_sym_4702 e) = 1 := aux_eq_lem_13814 (aux_sym_7980 e)
theorem eq_of_ring_hom_lem_255 {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => aux_injective_lem_259 e.toLoc (DFunLike.congr_fun h r)
theorem aux_sym_2187 : 3 ∣ 3 * M := dvd_mul_right 3 M
namespace aux_sym_3214
variable (κ : aux_sym_3214 e)
include κ
theorem aux_sym_5889 (j : e.W →+* A) : aux_sym_5566.aux_sym_8465 e.H A ∧ aux_sym_5566.aux_sym_10.AuxNs1249 e.H A := let ⟨_, u, k⟩ := κ.aux_sym_8905; k.aux_sym_9587 A (of_ring_hom_lem_134 u j)
theorem aux_sym_10449 : aux_sym_5566.AuxStruct77 e.H e.W := (κ.aux_sym_5889 (.id _)).1.toAuxStruct77
theorem aux_lem_162 : aux_sym_5566.AuxStruct77 e.H ℂ := (κ.aux_sym_5889 (aux_sym_7980 e)).1.toAuxStruct77
theorem aux_sym_2825 {g : aux_sym_4702 e} (h : g ∈ G e.H ⊤ ⊤) : ringHomSubringDef e.H g := ⟨κ.aux_sym_10449.aux_lem_22736 h, fun _ _ f => mem_of_ring_hom_subring_lem f κ.aux_sym_10449.two (fun _ _ => trivial) h⟩
theorem aux_decl_367 {g : aux_sym_4702 e} (a : AuxNs120 e.H.L g) (h : aux_sym_4323 e g ∈ G e.H ⊤ ⊤) : g ∈ G e.H ⊤ ⊤ := let ⟨_, u, k⟩ := κ.aux_sym_8905; k.loc _ u g a ℂ (aux_sym_7980 e) h
theorem aux_sym_4537 : (aux_sym_6695 p e.W).IsMaximal := show (Ideal.span _).IsMaximal from κ.ideal_eq_lem_64 ▸ maximalIdeal.isMaximal e.W
theorem aux_sym_7793 : ∃ ρ : e.w.V →+* e.W ⧸ aux_sym_6695 p e.W, ρ.comp e.ι = Ideal.Quotient.mk _ := by
  let ε := RingEquiv.ofBijective (Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.aux_sym_158.ge) ⟨Ideal.quotientMap_injective' κ.aux_sym_158.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.aux_sym_7314.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((X.aux_sym_4537 _ _).2 t)).symm⟩⟩
  exact ⟨ε.symm.toRingHom.comp (Ideal.Quotient.mk _), RingHom.ext fun w => ε.symm_apply_apply (Ideal.Quotient.mk _ w)⟩
theorem comp (l : 3 ∣ L) (l' : 3 ∣ L') (hb : b ∈ e.𝒜 L') {η g η' g'} (o : Over a b η g α) (o' : Over b c η' g' β) :
    Over a c (η.comp η') (Units.map η.mapMatrix.toMonoidHom g' * g) (β * α) := by
  obtain ⟨φ, f⟩ := aux_sym_10933.aux_exists_lem_184 e hb
  have := a.aux_sym_7045
  refine ⟨fun i => ?_, (aux_iff_lem_1719 e.toAuxStruct242).2 (aux_sym_3805 (aux_decl_667 (aux_lem_21437 o') η) (aux_lem_21437 o)), fun v => (one_smul _ _).trans
    (e.hH.2.1 ▸ (aux_lem_31527 (of_ring_hom_lem_48 (aux_lem_6248 o') η) (aux_lem_6248 o)).1.2 v), fun x y E h => ?_⟩
  · have h := aux_sym_6671.aux_sym_6522.aux_lem_4758 (aux_lem_28487 o (.id _) φ i) ((aux_sym_6671.aux_sym_6522.aux_sym_3139 (aux_sym_10933.aux_lem_7800 e hb f)).aux_lem_31348 (x := η)
      (Ideal.mem_span_singleton_self (p : a.R)) (aux_lem_28487 o' φ (.id _)) (a.d i))
    rw [derivationRingHomSumDef, e.hH.2.1] at h
    simp only [aux_sym_6649.aux_sym_78, RingHom.id_apply, aux_decl_322] at h
    exact h
  obtain ⟨E₁, u, v⟩ := aux_eq_lem_2389 κ.aux_lem_226 l o h
  obtain ⟨E₂, u', v'⟩ := aux_eq_lem_2389 κ.aux_lem_226 l' o' u
  refine ⟨E, E₂, h, aux_lem_12298 β α y ▸ u', ?_⟩
  rw [Nat.cast_one, one_smul, aux_eq_lem_12289, ← Matrix.mul_assoc, v', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
  exact congrArg (· * E) (Matrix.map_mul (f := e.w.V.subtype.comp x) (L := g'.1.map η)).symm
theorem aux_decl_369 {a : aux_sym_9729 e (3 * M)} {ξ} (aux_sym_3979 : M.Coprime p) (ha : a ∈ e.𝒜 _) (o : a.aux_sym_7508 ξ y E) (h : AuxStruct26 D p θ) (f : aux_sym_79 θ y = y) :
    ∃ M', M'.Coprime p ∧ ∃ c ∈ e.𝒜 (3 * M'), ∃ η g η' g' ζ E', Over c a η g 1 ∧ Over c a η' g' θ ∧ RingHom.comp ζ η = ξ ∧
      RingHom.comp ζ η' = ξ ∧ c.aux_sym_7508 ζ y E' := by
  obtain ⟨d, cd, h⟩ := h
  obtain ⟨a₁, m₁, x₁, η₁, g₁, E₁, u₁, v₁, o₁⟩ := aux_sym_6318 ha (mul_assoc 3 M _).symm aux_sym_3979 cd (aux_lem_3587 h.1) (aux_sym_778 o) ((aux_lem_7875 y).symm ▸ o)
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, aux_sym_2424, v₂, o₂⟩ := aux_sym_6318 ha (mul_assoc 3 M _).symm aux_sym_3979 cd h (aux_sym_778 o) (f.symm ▸ o)
  obtain ⟨c, m, η, η', g, g', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.fld_1150.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ aux_sym_2424
  exact ⟨_, aux_sym_3979.mul_left (cd.pow_left 2), c, m, _, _, _, _, ζ, E', mul_one (1 : aux_sym_5046 D.n ℚ) ▸ κ.comp aux_sym_2187 aux_sym_2187 m₁ w₁ o₁,
    mul_one θ ▸ κ.comp aux_sym_2187 aux_sym_2187 m₂ w₂ o₂, v₁, v₂, w⟩
theorem aux_decl_68 (l : 3 ∣ L) (l' : 3 ∣ L') {η g η' g'} (o : Over a b η g 1) (o' : Over a b η' g' θ) (u : a.aux_sym_7508 ξ y E) (f : aux_sym_79 θ y = y)
    (h : ξ.comp η' = ξ.comp η) (v : b.aux_sym_7508 (ξ.comp η) y E') : E' * aux_decl_38 θ = ((g'.1 * g⁻¹.1).map ξ).map e.w.V.subtype * E' := by
  obtain ⟨E₂, s, t⟩ := aux_eq_lem_2389 κ.aux_lem_226 l o' u
  rw [f, h] at s
  rw [← aux_eq_lem_15347 κ.aux_lem_226 l' v s, t, aux_eq_lem_15347 κ.aux_lem_226 l' (aux_lem_15920 κ.aux_lem_226 l o u) s, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
    Units.inv_mul_cancel_right]
omit κ in
theorem aux_decl_299 (i) : i ∈ Set.range (fun j => (e.s.low j).1) ↔ e.H.wt i ⬝ᵥ e.μ = -1 := by
  have := e.hH.2.2 i
  refine ⟨fun ⟨j, h⟩ => ?_, fun h => ⟨e.s.low.symm ⟨i, Fin.ext (by show _ = 0; omega)⟩, by simp⟩⟩
  rw [show e.s.w i = 0 from h ▸ (e.s.low j).2] at this
  exact eq_neg_of_add_eq_zero_left this
omit κ in
theorem aux_lem_260 : Function.Injective fun j => (e.s.low j).1 := Subtype.val_injective.comp e.s.low.injective
theorem aux_sym_7353 {η g} (o : Over a b η g α) : (of fun i j => a.d i (η (b.t j))) * (of fun i j => b.A i (e.s.low j).1).map η =
    (of fun i j => a.A i (e.s.low j).1) * (g.1.submatrix (fun j => (e.s.low j).1) fun j => (e.s.low j).1)ᵀ := Matrix.ext fun i j => by
  have : (∑ r, a.d i (η (b.t r)) • fun c => η (b.A r c)) _ = (g.1 *ᵥ ∑ r, a.d i (a.t r) • fun c => a.A r c) _ :=
    aux_sym_1211 (κ.aux_sym_1573 ⟨a.aux_sym_6746, a.aux_sym_7045⟩) (aux_lem_28487 o (.id _) (.id _) i) (aux_lem_6248 o).1 (aux_lem_21437 o) ((aux_decl_299 _).1 ⟨j, rfl⟩)
  rw [aux_decl_322, Finset.sum_apply] at this
  exact this.trans ((aux_eq_lem_8350 aux_lem_260 (fun c => (abs_le.1 (aux_sym_9586 e.toAuxStruct242 c)).1) aux_decl_299 (aux_lem_21437 o) _ j).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
end aux_sym_3214

theorem aux_sym_7435 (k : aux_sym_9184 AuxStruct224) (aut : aux_sym_5566.auxDef_11238) (lb : aux_sym_5566.aux_sym_8344) (reg : aux_sym_5566.auxDef_9754) (aux_sym_9502 : AuxNs5964.matrixDetRingHomDef_18) : subringComplexDef_11 := ((aux_sym_8706 k aut).aux_decl_400 ((aux_lt_lem_938 lb).aux_decl_400
    ((aux_lt_lem_938 reg).aux_decl_400 aux_sym_9502))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, aux_sym_9502⟩ M aux_sym_3979 a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, aux_sym_9003, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, aux_sym_1860⟩ := κ.aux_decl_369 aux_sym_3979 ha o pp fx
  obtain ⟨_, u₀, aux_sym_6518⟩ := κ.aux_sym_8905
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := aux_eq_zero_lem_920 e.hH.1 h; aux_sym_9003 j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have aux_sym_1524 := aux_lem_31527 (aux_lem_6248 o₂) (inv_eq_right_inv g₁.mul_inv ▸ aux_lem_28887 (aux_lem_6248 o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := aux_lem_7977 aux_sym_6518 (of_ring_hom_lem_134 u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (aux_sym_7252 κ.aux_sym_7314 l₁ (aux_sym_7980 e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (of_ring_hom_lem_48 aux_sym_1524 ζ).1 v2
    (aux_decl_336 o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.aux_decl_68 aux_sym_2187 aux_sym_2187 o₁ o₂ aux_sym_1860 fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), AuxNs6441 e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := aux_sym_5566.aux_eq_lem_6182 h; aux_sym_3805 (z ▸ aux_lem_29681 _) ((aux_iff_lem_1719 e.toAuxStruct242).1
    (of_complex_lem_915 e.toAuxStruct242 (a.fr _ _ _ o).2.1 ((aux_lem_7875 y).symm ▸ fr) aux_lem_21038 (c := 1) (by rw [one_smul, aux_eq_lem_8533, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := aux_sym_9502 _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.aux_sym_7353 o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.aux_sym_7353 o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.aux_sym_1211.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (det_lem_11 aux_sym_3214.aux_lem_260 (fun c => (abs_le.1 (aux_sym_9586 e.toAuxStruct242 c)).1) aux_sym_3214.aux_decl_299
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (aux_decl_667 (aux_lem_21437 o₁) ζ)
      (((κ.aux_sym_5889 e.ι).1.aux_lem_22736 hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.aux_sym_7793
  have := κ.aux_sym_5994.2
  obtain ⟨aux_sym_3391, ε, hε, s, hs, e₅⟩ := subring_eq_of_ideal_local_ring_lem aux_sym_6518 u₀ κ.aux_sym_4537 (aux_injective_lem_259 e.toLoc) r (fun t h u => (reg _ _ (aux_sym_7252 κ.aux_sym_7314 l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (of_ring_hom_lem_48 aux_sym_1524 z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have h_step_34083 : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.aux_sym_5889 (aux_sym_7980 e)).2 (aux_lem_16091 ((κ.aux_sym_5889 e.ι).1.aux_lem_22736 (Λ := ⊤) (aux_sym_5566.aux_lem_7219 hs)) _) (by
    obtain ⟨_, rfl⟩ := aux_sym_5566.aux_eq_lem_6182 hs
    rw [diagonal_map (map_zero _)]; exact aux_lem_27819)) ht
  have e₆ : aux_sym_4323 e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have h_step_12782 : AuxNs6441 e.H e.μ ε := fun i j h => aux_sym_3131 (((congrFun₂ e₆ i j).trans (fg _ h_step_34083 i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, h_step_34083, rfl, κ.aux_sym_2825 hε, h_step_12782, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.exists_of_ring_hom_lem_8 hc κ.aux_sym_5994 κ.aux_sym_3329 z
  have cm := aux_lem_2262 (aux_lem_28022 (eq_of_ring_hom_lem_160 z) (κ.aux_lem_32046 hc κ.aux_sym_5994 κ.aux_sym_3329 ha cd (aux_lem_3587 hθ.1) o₁ hQ hP))
    (κ.aux_lem_32046 hc κ.aux_sym_5994 κ.aux_sym_3329 ha cd hθ o₂ hQ ((eq_of_ring_hom_lem_255 e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (aux_injective_lem_259 e.toLoc) (by
    obtain ⟨_, rfl⟩ := aux_sym_5566.aux_eq_lem_6182 hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.aux_lem_24327 ha κ.aux_sym_5994 κ.aux_sym_3329 hP
  have h_step_45904 := aux_lem_5729 κ.aux_sym_10449 hε
  have γ := κ.aux_sym_1573 κ.aux_sym_5994
  have sq := γ.aux_eq_lem_3176 (p := p) (aux_decl_667 h_step_12782 e.ringHomDef_149)
  have c₁ : AuxNs4985 e.ringHomDef_149 (aux_sym_2935 p e.H e.μ _ * g₀) (aux_sym_2935 p e.H e.μ _ * (aux_sym_76 p e.H e.μ (ε.map e.ringHomDef_149) * g₀ * ε⁻¹)) ε := by
    rw [AuxNs4985, mul_assoc, nonsing_inv_mul_cancel_right _ _ (det_lem_27 h_step_45904), ← mul_assoc, ← sq, mul_assoc]
  have h_step_54024 := aux_lem_31527 (aux_lem_31527 (γ.aux_lem_28637 κ.aux_sym_5994.1 (of_ring_hom_lem_48 h_step_45904 _) sq) a₀) (aux_lem_28887 h_step_45904)
  generalize aux_sym_76 p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ h_step_54024
  have e₈ : diagonal (e.ringHomDef_149 ∘ l) * u = u * diagonal l := aux_eq_lem_12943 (H := e.H) (μ := e.μ) κ.aux_sym_5994.1 (h_step_45904.1.1.mul_right_cancel (by
    have := aux_lem_2262 cm c₁
    rw [e₇, AuxNs4985, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, aux_sym_2935, commute_diagonal, ← aux_sym_2935, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨h_step_54024.1, fun i j h => aux_iff_lem_1787.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega

end aux_sym_6671.aux_sym_6390.AuxNs3591
