import Proofs.Matrix.MatrixDetIdealDefs2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyPolyLaurent12
import Proofs.IntermediateField.IntermediateFieldPolyMatrix23
import Proofs.Matrix.MatrixRingHomLt
import Proofs.Matrix.MatrixIdealLocalRingLt
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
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
theorem aux_lem_8802 (k : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxStruct224) (aut : aux_sym_5566.localRingSubringFinsetDef) : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) aux_sym_3214 := aux_sym_6671.aux_sym_4504.X.AuxNs3010.up ( (k.aux_decl_400 (aux_lt_lem_309 (h_step_30131 := aux_sym_4729.Y.aux_sym_326 3) (h_step_29970 := .top) (Q := fun H c _ => aux_sym_3755 H c) fun _ _ _ σ =>
  (aux_lt_lem_731 aut σ).aux_lem_508 fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, of_prime_lem_152 aux_decl_168 l (AuxNs4163.aux_sym_211 κ.aux_sym_5994), u⟩)
namespace aux_sym_3214
variable (κ : aux_sym_3214 e)
include κ
end aux_sym_3214
theorem aux_lem_6204 (k : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxStruct224) (aut : aux_sym_5566.localRingSubringFinsetDef) (lb : aux_sym_5566.subringDef_16) (reg : aux_sym_5566.idealDef_77) (aux_sym_9502 : AuxNs5964.matrixDetRingHomDef_12) : subringComplexDef := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( ((aux_lem_8802 k aut).aux_decl_400 ((aux_lt_lem_309 lb).aux_decl_400
    ((aux_lt_lem_309 reg).aux_decl_400 aux_sym_9502))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, aux_sym_9502⟩ M aux_sym_3979 a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, aux_sym_9003, pm⟩ => by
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
  rw [sub_dotProduct]; omega)
end aux_sym_6671.aux_sym_6390.AuxNs3591
