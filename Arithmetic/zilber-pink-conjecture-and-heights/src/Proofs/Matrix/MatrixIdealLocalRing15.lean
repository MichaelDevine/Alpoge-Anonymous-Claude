import Proofs.Matrix.MatrixIdealLocalRing10
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal2
import Proofs.Matrix.MatrixIdealLocalRingLt
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
open aux_sym_5566.AuxNs3190 (mem_of_ring_hom_subring_lem)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L L' M d : ℕ} {a : AuxStruct121 e.w 𝒞 e.s L}
  {a' : AuxStruct121 e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : aux_sym_5046 D.n ℚ} {P P' Q : aux_sym_3628 e} {b h h' : aux_sym_5046 e.s.N e.K}
  {G G₀ k : aux_sym_5046 e.s.N e.W} {x : a.R →+* e.W}
theorem aux_lem_16978 (w : auxDef_6781) (n : localRingSubringDef_2) : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) localRingRingHomDef := aux_sym_6671.aux_sym_4504.X.AuxNs3010.up ( (aux_lt_lem_309 n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (aux_sym_7252 w l j fun _ => trivial))
def auxDef_7228 {h_step_30131 : ℕ} {h_step_29970 : aux_sym_4729.Y.AuxStruct232} {X : Prop} {S : aux_sym_2723} (_ : X = AuxNs3010 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) S) (e : aux_sym_6649 D 𝒞 p) : Prop := S e
namespace AuxStruct224
variable (κ : AuxStruct224 e)
include κ
variable (red : auxDef_7228 (rfl : auxDef_6625 = AuxNs3010 (h_step_10426 := _) (Sₜ := _) _) e) (aux_sym_847 : auxDef_7228 (rfl : auxDef_715 = AuxNs3010 (h_step_10426 := _) (Sₜ := _) _) e)
include aux_sym_847
theorem aux_mem_lem_2741 (f : aux_sym_2504 P h b) : b ∈ aux_sym_5566.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (aux_sym_847.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (aux_sym_7642 u) (aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 _ trivial trivial)))) (κ.aux_sym_8570 (aux_sym_7058 m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.aux_sym_8570 (aux_sym_7058 m.1)).1, mul_one, ← mul_assoc, (κ.aux_sym_8570 m.1).1, one_mul] at this
include red
theorem aux_lem_29018 (f : aux_sym_2504 P h b) {θ} (m : θ ∈ e.aux_sym_6952) : aux_sym_2504 (P.aux_decl_212 θ) h b := by
  obtain ⟨k, mk, aux_sym_3939, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (aux_sym_847.2 P _ b w).2.2.1 θ m
  obtain ⟨aux_sym_442, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.aux_sym_8570 aux_sym_442).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (aux_lem_207 _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', aux_sym_3805 aux_sym_3939 fun i j l => Subtype.ext
    (of_det_lem_7 f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ aux_sym_10933.aux_lem_30365) i j l), mul_assoc h k k' ▸ w'⟩
omit aux_sym_847
theorem aux_exists_lem_462 (aux_sym_6857 : localRingRingHomDef e) (m : aux_sym_7954 P h b) (s : e.AuxNs4741 h h') (w : e.aux_sym_7879 ⊤ b h' G) : ∃ Q, aux_sym_7106 P Q ∧ aux_sym_2504 Q h' b := by
  obtain ⟨aux_sym_442, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, aux_sym_1197⟩ := κ.aux_sym_3884 mk
  have cm := aux_sym_7539 (κ.aux_lem_10273 aux_sym_442 z w.2.2) (det_lem_27 aux_sym_1197)
  obtain ⟨g, aux_sym_4870, rfl⟩ := w.2.1
  obtain ⟨g₁, h_step_53817, s⟩ := κ.aux_lem_24327 t.1 κ.aux_sym_5994 κ.aux_sym_3329 ⟨φ, l, fb⟩
  have aux_sym_7426 := κ.k.aux_sym_7426 _ _ _ (aux_sym_10933.aux_lem_7800 e t.1 l) _ _ _ x (κ.aux_decl_266 κ.aux_sym_5994)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := aux_sym_7426.2 _ (aux_lem_28887 aux_sym_1197) fun i j q => aux_sym_6424.aux_sym_27 κ.aux_sym_3329 (fun a h => Ideal.mem_span_singleton.1
    ((κ.ideal_eq_lem_64 ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.ringHomDef_149 * aux_sym_2935 p e.H e.μ e.W = aux_sym_2935 p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (det_lem_27 h_step_53817)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (aux_sym_9586 e.toAuxStruct242 j); omega⟩
      rw [aux_sym_2935, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.aux_sym_5994.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := aux_sym_7426.1 Z lo
  obtain ⟨aux_sym_10625, aux_sym_2906⟩ := κ.aux_lem_20795 t.1 (κ.aux_decl_266 κ.aux_sym_5994) m (aux_lem_3969 ty)
  have ae := (κ.aux_sym_1573 κ.aux_sym_5994).aux_lem_4144 (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := aux_sym_3805 f (aux_lem_100 f' (det_lem_27 (aux_lem_31527 aux_sym_10625 ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 ae)] at f
  have aux_sym_1612 : Y⁻¹.map e.W.subtype ∈ _ := aux_lem_25977 (det_lem_27 aux_sym_10625) e.W.subtype ▸ (κ.aux_sym_3884 (mem_of_ring_hom_subring_lem e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.aux_sym_1573 κ.aux_sym_5994).aux_sym_843)) (fun w _ => w.2) (aux_sym_6857 _ (.id _) Y aux_sym_10625 (κ.ideal_eq_lem_64 ▸ aux_sym_2906)))).1
  obtain ⟨Q, aux_sym_3555, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (aux_sym_4537 _ _).1 (of_ring_hom_lem_107 m _ κ.aux_sym_158.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', h_step_31102⟩ := κ.exists_of_ring_hom_lem_8 t.1 κ.aux_sym_5994 κ.aux_sym_3329 x'
  refine ⟨Q, ⟨aux_sym_3555, c, _, _, _, φ, p, _, ?_, t', ?_, of_ring_hom_lem_90 ty e.ι (ideal_comap_le_of_ring_hom_lem_2 _)⟩, _, mul_mem mk' aux_sym_1612, ?_, ?_⟩
  · rwa [← aux_sym_6769, ← aux_lem_207, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (det_lem_27 aux_sym_10625), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.aux_lem_226
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast aux_decl_168.one_lt)) (by omega)
  · rw [← aux_lem_25977 (det_lem_27 aux_sym_1197), ← Matrix.map_mul]; exact aux_decl_667 f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.aux_sym_8570 (aux_sym_7642 mk)).1, one_mul]
    exact ⟨mul_mem aux_sym_442 (aux_sym_7642 aux_sym_1612), c, x', t', φ', G', l', h_step_31102, aux_eq_lem_6549 z
      (aux_sym_7539 (κ.of_ideal_lem_73 t.1 κ.aux_sym_5994 κ.aux_sym_3329 ⟨φ, l, fb⟩ ⟨φ', l', h_step_31102⟩ (aux_lem_3969 ty)) (det_lem_27 aux_sym_10625))⟩
end AuxStruct224
theorem aux_lem_3928 (k : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxStruct224) (aux_sym_6857 : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) localRingRingHomDef) (red : auxDef_6625) (aux_sym_847 : auxDef_715) : ringHomDef_53 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( (k.aux_decl_400 (aux_sym_6857.aux_decl_400 (AuxNs3010.aux_decl_400 red aux_sym_847))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.aux_exists_lem_111 f, fun _ t => aux_lem_2735 t f, fun _ => κ.aux_lem_29018 r s f,
    fun N _ _ w => ring_hom_lem_19 (κ.aux_mem_lem_2741 s f) w N⟩, fun _ _ => κ.aux_exists_lem_462 r n⟩)
end aux_sym_6671.aux_sym_4504.X
