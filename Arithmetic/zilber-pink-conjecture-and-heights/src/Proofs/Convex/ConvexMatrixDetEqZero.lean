import Proofs.Convex.ConvexMvpolyMatrix11
import Proofs.MvPolynomial.MvpolyMatrixFinrankEqZero3
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.Matrix.MatrixSubmoduleLinIndepEq9
import Proofs.Matrix.MatrixDetRingHom33

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_1764
open Matrix Complex aux_sym_6671 aux_sym_6671.aux_sym_8411 Filter Topology
section
variable {D : AuxStruct54} {y₀ y : aux_sym_3583 D.n ℝ} (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238)
theorem aux_eq_zero_lem_940 : D.pm y *ᵥ aux_sym_135 y = 0 := (aux_lem_27724 y).pm (by simp)
theorem aux_eq_zero_lem_1764 : D.co y y = 0 := by rw [AuxStruct54.co, aux_eq_zero_lem_940, mulVec_zero, smul_zero]
theorem convex_lem_11 (hc : Lie.aux_sym_8163) (co : Lie.AuxNs2224) (h : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  obtain ⟨a, b, -⟩ := hc _ _ y (aux_lem_12873 h)
  obtain ⟨e, -, c⟩ := co D y h
  rw [← e, ← a.image_eq, Set.image_image, Set.image_congr fun b m => (c b m).1]
  refine b.is_linear_image ⟨fun u v => funext fun i => ?_, fun t u => funext fun i => ?_⟩ <;>
    simp [Lie.aux_sym_6817, Lie.aux_sym_1028, aux_sym_135, mulVec_add, mulVec_smul] <;> ring
include ch
theorem eventually_nhds_eq_lem_11 (h : y₀ ∈ D.X) (h' : y ∈ D.X) : D.pm y₀ *ᵥ D.co y₀ y = D.co y₀ y ∧
    ∀ᶠ ξ in 𝓝 (D.co y₀ y), D.pm y₀ *ᵥ ξ = ξ → ξ ∈ D.co y₀ '' D.X :=
  let k := ((ch D).1 y₀ h).2 y h'
  ⟨k.1, eventually_nhdsWithin_iff.1 (k.2.2.2 _ self_mem_nhdsWithin)⟩
include aux_sym_1524
theorem aux_lem_12599 (h : y ∈ D.X) : D.X.InjOn (D.co y) := fun _ a u b e =>
  (((aux_sym_1524 D).2.2 y h).2.2.2 _ u (aux_sym_7565 ch aux_sym_1524 h b).2.1 (aux_sym_7565 ch aux_sym_1524 h b).2.2).1 _ (e ▸ (aux_sym_7565 ch aux_sym_1524 h a).2.2)
theorem of_complex_lem_324 (h₀ : y₀ ∈ D.X) (h : y ∈ D.X) {A ι : Type} {S : Set A} {c : A → ι → ℂ} {p : A → aux_sym_3583 D.n ℝ} (m : ∀ z ∈ S, p z ∈ D.X)
    (r : aux_sym_9292 (aux_sym_138 S c) fun z => D.co y₀ (p z)) : aux_sym_9292 (aux_sym_138 S c) fun z => D.co y (p z) := by
  have r1 : aux_sym_9292 (aux_sym_138 S c) fun z => ad D.L ℂ (-D.co y₀ (p z)) := r.aux_sym_378 (aux_sym_5248 D.L ℂ ∘ₗ (-LinearMap.id))
  have r2 : aux_sym_9292 (aux_sym_138 S c) fun z => D.e2 (-D.co y₀ (p z)) := by
    simp only [AuxStruct54.e2, sq]
    exact ((aux_sym_9292.const 1).add r1).add ((r1.aux_sym_8406 r1 (LinearMap.mul ℂ _)).aux_sym_378 ((2 : ℂ)⁻¹ • LinearMap.id))
  refine .solve ((r2.aux_sym_378 (LinearMap.mulRight ℂ (D.pm y) ∘ₗ LinearMap.mulLeft ℂ (D.pm y₀))).add (.const ((1 - D.pm y₀) * (1 - D.pm y))))
    ((r2.aux_sym_8406 (.const (aux_sym_135 y)) toLin'.toLinearMap).aux_sym_378 (I • (D.pm y₀).mulVecLin)) fun z a => ?_
  replace a := m z a
  generalize p z = u at a
  obtain ⟨aux_sym_3055, a1, t1⟩ := aux_sym_7565 ch aux_sym_1524 h₀ a
  obtain ⟨aux_sym_2416, -, t2⟩ := aux_sym_7565 ch aux_sym_1524 h a
  obtain ⟨f1, f2⟩ := aux_lem_5231 h₀ aux_sym_3055 a1 t1
  have i0 := (L.aux_eq_lem_16336 h₀).1
  have i := (L.aux_eq_lem_16336 h).1
  have k := fun u a => (((ch D).1 y h).2 u a).2.2.1
  change (D.pm y₀ * _ * D.pm y + _).det ≠ 0 ∧ (D.pm y₀ * _ * D.pm y + _) *ᵥ _ = I • D.pm y₀ *ᵥ _ *ᵥ aux_sym_135 y
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨v, z, e⟩ := exists_mulVec_eq_zero_iff.2 e
    have e1 := congrArg (D.pm y₀ *ᵥ ·) e
    simp only [mulVec_mulVec, mul_add, ← mul_assoc, mul_sub, i0, mul_one, sub_self, zero_mul, add_zero, mulVec_zero] at e1
    rw [← mulVec_mulVec, ← mulVec_mulVec] at e1
    have e2 : D.pm y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (k u a) (by
      rw [mulVec_mulVec, add_mul, mul_assoc, mul_assoc, sub_mul 1 (D.pm y), one_mul, i, sub_self, mul_zero, add_zero, ← mulVec_mulVec, f2 _ e1])
    refine z (eq_zero_of_mulVec_eq_zero (k y₀ h₀) ?_)
    rw [add_mulVec, ← mulVec_mulVec, e2, mulVec_zero] at e ⊢
    exact e
  · have e1 := (f1 _ (t1.2 ▸ of_complex_lem_594 a _)).pm rfl
    have e2 := (f1 _ (t2.2 ▸ of_complex_lem_594 a _)).pm rfl
    rw [mulVec_sub, mulVec_mulVec (aux_sym_135 y₀), (aux_eq_lem_2314 h₀ aux_sym_3055).1, one_mulVec, mulVec_sub, aux_eq_zero_lem_940, sub_zero] at e1
    rw [aux_eq_lem_9601 aux_sym_2416, mulVec_sub, mulVec_sub, e1, zero_sub, neg_eq_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at e2
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), (eventually_nhds_eq_lem_11 ch h a).1, one_mulVec, sub_self,
      mulVec_zero, add_zero, eq_neg_of_add_eq_zero_left e2, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
end

section
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5808 aux_sym_1179 aux_sym_2528 aux_sym_822 toC)
open aux_sym_2902.AuxNs2056
variable {g : ℕ} {D : AuxStruct54} {b : Fin D.n → AuxNs196 g ℤ} {π : aux_sym_3628 g → aux_sym_3583 D.n ℝ} (h : aux_sym_6412 D b π) {τ τ' Y : aux_sym_3628 g} {a : aux_sym_3583 D.n ℂ} {c : ℂ}
include h
theorem complex_eq_lem_683 (t : τ ∈ aux_sym_5808 g) : toC (aux_sym_822 τ) = (2 : ℂ) • aux_sym_74 ℂ b (aux_sym_135 (π τ)) := by
  rw [h.aux_sym_822 τ t, ← map_smul, ← map_smul, toC]
  exact (eq_of_ring_hom_lem_126 ofRealHom _).trans (congrArg _ (funext fun i => by simp [aux_sym_135]))
theorem aux_decl_178 (l1 : aux_sym_9078.AuxNs382) (t : τ ∈ aux_sym_5808 g) (w : aux_sym_7418 (π τ) c a) {B : Matrix (aux_sym_9078.aux_sym_6975 g) (Fin g) ℂ} (e : toC (aux_sym_822 τ) * B = c • B)
    (c2 : c * c = -1) : aux_sym_74 ℂ b a * B = 0 := by
  have j : toC (aux_sym_822 τ) * toC (aux_sym_822 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ t).1
    rwa [map_mul, map_neg, map_one] at this
  have k : toC (aux_sym_822 τ) * aux_sym_74 ℂ b a = aux_sym_74 ℂ b a * toC (aux_sym_822 τ) + (2 * c) • aux_sym_74 ℂ b a := by
    rw [mul_smul, ← map_smul _ c, ← w, AuxStruct54.aux_sym_905, h.toAuxStruct24.aux_sym_1028, complex_eq_lem_683 h t, smul_mul_assoc, mul_smul_comm, smul_sub, add_sub_cancel]
  have k' : toC (aux_sym_822 τ) * (aux_sym_74 ℂ b a * B) = (3 * c) • (aux_sym_74 ℂ b a * B) := by
    rw [← Matrix.mul_assoc, k, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul, ← add_smul]
    congr 1; ring
  have : toC (aux_sym_822 τ) * (toC (aux_sym_822 τ) * (aux_sym_74 ℂ b a * B)) = (3 * c) • (3 * c) • (aux_sym_74 ℂ b a * B) := by rw [k', Matrix.mul_smul, k']
  rw [← Matrix.mul_assoc, j, Matrix.neg_mul, Matrix.one_mul, smul_smul, ← neg_one_smul ℂ, ← sub_eq_zero, ← sub_smul,
    show -1 - 3 * c * (3 * c) = 8 by linear_combination -9 * c2] at this
  exact (smul_eq_zero.1 this).resolve_left (by norm_num)
theorem aux_sym_7086 (l1 : aux_sym_9078.AuxNs382) (aux_sym_6523 : aux_sym_9078.aux_sym_10416) (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (t : τ ∈ aux_sym_5808 g) : ∃ Λ : aux_sym_3628 g →ₗ[ℂ] aux_sym_3583 D.n ℂ,
    ∀ τ' ∈ aux_sym_5808 g, ∀ Y, τ' * (1 + Y) = τ + aux_sym_2528 τ * Y → D.co (π τ) (π τ') = Λ Y := by
  obtain ⟨e1, e2, -⟩ := AuxNs383.aux_sym_4958.aux_eq_lem_1074 t
  have c2 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  let V := Module.End.eigenspace (D.aux_sym_905 (π τ)).mulVecLin (-I)
  obtain ⟨l, hl⟩ := (mulRightLinearMap _ ℂ (aux_sym_1179 τ) ∘ₗ aux_sym_74 ℂ b ∘ₗ V.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun a e => Subtype.ext (h.toAuxStruct24.aux_sym_9417 (by
      have e' := aux_decl_178 h l1 t (Module.End.mem_eigenspace_iff.1 a.2) e2 c2
      change aux_sym_74 ℂ b a * aux_sym_1179 τ = 0 at e
      obtain ⟨d1, d2, d3, -⟩ := aux_sym_6523 g τ t
      have d := (d2 _ (d1 τ t).1).2.2
      rw [d3, add_zero, ← isUnit_iff_ne_zero, isUnit_nonsing_inv_det_iff] at d
      rw [← fromCols_toCols (aux_sym_74 ℂ b a)] at e e' ⊢
      rw [aux_sym_1179, fromCols_mul_fromRows, Matrix.mul_one] at e e'
      have z : (aux_sym_74 ℂ b a).toCols₁ = 0 := by
        rw [← mul_nonsing_inv_cancel_right _ (toCols₁ _) d, Matrix.mul_sub, eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e',
          sub_self, Matrix.zero_mul]
      rw [z, Matrix.zero_mul, zero_add] at e
      rw [z, e, fromCols_zero]
      exact (map_zero _).symm)))
  refine ⟨V.subtype ∘ₗ l ∘ₗ mulLeftLinearMap _ ℂ (aux_sym_1179 (aux_sym_2528 τ)), fun τ' t' Y e => ?_⟩
  obtain ⟨w, -, s⟩ := aux_sym_7565 ch aux_sym_1524 (h.bij.mapsTo t) (h.bij.mapsTo t')
  have k := aux_decl_178 h l1 t' (s.2 ▸ of_complex_lem_594 s.1 _) (AuxNs383.aux_sym_4958.aux_eq_lem_1074 t').1 I_mul_I
  have o : aux_sym_1179 τ' * (1 + Y) = aux_sym_1179 τ + aux_sym_1179 (aux_sym_2528 τ) * Y := by
    rw [aux_sym_1179, aux_sym_1179, aux_sym_1179, fromRows_mul, fromRows_mul, e, Matrix.one_mul, Matrix.one_mul]
    ext (i | i) j <;> rfl
  refine (congrArg V.subtype (LinearMap.congr_fun hl ⟨_, Module.End.mem_eigenspace_iff.2 w⟩)).symm.trans (congrArg (V.subtype ∘ₗ l) ?_)
  replace k := congrArg (fun B : Matrix (aux_sym_9078.aux_sym_6975 g) (Fin g) ℂ => ((2 : ℂ) • B) * (1 + Y)) k
  simp only [aux_eq_lem_9601 w, map_sub, map_add, map_smul, ← Matrix.smul_mul, smul_sub, smul_add, ← complex_eq_lem_683 h t, ← complex_eq_lem_683 h t'] at k
  rw [Matrix.sub_mul, (AuxNs383.aux_sym_4958.aux_eq_lem_1074 t').1, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, o] at k
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, e1, e2, aux_decl_178 h l1 t w e2 c2, Matrix.zero_mul] at k
  change aux_sym_74 ℂ b (D.co (π τ) (π τ')) * aux_sym_1179 τ = aux_sym_1179 (aux_sym_2528 τ) * Y
  refine smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) ?_
  beta_reduce
  linear_combination (norm := module) -k
end
end AuxNs1671.aux_sym_1764
