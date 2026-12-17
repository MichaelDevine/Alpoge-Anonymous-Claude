import Proofs.Matrix.MatrixDetFinrankEq20
import Proofs.Matrix.MatrixDetRingHom33
import Proofs.Convex.ConvexMatrixDetIff
import Proofs.General.AuxLemmas228
import Proofs.Polynomial.PolyMatrixDetEq9
import Proofs.Matrix.MatrixTraceSubmoduleEq4
import Proofs.Matrix.MatrixFinrankSubmoduleMem2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.AuxNs3645
open Matrix Complex AuxNs383 Finset aux_sym_2281.B aux_sym_2281.AuxNs2912
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_345 aux_sym_7570 aux_sym_5355 aux_sym_4713 aux_sym_19 aux_sym_2941 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_9137 aux_sym_5787 aux_sym_179)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 aux_sym_2504 AuxNs564 auxDef_4889 AuxNs326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

open aux_sym_9078 (toC aux_sym_6817 auxDef_3694 co auxDef_12087 aux_sym_2528 slice aux_sym_1179 aux_sym_9036)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {Y Y₀ A A' ξ aux_sym_444 y : Matrix κ κ ℂ}
def aux_sym_360 (Y A : Matrix κ κ ℂ) : Prop := Y * A = I • A ∧ A * Y = -(I • A)

theorem aux_lem_15939 {V : Type} [AddCommGroup V] [Module ℂ V] {v : V} (h : I • v = -(I • v)) : v = 0 :=
  (smul_eq_zero.1 ((add_smul I I v).trans (add_eq_zero_iff_eq_neg.2 h))).resolve_left
    (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem aux_iff_lem_359 (s : Y * Y = -1) : aux_sym_360 Y A ↔ Y * A - A * Y = (2 : ℂ) • I • A := by
  refine ⟨fun h => by rw [h.1, h.2, sub_neg_eq_add, two_smul], fun h => ?_⟩
  have e : (2 * I) • (Y * A + A * Y) = 0 := by
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, mul_smul, ← h, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s,
      mul_assoc A, s, neg_one_mul, mul_neg_one]
    abel
  have e' := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  rw [e', sub_neg_eq_add, ← two_smul ℂ] at h
  have e'' := smul_right_injective _ two_ne_zero h
  exact ⟨e'', e'.trans (congrArg Neg.neg e'')⟩

omit [DecidableEq κ] in
theorem aux_sym_360.mul (h : aux_sym_360 Y A) (h' : aux_sym_360 Y A') : A * A' = 0 := aux_lem_15939 ((show A * (Y * A') = _ by
  rw [h'.1, Matrix.mul_smul]).symm.trans (by rw [← Matrix.mul_assoc, h.2, Matrix.neg_mul, Matrix.smul_mul]))

theorem move (e : ξ + aux_sym_444 = y) (p : aux_sym_360 Y₀ aux_sym_444) (q : aux_sym_360 (-Y₀) ξ) (h : Y * (1 + y) = (1 + y) * Y₀) (u : IsUnit (1 - y * y)) :
    aux_sym_360 Y₀ A ↔ aux_sym_360 Y ((1 + ξ) * A * (1 - ξ)) := by
  have aux_sym_1323 : Y₀ * ξ = -(I • ξ) := by rw [← q.1, neg_mul, neg_neg]
  have aux_sym_1492 : ξ * Y₀ = I • ξ := neg_injective (by rw [← q.2, mul_neg])
  have aux_sym_5420 : y * Y₀ = -(Y₀ * y) := by rw [← e, add_mul, mul_add, aux_sym_1323, aux_sym_1492, p.1, p.2, neg_add, neg_neg]
  rw [show 1 - y * y = (1 + y) * (1 - y) by noncomm_ring] at u
  have u1 := isUnit_of_mul_isUnit_left u
  have aux_sym_8753 := isUnit_of_mul_isUnit_right u
  have h' : (1 - y) * Y = Y₀ * (1 - y) := u1.mul_right_cancel (by
    have : y * (y * Y₀) = Y₀ * y * y := by rw [aux_sym_5420, mul_neg, ← mul_assoc, aux_sym_5420, neg_mul, neg_neg]
    rw [mul_assoc, h]
    linear_combination (norm := noncomm_ring) -this)
  have a : ∀ A, aux_sym_360 Y₀ A ↔ aux_sym_360 Y ((1 + y) * A * (1 - y)) := fun A => and_congr
    (by rw [← mul_assoc, ← mul_assoc, h, ← smul_mul_assoc, aux_sym_8753.mul_left_inj, ← mul_smul_comm, mul_assoc, u1.mul_right_inj])
    (by rw [mul_assoc _ _ Y, h', ← mul_assoc, ← smul_mul_assoc, ← neg_mul, aux_sym_8753.mul_left_inj, ← mul_smul_comm, ← mul_neg,
      mul_assoc, u1.mul_right_inj])
  have b : ∀ A, aux_sym_360 Y₀ A → (1 + y) * A * (1 - y) = (1 + ξ) * A * (1 - ξ) := fun A v => by
    rw [← e, ← add_assoc, add_mul _ aux_sym_444, p.mul v, add_zero, mul_assoc, mul_assoc, ← sub_sub, mul_sub _ _ aux_sym_444, v.mul p, sub_zero]
  refine ⟨fun v => b A v ▸ (a A).1 v, fun v => ?_⟩
  obtain ⟨w, hw⟩ := u1.exists_right_inv
  obtain ⟨w', hw'⟩ := aux_sym_8753.exists_left_inv
  obtain ⟨A₁, e1⟩ : ∃ A₁, (1 + y) * A₁ * (1 - y) = (1 + ξ) * A * (1 - ξ) :=
    ⟨w * ((1 + ξ) * A * (1 - ξ) * w'), by rw [← mul_assoc _ w, hw, one_mul, mul_assoc _ w', hw', mul_one]⟩
  have v1 := (a A₁).2 (e1 ▸ v)
  have aux_sym_7635 : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -q.mul q
  rw [b A₁ v1, (IsUnit.of_mul_eq_one_right _ aux_sym_7635).mul_left_inj, (IsUnit.of_mul_eq_one _ aux_sym_7635).mul_right_inj] at e1
  exact e1 ▸ v1
end

theorem aux_sym_1751 (A B : AuxNs196 g ℝ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := ofRealHom)
abbrev aux_sym_8258 (L : MatrixSumStruct n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := ad L ℂ fun i => x i
variable (c : aux_sym_280 L J₀ g m)
theorem complex_eq_lem_320 (x : Fin n → ℝ) : toC (aux_sym_3178 ℝ c x) = aux_sym_3178 ℂ c fun i => x i := by
  ext p q; simp [toC, aux_eq_lem_11820, Matrix.sum_apply]
theorem aux_lem_17468 (x : Fin n → ℝ) (v : Fin n → ℂ) :
    toC (c.aux_sym_180 x) * aux_sym_3178 ℂ c v - aux_sym_3178 ℂ c v * toC (c.aux_sym_180 x) = (2 : ℂ) • aux_sym_3178 ℂ c (aux_sym_8258 L x *ᵥ v) := by
  have e : toC (c.aux_sym_180 x) = aux_sym_3178 ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + aux_sym_10856 ℂ c fun i => c.t i := by
    ext p q; simp [toC, aux_eq_lem_5116, aux_eq_lem_11820, sum_eq_lem_212, Matrix.sum_apply, mul_sum, mul_assoc]
  have := aux_eq_lem_2687 c ((2 : ℂ) • fun i => (x i : ℂ)) v (fun i => c.t i) 0
  rw [map_zero, add_zero, aux_eq_lem_15803, map_smul (aux_sym_5248 L ℂ), smul_mulVec, map_smul _ _ (_ *ᵥ _)] at this
  rw [e]
  exact this
variable {c}
theorem aux_eq_lem_10139 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : toC (aux_sym_822 τ) * toC (aux_sym_822 τ) = -1 := by
  rw [← aux_sym_1751, ((aux_sym_9078.aux_lem_18853 g).1 τ h).1]
  exact (map_neg ofRealHom.mapMatrix 1).trans (by rw [map_one])
theorem complex_iff_lem_24 {τ : aux_sym_3628 g} {x : Fin n → ℝ} (o : c.aux_sym_9773 τ x) (v : Fin n → ℂ) :
    aux_sym_360 (toC (aux_sym_822 τ)) (aux_sym_3178 ℂ c v) ↔ aux_sym_8258 L x *ᵥ v = I • v := by
  rw [aux_iff_lem_359 (aux_eq_lem_10139 o.1.1), o.2, aux_lem_17468, (smul_right_injective _ two_ne_zero).eq_iff, ← map_smul, (aux_injective_lem_357 c).eq_iff]

def aux_sym_2971 (L : MatrixSumStruct n) (ζ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ ζ + (2 : ℂ)⁻¹ • (ad L ℂ ζ * ad L ℂ ζ)
theorem complex_eq_lem_46 {ζ : Fin n → ℂ} (h : aux_sym_3178 ℂ c ζ * aux_sym_3178 ℂ c ζ = 0) (v : Fin n → ℂ) :
    aux_sym_3178 ℂ c (aux_sym_2971 L ζ *ᵥ v) = (1 + aux_sym_3178 ℂ c ζ) * aux_sym_3178 ℂ c v * (1 - aux_sym_3178 ℂ c ζ) := by
  rw [aux_sym_2971, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, map_add, map_add, map_smul, aux_eq_lem_9621 c ζ (_ *ᵥ _),
    aux_eq_lem_9621]
  generalize aux_sym_3178 ℂ c ζ = ξ at h
  generalize aux_sym_3178 ℂ c v = A
  rw [show ξ * (ξ * A - A * ξ) - (ξ * A - A * ξ) * ξ = (2 : ℂ) • -(ξ * A * ξ) by
    rw [two_smul]; linear_combination (norm := noncomm_ring) h * A + A * h, inv_smul_smul₀ two_ne_zero]
  noncomm_ring

variable (c) in
theorem split {s : aux_sym_3628 g} (hs : s ∈ slice c.aux_sym_260 c.τ₀) : s.IsSymm ∧ ∃ ζ aux_sym_444, aux_sym_3178 ℂ c ζ = aux_sym_6817 c.τ₀ s ∧
    aux_sym_6817 c.τ₀ s + aux_sym_444 = toC (auxDef_3694 c.τ₀ s) ∧ aux_sym_360 (toC (aux_sym_822 c.τ₀)) aux_sym_444 ∧ aux_sym_360 (-toC (aux_sym_822 c.τ₀)) (aux_sym_6817 c.τ₀ s) ∧
      aux_sym_8258 L J₀ *ᵥ ζ = -(I • ζ) := by
  have o := aux_lem_16505 c aux_sym_9078.aux_lem_18853
  obtain ⟨a1, -, -, a2⟩ := aux_sym_9078.aux_lem_2932 g _ c.mem
  obtain ⟨s1, s2⟩ := ((a2 _ ((aux_sym_9078.aux_lem_25793 g _).2.1 _ (aux_decl_282 aux_sym_9078.aux_lem_29848 o)).1).1 s).1 hs
  obtain ⟨η, -, e⟩ := (aux_sym_9331 aux_sym_9078.aux_lem_18853 o).le ⟨s2, (a1 s s1).2⟩
  have aux_sym_5420 : toC (aux_sym_822 c.τ₀) * toC (auxDef_3694 c.τ₀ s) + toC (auxDef_3694 c.τ₀ s) * toC (aux_sym_822 c.τ₀) = 0 := by
    rw [← aux_sym_1751, ← aux_sym_1751]
    exact ((map_add ofRealHom.mapMatrix _ _).symm.trans (congrArg _ (a1 s s1).2)).trans (map_zero _)
  have aux_sym_1323 : toC (aux_sym_822 c.τ₀) * aux_sym_6817 c.τ₀ s = -(I • aux_sym_6817 c.τ₀ s) := by
    rw [aux_sym_6817, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (aux_sym_4958.aux_eq_lem_1074 c.mem).2.1, Matrix.smul_mul, Matrix.smul_mul, neg_smul]
  have p1 : toC (aux_sym_822 c.τ₀) * (aux_sym_6817 c.τ₀ s).map (starRingEnd ℂ) = I • (aux_sym_6817 c.τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M : AuxNs196 g ℂ => M.map (starRingEnd ℂ)) aux_sym_1323
    simp only [Matrix.map_mul] at this
    exact (congrArg (· * _) (Matrix.ext fun _ _ => (conj_ofReal _).symm)).trans (this.trans (Matrix.ext fun _ _ => by simp))
  have e1 : aux_sym_6817 c.τ₀ s + (aux_sym_6817 c.τ₀ s).map (starRingEnd ℂ) = toC (auxDef_3694 c.τ₀ s) := Matrix.ext fun _ _ => add_conj _
  have b := aux_lem_17468 c J₀ fun i => η i
  rw [← complex_eq_lem_320, e, ← o.2, ← e1] at b
  have e2 := (complex_eq_lem_320 c η).symm.trans ((congrArg toC e).trans e1.symm)
  have io := aux_lem_17468 c J₀
  rw [← e1] at aux_sym_5420 ⊢
  rw [← o.2] at io
  generalize (aux_sym_6817 c.τ₀ s).map (starRingEnd ℂ) = aux_sym_444 at *
  generalize aux_sym_6817 c.τ₀ s = ξ at *
  generalize toC (aux_sym_822 c.τ₀) = Y at *
  have z : ξ * Y - I • ξ = -(aux_sym_444 * Y + I • aux_sym_444) := by
    rw [mul_add, add_mul, aux_sym_1323, p1] at aux_sym_5420
    exact eq_neg_of_add_eq_zero_left ((by abel : _ = _).trans aux_sym_5420)
  have z0 : ξ * Y - I • ξ = 0 := aux_lem_15939 ((show Y * (ξ * Y - I • ξ) = _ by
    rw [z, mul_neg, smul_neg, mul_add, ← mul_assoc, mul_smul_comm, p1, smul_mul_assoc, smul_add]).symm.trans (by
      rw [mul_sub, ← mul_assoc, mul_smul_comm, aux_sym_1323, neg_mul, smul_mul_assoc, smul_neg, smul_sub, neg_sub']))
  have aux_sym_1492 := sub_eq_zero.1 z0
  have p2 := eq_neg_of_add_eq_zero_left (neg_eq_zero.1 (z.symm.trans z0))
  have r : aux_sym_3178 ℂ c ((2 : ℂ)⁻¹ • (fun i => (η i : ℂ)) + (I / 4) • (2 : ℂ) • aux_sym_8258 L J₀ *ᵥ fun i => (η i : ℂ)) = ξ := by
    rw [map_add, map_smul, map_smul, map_smul, ← b, e2, mul_add, add_mul, aux_sym_1323, aux_sym_1492, p1, p2]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (2⁻¹ * (aux_sym_444 p q - ξ p q)) * I_mul_I
  refine ⟨s1, _, aux_sym_444, r, rfl, ⟨p1, p2⟩, ⟨by rw [neg_mul, aux_sym_1323, neg_neg], by rw [mul_neg, aux_sym_1492]⟩, aux_injective_lem_357 c
    (smul_right_injective _ (two_ne_zero (α := ℂ)) ?_)⟩
  beta_reduce
  rw [← io, map_neg, map_smul, r, aux_sym_1323, aux_sym_1492, two_smul, sub_eq_add_neg]

theorem aux_sym_7565 {τ : aux_sym_3628 g} {x : Fin n → ℝ} (o : c.aux_sym_9773 τ x) : co c.τ₀ τ ∈ slice c.aux_sym_260 c.τ₀ ∧ ∀ ζ, aux_sym_3178 ℂ c ζ = aux_sym_6817 c.τ₀ (co c.τ₀ τ) →
    aux_sym_2971 L ζ * aux_sym_2971 L (-ζ) = 1 ∧ ∀ v, aux_sym_8258 L J₀ *ᵥ v = I • v ↔ aux_sym_8258 L x *ᵥ aux_sym_2971 L ζ *ᵥ v = I • aux_sym_2971 L ζ *ᵥ v := by
  have aux_sym_543 := aux_lem_16505 c aux_sym_9078.aux_lem_18853
  obtain ⟨aux_sym_10648, e, -⟩ := (aux_sym_9078.aux_lem_25793 g _).2.1 _ (aux_decl_282 aux_sym_9078.aux_lem_29848 aux_sym_543)
  have hs := (aux_sym_9078.aux_lem_11274 g _ _ aux_sym_10648 τ o.1.1).1 (e ▸ o.1)
  obtain ⟨-, -, aux_sym_444, -, e1, p, q, -⟩ := split c hs
  obtain ⟨d1, d2⟩ := (aux_sym_9078.aux_lem_3374 g _ c.mem).1 τ o.1.1
  obtain ⟨a1, a2⟩ := (aux_sym_9078.aux_lem_2932 g _ c.mem).2.2.1 _ d1
  rw [d2] at a1
  replace a1 := congrArg ofRealHom.mapMatrix a1
  replace a2 := (isUnit_of_mul_isUnit_right a2.isUnit).map ofRealHom.mapMatrix
  rw [map_mul, map_mul, map_add, map_one] at a1
  rw [map_sub, map_one, map_mul] at a2
  refine ⟨hs, fun ζ r => ?_⟩
  have z := q.mul q
  rw [← r] at z
  refine ⟨aux_lem_10768 fun u v => congrArg _ (aux_injective_lem_357 c ?_), fun v => ?_⟩
  · rw [← mulVec_mulVec, complex_eq_lem_46 z, complex_eq_lem_46 (by rw [map_neg, neg_mul_neg, z]), map_neg, one_mulVec]
    generalize aux_sym_3178 ℂ c ζ = ξ at z
    have aux_sym_7635 : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -z
    rw [← sub_eq_add_neg, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, aux_sym_7635, one_mul, mul_assoc, aux_sym_7635, mul_one]
  · rw [← complex_iff_lem_24 aux_sym_543, ← complex_iff_lem_24 o, complex_eq_lem_46 z, r]
    exact move e1 p q a1 a2

end aux_sym_2281.AuxNs3645
