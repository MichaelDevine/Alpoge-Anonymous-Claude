import Proofs.Convex.ConvexDerivationMvpoly
import Proofs.Matrix.MatrixRingHomSubgroup5
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixComplexFilter16

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_7188.aux_sym_9152
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902
open W (aux_sym_816)
variable {D D' : AuxStruct54} {l m n : ℕ}

def c (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
theorem aux_lem_11858 (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) : c (A * B) = c A * c B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_lem_10668 (A B : Matrix (Fin m) (Fin n) ℤ) : c (A + B) = c A + c B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem aux_lem_27638 (A B : Matrix (Fin m) (Fin n) ℤ) : c (A - B) = c A - c B := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem aux_sym_5559 (k : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) : c (k • A) = (k : ℚ) • c A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem aux_eq_lem_10203 : c (1 : aux_sym_5046 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_lem_24915 {N : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} (h : aux_sym_2711 N A B) : ∃ R, A = B + (N : ℤ) • R := by
  choose R hR using h
  exact ⟨of R, sub_eq_iff_eq_add'.1 (Matrix.ext hR)⟩
theorem aux_iff_lem_417 {N : ℕ} {A B : aux_sym_5046 n ℤ} : aux_sym_2711 N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem aux_eq_lem_8987 (α : Matrix (Fin l) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) (y : aux_sym_3583 n ℝ) : aux_sym_816 (α * β) y = aux_sym_816 α (aux_sym_816 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem aux_eq_lem_5061 (y : aux_sym_3583 n ℝ) : aux_sym_816 (1 : aux_sym_5046 n ℚ) y = y := (congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y)
theorem aux_eq_lem_13607 {M : ℕ} (d : 3 ∣ M) {A : aux_sym_5046 D.n ℤ} (g : aux_sym_2711 M A 1) (h : D.Hom D (c A)) : ∃ γ ∈ D.aux_sym_5807 M, ∀ y, aux_sym_47 γ y = aux_sym_816 (c A) y := by
  have e : aux_sym_4062 (c A) = A.map (Int.cast : ℤ → ℝ) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have d0 : A.det ≠ 0 := fun z => by
    have := congrArg det (aux_iff_lem_417.1 (aux_sym_9260 d g))
    rw [← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact zero_ne_one this
  have r : aux_sym_10665.aux_sym_4497 D (A.map (Int.cast : ℤ → ℝ)) := ⟨⟨((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 d0)).isUnit, e ▸ aux_eq_lem_6556 h⟩,
    e ▸ (h.2 : ∀ y ∈ D.X, aux_sym_4062 (c A) *ᵥ y ∈ D.X)⟩
  have k := congrArg det (aux_sym_10576.aux_sym_9261 r.1.2 (mul_nonsing_inv _ r.1.1))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_7 D.mem)] at k
  have u : IsUnit A.det := IsUnit.of_mul_eq_one A.det (Int.cast_injective (α := ℝ) (by
    rw [Int.cast_mul, Int.cast_det, Int.cast_one]; exact k))
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨A, A⁻¹, mul_nonsing_inv _ u, nonsing_inv_mul _ u⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm
    (Set.image_subset_iff.2 r.2) fun x hx => ⟨_, (aux_sym_10665.P.aux_lem_2217 r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (mul_nonsing_inv _ r.1.1)).trans (one_mulVec x))⟩⟩, g⟩, fun y => (congrArg (· *ᵥ y) e).symm⟩
  rw [map_mul, map_mul, ← aux_sym_10665.Y.aux_eq_lem_15097, ← aux_sym_10665.Y.aux_eq_lem_15097]
  exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))

variable (D D') in
structure aux_sym_10649 (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (α' : Matrix (Fin D.n) (Fin D'.n) ℚ) (q : ℕ) : Prop where
  hom : D.Hom D' α ∧ D'.Hom D α'
  inv : α * α' = 1 ∧ α' * α = 1
  den : ∃ (a a' : ℕ), ∃ A A', c A = (a : ℚ) • α ∧ c A' = (a' : ℚ) • α' ∧ q = a * a'
variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ} {q : ℕ}
theorem aux_sym_10649.symm (h : aux_sym_10649 D D' α α' q) : aux_sym_10649 D' D α' α q :=
  ⟨h.hom.symm, h.inv.symm, let ⟨a, a', A, A', e, e', f⟩ := h.den; ⟨a', a, A', A, e', e, f.trans (mul_comm _ _)⟩⟩
theorem det_exists_lem_2 (h : D.AuxNs199 D' α) {N : ℕ} (d : ∀ i k, (α i k).den ∣ N) : ∃ α', aux_sym_10649 D D' α α' (N ^ 2 * (aux_sym_9261 D.L ℤ).det.natAbs) := by
  have sj := (matrix_subset_lem h).2
  obtain ⟨n, L, y₀, p⟩ := D
  obtain ⟨n', L', h_step_55628, p'⟩ := D'
  obtain ⟨rk, rfl : n = n', h⟩ := h
  change aux_sym_5046 n ℚ at α
  have u : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (rk.symm.trans (rank_eq_finrank_span_cols _)))))
  have i := mul_nonsing_inv α u
  have i' := nonsing_inv_mul α u
  have a : ∀ x, ad L' ℚ (α *ᵥ x) = α * ad L ℚ x * α⁻¹ := fun x => by
    rw [show α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α from h.1 x, mul_assoc, i, mul_one]
  have k : αᵀ * (aux_sym_9261 L' ℚ * α) = aux_sym_9261 L ℚ := aux_lem_10768 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, a, a, mul_assoc α, mul_assoc α,
      trace_mul_comm]
    simp only [mul_assoc, i', mul_one]
    rw [← mul_assoc α⁻¹, i', one_mul]
  choose A hA using fun i k => show ∃ z : ℤ, (z : ℚ) = N * α i k from let ⟨t, e⟩ := d i k
    ⟨(α i k).num * t, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩
  have eA : c (of A) = (N : ℚ) • α := Matrix.ext hA
  obtain ⟨s, hs⟩ : (aux_sym_9261 L ℤ).det ∣ (aux_sym_9261 L ℤ).det.natAbs := Int.dvd_natAbs.2 dvd_rfl
  refine ⟨α⁻¹, ⟨h, fun x => ?_, fun x hx => ?_⟩, ⟨i, i'⟩, N, N * (aux_sym_9261 L ℤ).det.natAbs, _, s • ((aux_sym_9261 L ℤ).adjugate * ((of A)ᵀ * aux_sym_9261 L' ℤ)),
    eA, ?_, by rw [sq, mul_assoc]⟩
  · have := a (α⁻¹ *ᵥ x)
    rw [mulVec_mulVec, i, one_mulVec] at this
    show α⁻¹ * ad L' ℚ x = ad L ℚ (α⁻¹ *ᵥ x) * α⁻¹
    rw [this, ← mul_assoc, ← mul_assoc, i', one_mul]
  · obtain ⟨y, hy, rfl⟩ := sj hx
    exact Set.mem_of_eq_of_mem ((aux_eq_lem_8987 α⁻¹ α y).symm.trans (by rw [i', aux_eq_lem_5061])) hy
  have aux_sym_5336 : αᵀ * c (aux_sym_9261 L' ℤ) = c (aux_sym_9261 L ℤ) * α⁻¹ := by
    rw [show c (aux_sym_9261 L ℤ) = αᵀ * (c (aux_sym_9261 L' ℤ) * α) from k.symm, mul_assoc, mul_assoc, i, mul_one]
  show c (s • ((aux_sym_9261 L ℤ).adjugate * ((of A)ᵀ * aux_sym_9261 L' ℤ))) = ((N * (aux_sym_9261 L ℤ).det.natAbs : ℕ) : ℚ) • α⁻¹
  rw [aux_sym_5559, aux_lem_11858, aux_lem_11858, show c (of A)ᵀ = (N : ℚ) • αᵀ from congrArg transpose eA, smul_mul_assoc, aux_sym_5336, mul_smul_comm, ← mul_assoc, ← aux_lem_11858,
    adjugate_mul, aux_sym_5559, aux_eq_lem_10203, smul_mul_assoc, one_mul, Nat.cast_mul, ← Int.cast_natCast (aux_sym_9261 L ℤ).det.natAbs, hs, Int.cast_mul]
  module

theorem move (fn : auxDef_5492) (b : aux_sym_10649 D D' α α' q) {C : D.AuxNs171} (C' : D'.AuxNs171) {M L : ℕ} (p : 0 < M) (d : 3 ∣ M) (h_step_43083 : 0 < L) (aux_sym_3308 : q * M ∣ L)
    {σ : ℂ ≃+* ℂ} (z : σ (C'.ζ M) = C'.ζ M) {y y' u} (m : C.AuxNs1714 σ y y' u) (g : aux_sym_2711 L (u L) 1) :
    aux_sym_9078.F.AuxNs39 D'.X (C'.θ M) σ (aux_sym_816 α y) (aux_sym_816 α y') := by
  have w := C.wf _ _ _ _ m
  obtain ⟨x, v, m', g'⟩ := (C'.ex M σ p d z).1 _ (b.hom.1.2 y w.1)
  obtain ⟨β, J, ⟨t, A, B, t0, hA, hB, l⟩, rfl⟩ := fn D D' C C' σ α y y' x u v b.hom.1 m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have aux_sym_3759 := Nat.mul_pos t0 h_step_43083
  have c1 : aux_sym_2711 L (u' (t * L)) 1 := by
    have := aux_sym_6724 (aux_sym_6933 (A := u' (t * L))) (aux_lem_30736 (aux_lem_4726 (w.2.2.2.1 _ _ aux_sym_3759 (dvd_mul_left L t))) g)
    rw [mul_one] at this
    exact aux_lem_30736 (aux_lem_4726 this) (aux_sym_9260 (dvd_mul_left _ _) (e _ aux_sym_3759))
  obtain ⟨T, e1⟩ := aux_lem_24915 c1
  have e2 := aux_lem_30736 (aux_lem_4726 ((C'.wf _ _ _ _ m').2.2.2.1 M _ aux_sym_3759 (((dvd_mul_left M q).trans aux_sym_3308).mul_left t))) g'
  obtain ⟨R', aux_sym_7858⟩ := aux_lem_24915 (aux_lem_21845 (e _ aux_sym_3759))
  obtain ⟨R, aux_sym_755⟩ := aux_lem_24915 (l _ aux_sym_3759)
  generalize v (t * L) = V at e2 aux_sym_755
  have aux_sym_6595 : V * A * u' (t * L) - ((t * L : ℕ) : ℤ) • (R * u' (t * L) + B * R') = B := by
    rw [aux_sym_755, Matrix.add_mul, Matrix.mul_assoc B, aux_sym_7858, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  generalize R * u' (t * L) + B * R' = Y at aux_sym_6595
  have aux_sym_8197 : c V * α * c (u' (t * L)) - (L : ℚ) • c Y = β := smul_right_injective _ (Nat.cast_ne_zero.2 t0.ne' : (t : ℚ) ≠ 0) (by
    have := congrArg c aux_sym_6595
    rw [aux_lem_27638, aux_lem_11858, aux_lem_11858, aux_sym_5559, show c A = _ from hA, show c B = _ from hB, Matrix.mul_smul, Matrix.smul_mul, Int.cast_natCast,
      Nat.cast_mul, mul_smul, ← smul_sub] at this
    exact this)
  obtain ⟨a, a', A₀, A₁, aux_sym_1305, f1, rfl⟩ := b.den
  obtain ⟨k, hk⟩ := aux_sym_3308
  have h_step_33036 : c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁))) = β * α' := by
    rw [← aux_sym_8197, e1]
    simp only [aux_lem_10668, aux_lem_27638, aux_sym_5559, aux_lem_11858, aux_eq_lem_10203, aux_sym_1305, f1, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, b.inv.1, hk]
    push_cast
    module
  obtain ⟨γ, g1, g2⟩ := aux_eq_lem_13607 d (aux_lem_30736 (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl) e2) (by
    rw [h_step_33036]
    exact ⟨fun x => by rw [Matrix.mul_assoc, b.hom.2.1, ← Matrix.mul_assoc, J.1, Matrix.mul_assoc, mulVec_mulVec], fun x hx =>
      Set.mem_of_eq_of_mem (aux_eq_lem_8987 β α' x) (J.2 _ (b.hom.2.2 x hx))⟩ :
        D'.Hom D' (c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁)))))
  have h1 := b.hom.1.2 y' w.2.1
  obtain ⟨h0, h2, s, s0, hs⟩ := (C'.ex M σ p d z).2 _ _ _ m' g'
  obtain ⟨s', s1, hs'⟩ := ((C'.base M p d).1.sep _ h1 _ h2).2 ⟨γ, g1, ((g2 (aux_sym_816 α y')).trans (by
    rw [h_step_33036, ← aux_eq_lem_8987, Matrix.mul_assoc, b.inv.2, Matrix.mul_one]; rfl)).symm⟩
  exact ⟨h0, h1, s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul]; exact (eq_inv_smul_iff₀ s1).2 (hs'.symm.trans hs)⟩

end aux_sym_6671.aux_sym_7188.aux_sym_9152
