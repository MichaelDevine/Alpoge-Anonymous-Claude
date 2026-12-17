import Proofs.MvPolynomial.MvpolyMatrixTrace11
import Proofs.Matrix.MatrixTraceSubmodule14
import Proofs.Matrix.MatrixComplexFilterDefs3

set_option autoImplicit false
noncomputable section
namespace AuxNs893.aux_sym_7646
open Matrix Complex MvPolynomial Filter Topology
open aux_sym_9078 aux_sym_2832 aux_sym_9078.aux_sym_7320.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def AuxNs5577 {m n : Type} (A : Matrix m n ℝ) : Prop := ∃ B : Matrix m n ℤ, B.map (Int.cast : ℤ → ℝ) = A
section
variable {m n o : Type} {A B : Matrix m n ℝ}
theorem AuxNs5577.add (h : AuxNs5577 A) (h' : AuxNs5577 B) : AuxNs5577 (A + B) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a + b, by rw [← e, ← e']; ext; simp⟩
theorem AuxNs5577.smul (h : AuxNs5577 A) (k : ℤ) : AuxNs5577 ((k : ℝ) • A) := let ⟨a, e⟩ := h; ⟨k • a, by rw [← e]; ext; simp⟩
theorem AuxNs5577.mul [Fintype n] {C : Matrix n o ℝ} (h : AuxNs5577 A) (h' : AuxNs5577 C) : AuxNs5577 (A * C) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a * b, by rw [← e, ← e']; exact Matrix.map_mul (f := Int.castRingHom ℝ)⟩
theorem AuxNs5577.aux_sym_79 (h : AuxNs5577 A) : AuxNs5577 Aᵀ := let ⟨a, e⟩ := h; ⟨aᵀ, e ▸ rfl⟩
theorem AuxNs5577.aux_sym_39 {ι : Type} [Fintype ι] (k : ι → ℤ) (C : ι → Matrix m n ℤ) :
    AuxNs5577 (∑ i, (k i : ℝ) • (C i).map (Int.cast : ℤ → ℝ)) := ⟨∑ i, k i • C i, by ext; simp [Matrix.sum_apply]⟩
theorem AuxNs5577.aux_sym_6869 {a b : aux_sym_8656 g r ℝ} (h : AuxNs5577 a) (h' : AuxNs5577 b) : AuxNs5577 (aux_sym_6869 a b) := by
  have j : AuxNs5577 (J (Fin g) ℝ) := ⟨_, Matrix.map_J _ (Int.castRingHom ℝ)⟩
  simpa [aux_sym_2832.aux_sym_6869, sub_eq_add_neg] using ((h'.aux_sym_79.mul j).mul h).add (((h.aux_sym_79.mul j).mul h').smul (-1))
end

def AuxNs2037 (q Y : ℕ) (T : aux_sym_3628 (g + r)) : Prop := T ∈ aux_sym_10858 g r ∧ (∃ t : AuxNs196 g ℤ, aux_sym_2941 t ∧ aux_sym_7320.AuxNs2409 ⊤ t (aux_sym_358 T) ∧
  |(t * t).trace| ≤ Y) ∧ AuxNs5577 ((q : ℝ) • aux_sym_4028 T) ∧ ∃ s, aux_sym_9323 T = aux_sym_267 s ∧ AuxNs5577 ((q : ℝ) • s)

theorem aux_eq_lem_9488 {N : ℕ} {z : ℂ} (n : ℤ) (h : N * z = n) : ex z ^ N = 1 := by
  rw [ex, ← exp_nat_mul, mul_left_comm, h, mul_comm, exp_int_mul_two_pi_mul_I]

theorem aux_eq_lem_7025 (τ : aux_sym_3628 g) : aux_sym_2832.auxDef_4665 τ = aux_sym_7320.auxDef_4665 τ := funext fun y => by unfold aux_sym_2832.auxDef_4665 aux_sym_7320.auxDef_4665; rfl

variable (f : aux_sym_7320.Frame)
include f

theorem AuxNs2037.aux_sym_47 (aux_sym_1247 : auxDef_12460) (aux_sym_2187 : auxDef_13014) {q Y : ℕ} {T : aux_sym_3628 (g + r)} (h : AuxNs2037 q Y T) {γ : aux_sym_5458 (g + r)} (i : AuxNs3229 γ) :
    AuxNs2037 (2 * q) Y (aux_sym_47 γ.1 T) := by
  obtain ⟨hT, ⟨t, t1, t2, aux_sym_9222⟩, aux_sym_6589, s, s1, s2⟩ := h
  obtain ⟨-, γ₀, b, c, -, e⟩ := (aux_sym_1247 g r).2.2.1 γ i
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_lem_22877 f aux_sym_2187 (aux_lem_3149 aux_sym_1247 i e) e hT
  have aux_sym_10669 : AuxNs5577 (aux_sym_4062 (b.map Int.cast)) := ⟨b, by ext; simp [aux_sym_4062]⟩
  have aux_sym_529 := (show AuxNs5577 (matrixDef_73 γ₀.1) from ⟨_, rfl⟩).mul aux_sym_6589
  refine ⟨a1, ⟨γ₀.1 * t * γ₀⁻¹.1, aux_iff_lem_121.1 (by rw [aux_eq_lem_13430, aux_eq_lem_13430]; exact aux_lem_25237 γ₀ (aux_iff_lem_121.2 t1)),
    a2 ▸ aux_lem_10769 f.hL2 (γ := γ₀) (h_step_24355 := ⊤) (fun _ => Iff.rfl) hT.2 t2, ?_⟩, ?_,
    s + (aux_sym_4062 ((2 : ℚ)⁻¹ • c.map Int.cast) + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (b.map Int.cast)) (matrixDef_73 γ₀.1 * aux_sym_4028 T)),
    aux_sym_6438.trans (by rw [s1]; exact (Matrix.map_add _ ofReal_add _ _).symm), ?_⟩
  · rwa [mul_assoc, ← mul_assoc γ₀⁻¹.1, ← mul_assoc γ₀⁻¹.1, aux_lem_84, one_mul, ← mul_assoc, trace_mul_comm,
      ← mul_assoc, ← mul_assoc, aux_lem_84, one_mul]
  · convert (aux_sym_529.add (aux_sym_10669.smul q)).smul 2 using 1
    rw [a3, Matrix.mul_smul]
    push_cast
    module
  · convert (s2.smul 2).add (((show AuxNs5577 _ from ⟨c, rfl⟩).smul q).add (aux_sym_10669.aux_sym_6869 aux_sym_529)) using 1
    generalize aux_sym_4062 (b.map Int.cast) = y
    ext
    simp [aux_sym_4062, aux_sym_6869]
    ring

theorem AuxNs2037.aux_decl_340 (aux_sym_8407 : aux_sym_10729) {M q R : ℕ} (G : aux_sym_3620.aux_sym_8606 g (M * q) R) (H : aux_sym_3620.AuxNs4246 g (M * q) R) {T : aux_sym_3628 (g + r)}
    (h : AuxNs2037 q R T) : ∃ (k : aux_sym_7320.AuxStruct297) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ aux_sym_3620.E 9 R) ∧ s ≠ 0 ∧
      ∀ i, s * aux_sym_2832.co M T i ∈ k ∧ IsIntegral ℤ (s * aux_sym_2832.co M T i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * aux_sym_2832.co M T i)‖ ≤ Real.exp (aux_sym_3620.E 17 R) := by
  obtain ⟨hT, ⟨t, t1, t2, aux_sym_9222⟩, ⟨v, aux_sym_6589⟩, S, s1, S', s2⟩ := h
  obtain ⟨k, aux_sym_7635, aux_sym_4725, -, s, s0, hs⟩ := finrank_le_of_trace_lem_2 f G H hT.2 t1 t2 aux_sym_9222
  refine ⟨k, s, ⟨aux_sym_7635.2.1, aux_sym_4725⟩, s0, fun i => ?_⟩
  have hM := G.aux_sym_5190.1
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').1
  have q0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').2
  have d1 := aux_sym_7320.aux_sym_10276.fld_1702 f.aux_sym_9303 f.aux_sym_6730 (aux_sym_7320.aux_sym_10276.hD1 f.aux_sym_9303)
  obtain ⟨m, hm⟩ : ∃ m : Fin r → ℤ, ∀ j, aux_sym_2832.aux_sym_317 i.1 j = m j :=
    ⟨fun j => i.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, fun j => by cases i.1 <;> simp [aux_sym_2832.aux_sym_317]⟩
  obtain ⟨c, ζ, aux_sym_7014, aux_sym_619⟩ := shift d1 hM hT.2 fun a => (i.2 a : ℕ) * q + M * (v *ᵥ m) a
  have e1 : (aux_sym_4028 T *ᵥ fun j => (aux_sym_2832.aux_sym_317 i.1 j : ℝ)) = fun a => ((v *ᵥ m) a : ℝ) / q := funext fun a => by
    have : ∀ j, (v a j : ℝ) = q * aux_sym_4028 T a j := fun j => congrFun (congrFun aux_sym_6589 a) j
    rw [eq_div_iff q0]
    simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.sum_mul, Rat.cast_intCast]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : aux_sym_2832.auxDef_4665 (aux_sym_358 T) ((fun a => ((i.2 a : ℕ) : ℝ) / M) + fun a => ((v *ᵥ m) a : ℝ) / q) =
      ζ * aux_sym_9136 (M * q) (aux_sym_358 T) c := by
    refine Eq.trans ?_ ((((d1 g).2 _ hT.2).2 _).trans aux_sym_619)
    rw [aux_eq_lem_7025]
    refine congrArg (aux_sym_7320.auxDef_4665 (aux_sym_358 T)) (funext fun a => ?_)
    rw [Pi.add_apply]
    generalize (v *ᵥ m) a = y
    push_cast
    field_simp
  obtain ⟨ξ, x1, aux_sym_9368⟩ : ∃ ξ : ℂ, ξ ^ (8 * (M * q) ^ 2) = 1 ∧ aux_sym_2832.co M T i = ξ * aux_sym_9136 (M * q) (aux_sym_358 T) c := by
    rw [(((aux_sym_8407 g r).1 T hT).2.2.2 M i).1, e1, aux_sym_347, aux_sym_2832.aux_sym_117, e2]
    refine ⟨_, ?_, (mul_right_comm _ _ _).trans (mul_assoc _ _ _).symm⟩
    rw [mul_pow, mul_pow, aux_sym_7014, aux_eq_lem_9488 (-(4 * (M * q) * ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ v *ᵥ m))),
      aux_eq_lem_9488 (4 * M ^ 2 * q * (m ⬝ᵥ S' *ᵥ m)), one_mul, one_mul]
    · have : ∀ a b, (S' a b : ℂ) = q * aux_sym_9323 T a b := fun a b => by
        have h : (S' a b : ℝ) = q * S a b := congrFun (congrFun s2 a) b
        rw [s1]
        exact (show (S' a b : ℂ) = q * (S a b : ℝ) by exact_mod_cast h)
      have aux_sym_7858 : ((m ⬝ᵥ S' *ᵥ m : ℤ) : ℂ) = q * ((fun j => (aux_sym_2832.aux_sym_317 i.1 j : ℂ)) ⬝ᵥ aux_sym_9323 T *ᵥ fun j => (aux_sym_2832.aux_sym_317 i.1 j : ℂ)) := by
        simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.mul_sum, Rat.cast_intCast]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [Int.cast_mul, aux_sym_7858]
      push_cast
      ring
    · generalize v *ᵥ m = y
      rw [show ((fun a => ((i.2 a : ℕ) : ℝ) / M) ⬝ᵥ J (Fin g) ℝ *ᵥ fun a => (y a : ℝ) / q) =
        ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y : ℤ) / (M * q) by
        rw [← Matrix.map_J _ (Int.castRingHom ℝ)]
        simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp; ring]
      have aux_sym_1090 : (M : ℂ) ≠ 0 := by exact_mod_cast M0
      have aux_sym_1323 : (q : ℂ) ≠ 0 := by exact_mod_cast q0
      generalize ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y) = Z
      push_cast
      field_simp
      try ring
  have p : 0 < 8 * (M * q) ^ 2 := by positivity
  rw [aux_sym_9368, mul_left_comm]
  refine ⟨mul_mem (aux_sym_7320.aux_lem_14276 hM aux_sym_7635.2.2.1 x1) (hs c).1, (IsIntegral.of_pow p (x1 ▸ isIntegral_one)).mul (hs c).2.1,
    fun σ => ?_⟩
  rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (show σ ξ ^ _ = 1 by rw [← map_pow, x1, map_one]) p.ne', one_mul]
  exact (hs c).2.2 σ

theorem complex_lem_94 (l : aux_sym_3875) {𝔩 h_step_24355 : Lie (g + r)} {b : aux_sym_8656 g r ℚ} {c : AuxNs4330 r ℚ} (hc : c.IsSymm) (aux_sym_4629 : aux_sym_8668 (aux_sym_175 1 b c) h_step_24355 𝔩)
    (w : aux_sym_237 g r ∈ h_step_24355) {T₀} (h : aux_sym_2832.aux_sym_7570 𝔩 T₀) : (∀ S ∈ aux_decl_287 h_step_24355, S.IsSymm) ∧ (∀ T, aux_sym_2832.aux_sym_7570 𝔩 T → ∃ τ v s, s.IsSymm ∧
      (aux_sym_9078.aux_sym_7570 (aux_decl_421 h_step_24355) τ ∧ v ∈ aux_sym_9204 ℝ (aux_decl_233 h_step_24355) ∧ s ∈ aux_sym_9204 ℂ (aux_decl_287 h_step_24355)) ∧
      T = aux_sym_283 τ (v + aux_sym_4062 b) (s + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) v))) ∧ ∀ τ v s, s.IsSymm →
      aux_sym_9078.aux_sym_7570 (aux_decl_421 h_step_24355) τ ∧ v ∈ aux_sym_9204 ℝ (aux_decl_233 h_step_24355) ∧ s ∈ aux_sym_9204 ℂ (aux_decl_287 h_step_24355) →
      aux_sym_2832.aux_sym_7570 𝔩 (aux_sym_283 τ (v + aux_sym_4062 b) (s + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) v))) := by
  have aux_sym_9366 : aux_decl_405 (aux_sym_175 1 b c) := (((l.fld_164 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have u := SymplecticGroup.symplectic_det aux_sym_9366.1
  have e : ∀ τ ∈ aux_sym_5808 g, ∀ v s, s.IsSymm → complexDef_601 (aux_sym_175 1 b c) (aux_sym_283 τ v s) =
      aux_sym_283 τ (v + aux_sym_4062 b) (s + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) v)) := fun τ h v s hs => by
    rw [((l.fld_558 g r).2.1 τ h v s hs).2.2.2.2 1 (one_mem _) b c hc, ((f.hL2 g).2.2.1 τ).1,
      show toR (1 : AuxNs196 g ℚ) = 1 from Matrix.map_one _ (by simp) (by simp), Matrix.one_mul]
  generalize aux_sym_175 1 b c = α at *
  have pq' := (l.fld_664 g r α aux_sym_9366).1
  have k := fun T (h : aux_sym_2832.aux_sym_7570 𝔩 T) => (((l.fld_664 g r _ pq').2.2.2 𝔩 h_step_24355 fun A => by
    rw [aux_sym_4629, nonsing_inv_nonsing_inv _ u, ← mul_assoc, mul_nonsing_inv_cancel_left _ _ u,
      mul_nonsing_inv_cancel_right _ _ u]).2.2 T h.1).2.1 h
  obtain ⟨aux_sym_9805, -, eq, -⟩ := (l.fld_2166 g r _ h.1).2.2.1 h_step_24355 (k _ h).2.1 (h_step_24355.le_normalizer w)
  have aux_sym_5555 := fun T (h : T ∈ aux_sym_10858 g r) => ((l.fld_2166 g r T h).2.1 _ _ _ aux_sym_9805).1
  simp only [← eq w] at aux_sym_5555
  refine ⟨aux_sym_9805.2.1, fun T hT => ?_, fun τ v s hs a => ?_⟩
  · have m := (k T hT).1
    obtain ⟨a1, a2, -⟩ := (l.fld_558 g r).1 _ m
    refine ⟨_, _, _, a2, (aux_sym_5555 _ m).1 (k T hT), ?_⟩
    rw [← e (aux_sym_358 (complexDef_601 α⁻¹ T)) m.2 _ _ a2, a1,
      ← ((l.aux_sym_8447 g r T hT.1).2.2.2 _ pq').2.2 α aux_sym_9366, mul_nonsing_inv _ u, ((f.hL2 _).2.2.1 T).1]
  · obtain ⟨m, a1, a2, a3, -⟩ := (l.fld_558 g r).2.1 τ a.1.1 v s hs
    exact e τ a.1.1 v s hs ▸ (((l.fld_664 g r α aux_sym_9366).2.2.2 _ _ aux_sym_4629).2.2 _ m).2.1 ((aux_sym_5555 _ m).2 (by rwa [a1, a2, a3]))

end AuxNs893.aux_sym_7646
