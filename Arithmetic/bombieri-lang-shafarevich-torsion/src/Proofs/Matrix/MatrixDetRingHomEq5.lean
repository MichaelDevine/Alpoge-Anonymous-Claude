import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.Sub
open Matrix
variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem comp {L L₁ : aux_sym_10109 Γ ι} {T a : Matrix ι ι ℤ} (hT : T ∈ Hom L₁ L ⊤) (ha : a ∈ Hom L L₁ ⊤) :
    T * a ∈ Hom L L ⊤ := by
  refine ⟨?_, fun s _ => ?_⟩
  · rw [aux_sym_1428, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hT.1, Matrix.mul_assoc]
  · rw [aux_sym_1428, Matrix.mul_assoc, ha.2 s trivial, ← Matrix.mul_assoc, hT.2 s trivial, Matrix.mul_assoc]

theorem aux_lem_290 {a a' : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : a' * a = δ • 1) : a * a' = δ • 1 := by
  rw [← Nat.cast_smul_eq_nsmul ℤ] at h ⊢
  have hd : a.det ≠ 0 := by
    intro h0
    have e := congrArg Matrix.det h
    rw [det_mul, h0, mul_zero, det_smul, det_one, mul_one] at e
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hδ.ne') e.symm
  have hX : (a * a' - (δ : ℤ) • 1) * a = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      sub_self]
  have h2 : a.det • (a * a' - (δ : ℤ) • 1) = 0 := by
    calc a.det • (a * a' - (δ : ℤ) • 1) = (a * a' - (δ : ℤ) • 1) * (a * a.adjugate) := by
          rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, hX, Matrix.zero_mul]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left hd)

theorem aux_sym_27 {n : ℕ+} (u : Matrix ι ι ℤ) (m : ι → ℤ) :
    aux_sym_364 (ZMod n) u *ᵥ (fun i => (m i : ZMod n)) = fun i => ((u *ᵥ m) i : ZMod n) := by
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom (ZMod n)) u m i).symm

end aux_sym_9716.P.Sub

open aux_sym_9716 aux_sym_9716.P.Sub Matrix in
theorem aux_sym_9716.P.aux_sym_60 (aux_sym_3751 : aux_sym_9716.zmodDef_197) : aux_sym_9716.auxDef_6731 := by
  intro Γ ι _ _ _ L X hX n H hH
  obtain ⟨L₁, T, hT, T', hT', h1, h2, h_step_47210⟩ := aux_sym_3751 Γ ι L n H hH
  obtain ⟨a, ha, δ, h_step_51956, hδ, a', aux_sym_9233⟩ := hX L₁ ⟨rfl, T, hT, n, n.pos, T', h1⟩ ⟨T', hT', n, n.pos, T, h2⟩
  haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have lift : ∀ (p : ι → ZMod n) i, ((((p i).val : ℤ)) : ZMod n) = p i := fun p i => by simp
  refine ⟨δ, T * a, comp hT ha, hδ, h_step_51956, fun p => ?_, fun p hp => ?_⟩
  · have e := (h_step_47210 ((T * a) *ᵥ fun i => ((p i).val : ℤ))).2 ⟨a *ᵥ fun i => ((p i).val : ℤ), (mulVec_mulVec _ _ _).symm⟩
    rw [← aux_sym_27] at e
    simpa only [lift] using e
  · obtain ⟨q0, aux_sym_2439⟩ := (h_step_47210 fun i => ((p i).val : ℤ)).1 (by simp only [lift]; exact hp)
    refine ⟨fun i => ((a' *ᵥ q0) i : ZMod n), ?_⟩
    have e : (T * a) *ᵥ (a' *ᵥ q0) = δ • fun i => ((p i).val : ℤ) := by
      rw [mulVec_mulVec, Matrix.mul_assoc, aux_lem_290 hδ aux_sym_9233, aux_sym_2439, Matrix.mul_smul, Matrix.mul_one, smul_mulVec]
    rw [aux_sym_27, e]
    funext i
    simp [lift]
