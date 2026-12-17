import Proofs.Matrix.MatrixDetSubmoduleEq54
import Proofs.PowerSeries.PowerSeriesLaurentMatrix2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix
open aux_sym_7836 (AuxNs4060)
variable {n l p N M : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : aux_sym_5046 n A} {Z : aux_sym_3583 n A} {φ : A →+* A}

theorem of_ideal_prime_lem_8 {Q : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop}
    (h : ∀ p n l (H : AuxNs4060 n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → AuxStruct77 H μ A) → Q p H μ Λ c) : auxDef_4276 Q :=
  fun n l H s => (aux_decl_173 s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
theorem aux_sym_211 (h : AuxNs4262 p A) : (p : A) ∈ Ideal.jacobson ⊥ :=
  have := h.2
  IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem aux_eq_lem_6453 (M : aux_sym_5046 n A) (N : ℕ) : (M.map (φ ^ N : A →+* A)).map φ = M.map (φ ^ (N + 1) : A →+* A) := by
  rw [pow_succ']; rfl
theorem ring_hom_eq_lem_82 (h : AuxNs4985 φ G G' c) (N : ℕ) : aux_decl_495 φ G' N * c = c.map (φ ^ N : A →+* A) * aux_decl_495 φ G N := by
  induction N with
  | zero => exact (one_mul c).trans (mul_one c).symm
  | succ N ih => rw [aux_decl_495, aux_decl_495, mul_assoc, h, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, aux_eq_lem_6453, mul_assoc]
theorem ring_hom_eq_lem_66 (N : ℕ) : aux_decl_495 φ G (N + 1) = G.map (φ ^ N : A →+* A) * aux_decl_495 φ G N := by
  induction N with
  | zero => exact ((congrArg (· * G) (Matrix.map_one _ (map_zero φ) (map_one φ))).trans (one_mul G)).trans (mul_one G).symm
  | succ N ih => rw [← aux_eq_lem_6453]; exact (congrArg (·.map φ * G) ih).trans ((congrArg (· * G) Matrix.map_mul).trans (mul_assoc _ _ _))
theorem aux_sym_828 {G'' c' : aux_sym_5046 n A} (a : AuxNs4985 φ G G' c) (b : AuxNs4985 φ G' G'' c') : AuxNs4985 φ G G'' (c' * c) := by
  rw [AuxNs4985, ← mul_assoc, b, mul_assoc, a, Matrix.map_mul, mul_assoc]
theorem aux_sym_7539 (a : AuxNs4985 φ G G' c) (u : IsUnit c.det) : AuxNs4985 φ G' G c⁻¹ := by
  rw [AuxNs4985, ← mul_nonsing_inv_cancel_right c G' u, a, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem aux_decl_902 {ψ : B →+* B} (a : AuxNs4985 φ G G' c) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : AuxNs4985 ψ (G.map τ) (G'.map τ) (c.map τ) := by
  rw [AuxNs4985, ← Matrix.map_mul, a, Matrix.map_mul]
  exact congrArg (· * _) (Matrix.ext fun i j => (DFunLike.congr_fun e _).symm)
theorem of_ring_hom_lem_53 (a : aux_sym_1456 p H μ Λ G) (τ : A →+* B) : aux_sym_1456 p H μ Λ (G.map τ) :=
  let ⟨_, a, e⟩ := a; ⟨_, of_ring_hom_lem_48 a τ, by rw [e, Matrix.map_mul, eq_of_ring_hom_lem_222]⟩
theorem aux_lem_9223 (a : aux_sym_10408 p H Λ N Γ) (b : aux_sym_10408 p H Λ M Γ') : aux_sym_10408 p H Λ (N + M) (Γ * Γ') := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  obtain ⟨aux_sym_8407, ⟨v, aux_sym_6691⟩, aux_sym_5404⟩ := b
  refine ⟨fun x => ?_, ⟨v * u, ?_⟩, aux_sym_5458.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a3 aux_sym_5404 fun _ s _ t => Λ.add_mem s t⟩
  · rw [pow_add, mul_smul, mul_assoc, ← mul_smul_comm, aux_sym_8407, ← mul_assoc, ← smul_mul_assoc, a1, mulVec_mulVec, mul_assoc]
  · rw [mul_assoc, ← mul_assoc Γ', aux_sym_6691, smul_mul_assoc, one_mul, mul_smul_comm, a2, smul_smul, ← pow_add, mul_add, add_comm]
theorem of_ring_hom_lem_14 (a : aux_sym_10408 p H Λ N Γ) (τ : A →+* B) : aux_sym_10408 p H Λ N (Γ.map τ) := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  refine ⟨fun x => by simpa using aux_eq_lem_801 τ a1 x, ⟨u.map τ, ?_⟩, aux_sym_5458.map (H := H) (S := Λ) a3 τ⟩
  rw [← Matrix.map_mul, a2]
  ext i j
  simp [one_apply, apply_ite τ]
theorem aux_lem_9638 (a : auxDef_3608 H Λ g) : aux_sym_10408 p H Λ 0 g :=
  ⟨fun x => by rw [pow_zero, one_smul, a.1.2], ⟨g⁻¹, by rw [mul_nonsing_inv _ (det_lem_27 a), pow_zero, one_smul]⟩, a.2⟩
theorem aux_lem_6271 (a : auxDef_3608 H Λ g) (b : aux_sym_10408 p H Λ N Γ) (d : auxDef_3608 H Λ g') : aux_sym_10408 p H Λ N (g * Γ * g') := by
  simpa using aux_lem_9223 (aux_lem_9223 (aux_lem_9638 a) b) (aux_lem_9638 (p := p) d)
theorem aux_sym_5810 (r : IsRegular (p : A)) (a : aux_sym_10408 p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨u, e⟩ := a.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem aux_sym_27 (l : Lift p φ) (r : auxDef_5292 p A) {a : A} (h : (p : A) ∣ φ a) : (p : A) ∣ a :=
  r a ((dvd_sub_right h).1 (Ideal.mem_span_singleton.1 (l a)))
theorem eq_of_ring_hom_lem_23 (aux_sym_6886 : powerSeriesIdealRingHomDef) (hp : p.Prime) {m : ℕ} {ψ : aux_sym_4890 m A →+* aux_sym_4890 m A} (w : ringHomDef_14 p φ ψ) :
    MvPowerSeries.constantCoeff.comp ψ = φ.comp MvPowerSeries.constantCoeff :=
  ((aux_sym_6886 p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique
    ⟨RingHom.ext fun a => congrArg MvPowerSeries.constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
    ⟨rfl, fun i => by simp⟩

end aux_sym_6671.aux_sym_4504.aux_sym_6424
