import Proofs.Measure.MeasureIntegrableIntegral114
import Proofs.Matrix.MatrixTraceFinrank17

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs915.AuxNs755
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467 aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_6529 aux_sym_6671.aux_sym_6529.aux_sym_7990
open W (auxDef_2239 aux_sym_1372 aux_sym_816)

theorem aux_sym_7835 {m n : ℕ} {A : aux_sym_5046 m ℚ} {B : aux_sym_5046 n ℚ} {ι : Matrix (Fin m) (Fin n) ℚ} (h : A * ι = ι * B) (P : Polynomial ℤ) :
    Polynomial.aeval A P * ι = ι * Polynomial.aeval B P := by
  induction P using Polynomial.induction_on with
  | C a => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  | add p q a b => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, a, b]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ Polynomial.X, Polynomial.aeval_X, Polynomial.aeval_X,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem aux_decl_43 {n : ℕ} (T : aux_sym_5046 n ℚ) (P : Polynomial ℤ) : Polynomial.aeval (aux_sym_1372 T) P = aux_sym_1372 (Polynomial.aeval T P) :=
  let φ : aux_sym_5046 n ℚ →+* aux_sym_5046 n ℝ := (Rat.castHom ℝ).mapMatrix
  Polynomial.aeval_algHom_apply (⟨φ, fun a => by simp⟩ : aux_sym_5046 n ℚ →ₐ[ℤ] aux_sym_5046 n ℝ) T P
theorem aux_sym_7690 : auxDef_7238 := fun _ _ _ _ _ _ _ T b h c a => a.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  rw [aux_decl_43, aux_lem_361 b (t := 0) (fun ω w => (aux_sym_7835 (c ω w).symm P).symm) (fun _ _ => by simp)
    (by rw [aux_sym_7835 h, k.2.2.2, Matrix.mul_zero, Matrix.zero_mul])]
  exact Matrix.map_zero _ Rat.cast_zero⟩

theorem aux_sym_79 {D₀ D : AuxStruct54} {b y y' t t' P P'} {π : Matrix (Fin D.n) (Fin D₀.n) ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
    (h1 : ∀ x, P' *ᵥ x = x → π *ᵥ s *ᵥ x = x ∧ P *ᵥ s *ᵥ x = s *ᵥ x ∧ (x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 → (s *ᵥ x) ⬝ᵥ aux_sym_9261 D₀.L ℝ *ᵥ s *ᵥ x = 0))
    (h2 : ∀ v, ad D.L ℝ (π *ᵥ v) = π * ad D₀.L ℝ v * s) (h3 : ad D.L ℝ y' * π = π * ad D₀.L ℝ y) (h4 : t' * π = π * t)
    (h5 : ∀ u, aux_sym_8639 D y' (π *ᵥ u) ≤ aux_sym_8639 D₀ y u) (aux_sym_10106 : ∀ v x z, aux_sym_8639 D y' (π *ᵥ (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z)) = aux_sym_8639 D₀ y (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z))
    (h : aux_sym_7276 b D₀ y t P) : aux_sym_7276 b D y' t' P' := fun W n w => by
  obtain ⟨_, ⟨u, rfl⟩, a1, a2, _, ⟨x, m, rfl⟩, a3, aux_sym_6438⟩ := h (W.map s.mulVecLin)
    (fun z => n ((Submodule.eq_bot_iff _).2 fun x o => by rw [← (h1 x (w x o).1).1, show s *ᵥ x = 0 from z.le ⟨x, o, rfl⟩, mulVec_zero]))
    (by rintro _ ⟨x, o, rfl⟩; exact ⟨(h1 x (w x o).1).2.1, (h1 x (w x o).1).2.2 (w x o).2⟩)
  simp only [mulVecLin_apply] at a1 a2 a3 aux_sym_6438
  refine ⟨π *ᵥ ad D₀.L ℝ y *ᵥ u, ⟨π *ᵥ u, by rw [mulVecLin_apply, mulVec_mulVec, h3, mulVec_mulVec]⟩,
    by rw [mulVec_mulVec _ t', h4, ← mulVec_mulVec, a1], (h5 _).trans a2, x, m, ((h1 x (w x m).1).1 ▸ h5 (s *ᵥ x) :).trans a3, fun z o => ?_⟩
  have := aux_sym_6438 (s *ᵥ z) ⟨z, o, rfl⟩
  rwa [← aux_sym_10106, mulVec_sub, (h1 z (w z o).1).1, mulVec_mulVec _ π, mulVec_mulVec x, ← h2] at this

theorem aux_lem_32139 : auxDef_1524 := fun D b y t l P α a c p h => by
  have i : Is D.L D.L α α⁻¹ := ⟨mul_nonsing_inv _ a.1, a.2⟩
  have e : ∀ A, α⁻¹ * (α * A) = A := fun A => by rw [← mul_assoc, i.e', one_mul]
  have q := fun u => i.aux_sym_8639 (m := D.mem) (m' := D.mem) y u
  refine ⟨⟨fun z => p.1 ?_, by rw [mul_assoc, mul_assoc α P α⁻¹, e, mul_assoc, ← mul_assoc P, p.2.1], fun x => ?_⟩,
    aux_sym_79 (fun x k => ⟨i.symm.aux_sym_73 x, ?_, fun z => ?_⟩) i.ad (i.h y).symm c (fun u => (q u).le) (fun _ _ _ => q _) h⟩
  · rw [← e P, ← mul_one (α * P), ← i.e', ← mul_assoc (α * P), z, zero_mul, mul_zero]
  · rw [← i.symm.aux_sym_73 x, i.ad]
    simp only [mul_assoc, e]
    rw [← mul_assoc P, p.2.2, mul_assoc]
  · conv_rhs => rw [← k, mulVec_mulVec, mul_assoc, e, ← mulVec_mulVec]
  · rwa [← i.symm.aux_sym_9261, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose] at z

theorem aux_sym_5809 : auxDef_11003 := fun D₀ D ι N Y c y t₀ t P s₀ s₁ b m E _ E' ⟨p2, aux_sym_838, p1⟩ h => by
  obtain ⟨r, e, s, p, -, -, S, k⟩ := aux_decl_200 s₀ s₁ b
  obtain ⟨r₀, f, q, f1, -⟩ := aux_lem_23334 D₀
  obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
    (by rwa [← Finset.mul_sum, f1, mul_one])
  obtain ⟨a, u⟩ := (q j).2.2.2 P fun x => (p1 x).symm
  have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
    (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, aux_sym_838])
  obtain ⟨⟨i, g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (aux_sym_10535 s₁).ne'))).1
  have aux_sym_5314 := aux_sym_6886 (S i)
  refine ⟨e i, ⟨(p i).2.2.1, (p i).2.1, fun x => ((p i).1 x).symm⟩, aux_sym_79 (π := e i * aux_sym_4062 ι) (s := s i) (fun x aux_sym_3055 =>
    ⟨by rw [mulVec_mulVec, (S i).aux_sym_6886, aux_sym_3055], by rw [mulVec_mulVec, ← aux_sym_5314, g, ← Matrix.mul_assoc, u'], fun aux_sym_2416 => ?_⟩) (S i).ad ?_ ?_
    (fun v => (AuxNs3411.aux_eq_lem_9088 (p i) (S i) y v).trans_le (AuxNs3411.aux_le_lem_6868 m (S i).pm.1 (S i).pm.2.1 v)) (fun v x w => ?_) h⟩
  · rw [trace_eq_lem_82, ← aux_sym_3055, ← (S i).aux_sym_6886, ← mulVec_mulVec, (S i).ad, ← Matrix.mul_assoc, trace_mul_comm] at aux_sym_2416
    have A := (S i).pm.1.ad (s i *ᵥ x)
    rw [mulVec_mulVec, aux_sym_5314] at A
    exact (trace_eq_lem_82 _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using aux_sym_2416))
  · rw [← Matrix.mul_assoc, (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, aux_eq_lem_6556 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩]; rfl
  · change aux_sym_4062 t * _ = _ * aux_sym_4062 t₀
    rw [← Matrix.mul_assoc, ← aux_lem_7364 E' (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, ← aux_eq_lem_15563, E, aux_eq_lem_15563]
  · rw [AuxNs3411.aux_eq_lem_9088 (p i) (S i), mulVec_sub, mulVec_mulVec _ (_ * _) (ad _ _ _), ← (S i).pm.1, ← mulVec_mulVec _ (ad _ _ _),
      mulVec_mulVec x (_ * _), mulVec_mulVec w, aux_sym_5314]

end aux_sym_4729.AuxNs915.AuxNs755
