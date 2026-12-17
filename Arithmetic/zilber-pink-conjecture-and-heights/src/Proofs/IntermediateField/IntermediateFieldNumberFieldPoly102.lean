import Proofs.Galois.GaloisIntermediateFieldMvpoly2
import Proofs.Galois.GaloisIntermediateFieldPoly6
import Proofs.Matrix.MatrixComplexFinset9
import Proofs.Norm.NormLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7103.AuxNs238
open aux_sym_4729.K aux_sym_6671.N.AuxNs2693 IntermediateField
variable {s : Sc} {i j k : ℕ} {f g : ℕ → ℕ}
def aux_sym_8800 (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ s.aux_sym_326 j
def aux_sym_2723 (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, aux_sym_2733 s c j ∧ ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem aux_sym_8800.ex (h : aux_sym_8800 s j f) : aux_sym_2723 s j f := ⟨_, aux_sym_2733.aux_sym_326, h⟩
theorem aux_sym_8800.le (h : ∀ W, 2 ≤ W → f W ≤ W ^ k) (l : k ≤ s.aux_sym_326 j) : aux_sym_8800 s j f :=
  fun W w => (h W w).trans (Nat.pow_le_pow_right (by omega) l)
theorem aux_sym_8800.up (h : aux_sym_8800 s i f) (l : i ≤ j) : aux_sym_8800 s j f := .le h (s.up l)
theorem aux_sym_8800.const (h : k ≤ s.aux_sym_326 j) : aux_sym_8800 s j fun _ => k := .le (fun _ w => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left w k)) h
theorem aux_sym_8800.aux_decl_6 : aux_sym_8800 s j fun W => W := .le (fun _ _ => (pow_one _).ge) (aux_sym_5 s 1 _)
theorem aux_sym_8800.mul (a : aux_sym_8800 s j f) (b : aux_sym_8800 s j g) : aux_sym_8800 s (j + 1) fun W => f W * g W :=
  .le (fun W w => (Nat.mul_le_mul (a W w) (b W w)).trans_eq (pow_add _ _ _).symm) (aux_sym_5 s _ _)
theorem aux_sym_8800.add (a : aux_sym_8800 s j f) (b : aux_sym_8800 s j g) : aux_sym_8800 s (j + 1) fun W => f W + g W :=
  .le (k := s.aux_sym_326 j + 1) (fun W w => ((Nat.add_le_add (a W w) (b W w)).trans_eq (mul_two _).symm).trans (Nat.mul_le_mul_left _ w)) (aux_sym_5 s _ _)
theorem aux_sym_8800.pow (a : aux_sym_8800 s j f) (h : k ≤ s.aux_sym_326 j) : aux_sym_8800 s (j + 1) fun W => f W ^ k :=
  .le (fun W w => (Nat.pow_le_pow_left (a W w) k).trans_eq (pow_mul _ _ _).symm) ((Nat.mul_le_mul_left _ h).trans (aux_sym_5 s _ _))

theorem aux_decl_12 : aux_sym_2803 := fun R b => by
  obtain ⟨-, -, θ, t1, t2, e, -, fr⟩ := AuxNs366.aux_sym_4696 R {z | aux_sym_1701 R z} b fun _ h => h
  have aux_sym_1530 : IsIntegral ℚ θ := t2.tower_top
  have fd : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | aux_sym_1701 R z}) := e ▸ adjoin.finiteDimensional aux_sym_1530
  have : NumberField (adjoin ℚ {z : ℂ | aux_sym_1701 R z}) := ⟨⟩
  have sd : ∀ {R D : ℕ} {z : ℂ}, aux_sym_1701 R z → R + 1 ≤ D → ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ D := fun h l τ =>
    (AuxNs366.aux_sym_1298 _ _ ((AuxNs366.aux_sym_1298 _ _ h).2.2.2.1 τ)).1.trans (by exact_mod_cast l)
  have aux_sym_9222 : aux_sym_6671.N.AuxNs2693.aux_sym_2788 (aux_sym_9700 R) (A 1 R + 1) θ := ⟨e.le (mem_adjoin_simple_self ℚ θ), (complex_lem_267 _).mul t2, sd t1 le_rfl⟩
  refine ⟨⟨fd, fr.1.trans (AuxNs4961.aux_le_lem_8047 (by decide)), (A 1 R + 1) ^ A 1 R, aux_sym_5 (aux_sym_10768 b) (((aux_sym_10768 b).aux_sym_326 1 + 1) ^ (aux_sym_10768 b).aux_sym_326 1) 9, by positivity,
    fun z m => aux_sym_4680 aux_sym_1530 (fun i l => (aux_sym_9222.pow i).le (Nat.succ_pos _) (l.trans (e ▸ fr.1))) z (e.ge m)⟩, aux_sym_7594 fun z ⟨P, p0, p1, p2, aux_sym_838⟩ => ?_,
    fun z h => ⟨subset_adjoin ℚ _ h, ?_, sd h (Nat.self_le_factorial _)⟩, θ, t1, t2, e⟩
  · refine ⟨((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, p0, aux_sym_838⟩).isIntegral, fun w o => ⟨P, p0, p1, p2, ?_⟩⟩
    rw [← Polynomial.aeval_map_algebraMap ℚ] at aux_sym_838 ⊢
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z aux_sym_838) o
  · rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact (complex_lem_267 _).mul (AuxNs366.aux_sym_1298 _ _ h).2.2.2.2.1
end aux_sym_4729.aux_sym_7103.AuxNs238
