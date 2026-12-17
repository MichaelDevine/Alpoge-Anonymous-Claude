import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.Matrix.MatrixDetComplexDefs2
import Proofs.Galois.GaloisMvpolyPoly2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.K
open aux_sym_6671 Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [AuxNs165 K E] {T : aux_sym_4578 K} {L : MatrixSumStruct n} {D : AuxStruct54}

class aux_sym_9112 (s : Sc) {n : ℕ} (L : MatrixSumStruct n) (j : outParam ℕ) : Prop where h : aux_sym_270 L (s.aux_sym_326 j)
class aux_sym_4596 (s : Sc) (D : AuxStruct54) (j : outParam ℕ) : Prop where h : aux_sym_2788 D (s.aux_sym_326 j)
theorem aux_sym_9112.dim (h : aux_sym_9112 s L j) : aux_sym_2733 s n j := ⟨h.h.1⟩
theorem aux_sym_2733.aux_lem_90 {c : ℤ} (h : |c| ≤ s.aux_sym_326 j) : aux_sym_2733 s c.natAbs j := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs c).trans_le h)⟩
instance aux_sym_9112.c [h : aux_sym_9112 s L j] {x y z} : aux_sym_2733 s (L.c x y z).natAbs j := .aux_lem_90 (h.h.2 x y z)
instance aux_sym_4596.aux_sym_120 [h : aux_sym_4596 s D j] : aux_sym_9112 s D.L j := ⟨h.h.2.1⟩
instance aux_sym_4596.dim [h : aux_sym_9112 s D.L j] : aux_sym_2733 s D.n j := h.dim
instance aux_sym_4596.y [h : aux_sym_4596 s D j] : aux_sym_8737 ℝ s D.y₀ j := ⟨h.h.2.2⟩
theorem aux_sym_8737.aux_sym_273 {A : Matrix (Fin m) (Fin n) ℚ} (h : AuxNs4330 (s.aux_sym_326 j) A) : aux_sym_8737 ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
section
variable {A : Matrix (Fin m) (Fin n) ℚ} [aux_sym_8737 ℚ s A j]
instance aux_sym_8737.aux_sym_4062 : aux_sym_8737 ℝ s (aux_sym_4062 A) (j + 1) := .h_step_52066
instance aux_sym_8737.aux_sym_9701 [AuxNs165 K ℂ] [aux_sym_7723 K ℂ] : aux_sym_8737 K s (aux_sym_10278.aux_sym_9701 A) (j + 1) := .h_step_52066
instance aux_sym_8737.aux_sym_1372 {A : aux_sym_5046 n ℚ} [aux_sym_8737 ℚ s A j] : aux_sym_8737 ℝ s (W.aux_sym_1372 A) (j + 1) := .h_step_52066
instance aux_sym_8737.aux_sym_8218 {x : aux_sym_3583 n ℚ} [aux_sym_8737 ℚ s x j] : aux_sym_8737 ℝ s (aux_sym_8218 x) (j + 1) := ⟨fun y => (aux_sym_8737.aux_sym_138 (q := x y.1)).al y.2⟩
instance aux_sym_8737.aux_sym_364 [AuxNs165 K ℂ] [aux_sym_7723 K ℂ] {γ : aux_sym_5527 D.n} [∀ x y, aux_sym_2733 s (γ.1 x y).natAbs j] : aux_sym_8737 K s (aux_sym_10665.aux_sym_364 D γ) (j + 1) := .aeval_eq_of_mvpoly_ring_hom_lem_10
variable [AuxNs165 ℝ α] {f : α → aux_sym_3583 n ℝ} [h : aux_sym_3623 ℝ s f i] [aux_sym_2733 s n k]
instance aux_sym_360.aux_sym_816 : aux_sym_360 ℝ s (fun a => W.aux_sym_816 A (f a)) (max i (max j k) + 3) :=
  have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.p.c⟩
  (aux_sym_3623.aux_sym_192 (M := fun _ => aux_sym_6671.aux_sym_4062 A)).up
instance aux_sym_360.aux_sym_47 {γ : aux_sym_5527 n} [∀ x y, aux_sym_2733 s (γ.1 x y).natAbs l] : aux_sym_360 ℝ s (fun a => aux_sym_47 γ (f a)) (max i (max l k) + 3) :=
  have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.p.c⟩
  (aux_sym_3623.aux_sym_192 (M := fun _ => γ.1.map (Int.cast : ℤ → ℝ))).up
instance aux_sym_360.aux_sym_135 : aux_sym_360 ℝ s (fun a => aux_sym_135 (f a)) i := ⟨h.p.c, fun y => (aux_sym_360.h_step_44592 (h := .aux_sym_387 (h := h.p))).h y.2⟩
end
section
variable [CommRing E] [aux_sym_7723 K E] [u : aux_sym_9112 s L j]
instance aux_sym_360.ad [AuxNs165 K α] {f : α → Fin n → E} [h : aux_sym_3623 K s f i] : aux_sym_360 K s (fun a => ad L E (f a)) (max i j + 3) :=
  have := h.p; have : aux_sym_2733 s (aux_decl_368 K α) i := ⟨h.p.c⟩; have := u.dim
  (inferInstance : aux_sym_360 K s (fun a => ∑ x, f a x • (L.c x).map (Int.cast : ℤ → E)) _).up
instance aux_sym_8737.aux_sym_9261 : aux_sym_8737 K s (aux_sym_9261 L E) (j + 4) :=
  have := u.dim
  ⟨(show Matrix.of (fun x y => ((L.c x).map (Int.cast : ℤ → E) * (L.c y).map (Int.cast : ℤ → E)).trace) = aux_sym_6671.aux_sym_9261 L E from
    Matrix.ext fun x y => by simp [aux_sym_6671.aux_sym_9261, trace, mul_apply]) ▸ aux_sym_13 s _⟩
end
variable [u : aux_sym_9112 s D.L j]
instance aux_sym_360.e2 [AuxNs165 K α] [AuxNs165 K ℂ] [aux_sym_7723 K ℂ] {f : α → aux_sym_3583 D.n ℂ} [h : aux_sym_3623 K s f i] : aux_sym_360 K s (fun a => D.e2 (f a)) (max i j + 7) :=
  have : aux_sym_2733 s (aux_decl_368 K α) i := ⟨h.p.c⟩
  (inferInstance : aux_sym_360 K s (fun a => 1 + aux_sym_6671.ad D.L ℂ (f a) + (2 : ℂ)⁻¹ • aux_sym_6671.ad D.L ℂ (f a) ^ 2) _).up
variable [AuxNs165 ℝ α] {f g : α → aux_sym_3583 D.n ℝ} [h : aux_sym_3623 ℝ s f i]
instance aux_sym_360.aux_sym_5344 : aux_sym_360 ℝ s (fun a => N.aux_sym_5344 D (f a)) (max i j + 7) :=
  have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.p.c⟩
  (inferInstance : aux_sym_360 ℝ s (fun a => 1 + (2 : ℝ) • aux_sym_6671.ad D.L ℝ (f a) ^ 2) _).up
instance aux_sym_360.aux_sym_6532 : aux_sym_360 ℝ s (fun a => D.aux_sym_6532 (f a)) (max i j + 10) :=
  have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.p.c⟩
  (inferInstance : aux_sym_360 ℝ s (fun a => -(aux_sym_9261 D.L ℝ * N.aux_sym_5344 D (f a))) _).up
instance aux_sym_360.aux_sym_8639 [aux_sym_3623 ℝ s g k] : aux_sym_360 ℝ s (fun a => aux_sym_10278.aux_sym_8639 D (f a) (g a)) (max i (max j k) + 14) :=
  (inferInstance : aux_sym_360 ℝ s (fun a => g a ⬝ᵥ D.aux_sym_6532 (f a) *ᵥ g a) _).up
instance aux_sym_360.aux_sym_905 : aux_sym_360 ℝ s (fun a => D.aux_sym_905 (f a)) (max i j + 3) := aux_sym_360.ad (f := fun a => aux_sym_6671.aux_sym_135 (f a))
instance aux_sym_360.pm : aux_sym_360 ℝ s (fun a => D.pm (f a)) (max i j + 8) :=
  have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.p.c⟩
  (inferInstance : aux_sym_360 ℝ s (fun a => (2 : ℂ)⁻¹ • (I • D.aux_sym_905 (f a) - D.aux_sym_905 (f a) ^ 2)) _).up
instance aux_sym_360.aux_sym_68 : aux_sym_360 ℝ s (fun a => D.aux_sym_68 (f a)) (max i j + 8) :=
  have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.p.c⟩
  (inferInstance : aux_sym_360 ℝ s (fun a => -((2 : ℂ)⁻¹ • (I • D.aux_sym_905 (f a) + D.aux_sym_905 (f a) ^ 2))) _).up

end aux_sym_4729.K
