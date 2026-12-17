import Proofs.MvPolynomial.MvpolyMatrixDet50
import Proofs.MvPolynomial.MvpolyComplexComputable6
import Proofs.Matrix.MatrixDetComplexLe
set_option autoImplicit false

namespace aux_sym_4033.aux_sym_7037.aux_sym_9284
open aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9
variable (K : AuxStruct41) {Γ : AuxStruct232} {p : Γ.α → ℕ}
include K
theorem aux_decl_130 {F : Γ.α → ℂ} (h : aux_sym_2464 Γ F) : aux_sym_2464 Γ fun a => (F a)⁻¹ := by
  have f : aux_sym_2464 (Γ.aux_sym_5049 fun _ => Unit) fun z => F z.1 := aux_sym_5665 K (aux_sym_5312 K Γ fun _ => Unit) h
  have s : aux_sym_2464 (Γ.aux_sym_5049 fun _ => Unit) fun z => z.2 () := (aux_sym_2072 K (aux_decl_40 K Γ fun _ => Unit) (aux_sym_7769 _ ()) :)
  exact aux_decl_314 (aux_lem_6434 K (eq K (aux_sym_255 K f s) (aux_decl_162 K _)) (aux_sym_5420 K (eq K f (aux_decl_148 K _)) (eq K s (aux_decl_148 K _)))) fun z => aux_sym_1850 (z.2 ()) (F z.1)
theorem aux_decl_448 {F G : Γ.α → ℂ} (h : aux_sym_2464 Γ F) (h' : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => F a / G a := aux_lem_26654 (aux_sym_255 K h (aux_decl_130 K h')) fun a => div_eq_mul_inv (F a) (G a)
theorem aux_decl_221 {n : Γ.α → ℕ} (h : aux_sym_4937 Γ n) : aux_sym_2464 Γ fun a => ((n a : ℤ) : ℂ) := K.aux_sym_8752.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1
theorem aux_sym_7754 (hp : aux_sym_4937 Γ p) {u : ∀ a, Fin (p a) → ℂ} (h : aux_sym_3583 Γ u) : aux_sym_2464 Γ fun a => (Matrix.vandermonde (u a)).det := by
  have w := aux_lem_409 K Γ fun a => Fin (p a) × Fin (p a)
  obtain ⟨d1, d2⟩ := ((K.aux_sym_7902 (Γ.aux_sym_9982 fun a => Fin (p a) × Fin (p a)) (fun z => Fin (p z.1)) (fun z => Fin (p z.1)) fun _ => 0).2.2.2.2.1 fun z => z.2).1
    (aux_decl_434 K Γ fun a => Fin (p a) × Fin (p a))
  have a1 : aux_sym_2464 (Γ.aux_sym_9982 fun a => Fin (p a) × Fin (p a)) fun z => u z.1 z.2.2 - u z.1 z.2.1 := (aux_sym_6786 K (aux_sym_2443 K w h d2) (aux_sym_2443 K w h d1) :)
  have a2 : aux_sym_4950 (Γ.aux_sym_9982 fun a => Fin (p a) × Fin (p a)) fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2 := (aux_sym_10707 K (aux_lem_11114 K (aux_sym_5884 K d1) (aux_sym_7769 _ 1)) (aux_sym_5884 K d2) :)
  have a3 : aux_sym_2464 (Γ.aux_sym_9982 fun a => Fin (p a) × Fin (p a)) fun z => if (z.2.1 : ℕ) + 1 ≤ z.2.2 then u z.1 z.2.2 - u z.1 z.2.1 else 1 :=
    (K.aux_sym_8752.1 _ _ _ a1 (aux_decl_162 K _)).2.2.2.2.2 (fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2) a2
  exact aux_lem_26654 (aux_sym_297 K (aux_sym_10172 K (aux_sym_7006 K hp) (aux_sym_7006 K hp)) a3) fun a => aux_sym_10892 (u a)
theorem det (hp : aux_sym_4937 Γ p) {M : ∀ a, Fin (p a) × Fin (p a) → ℂ} (h : aux_sym_3583 Γ M) : aux_sym_2464 Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  have w := aux_lem_409 K Γ fun a => Fin (p a) → Fin (p a)
  have w' := aux_lem_409 K (Γ.aux_sym_9982 fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have i := aux_decl_434 K (Γ.aux_sym_9982 fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have d : AuxStruct54 ((Γ.aux_sym_9982 fun a => Fin (p a) → Fin (p a)).aux_sym_9982 fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1)) fun r => r.1.2 r.2 :=
    (K.aux_sym_7902 ((Γ.aux_sym_9982 fun a => Fin (p a) → Fin (p a)).aux_sym_9982 fun s => Fin (p s.1)) (fun r => Fin (p r.1.1)) (fun r => Fin (p r.1.1)) fun r => p r.1.1).2.2.2.2.2.1
      (fun r => r.1.2) (fun r => r.2) (aux_sym_2382 K w' (aux_decl_434 K Γ fun a => Fin (p a) → Fin (p a)) :) i
  have d' : AuxStruct54 ((Γ.aux_sym_9982 fun a => Fin (p a) → Fin (p a)).aux_sym_9982 fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1) × Fin (p r.1.1)) fun r => (r.2, r.1.2 r.2) := aux_sym_2935 K i d
  have m : aux_sym_328 Γ ((Γ.aux_sym_9982 fun a => Fin (p a) → Fin (p a)).aux_sym_9982 fun s => Fin (p s.1)) fun r => r.1.1 := aux_sym_9701 K w w'
  have hp' : aux_sym_4937 (Γ.aux_sym_9982 fun a => Fin (p a) → Fin (p a)) fun s => p s.1 := (aux_sym_2382 K w hp :)
  have p0 := aux_sym_2443 K m h (v := fun r => (r.2, r.1.2 r.2)) d'
  have a1 : aux_sym_2464 (Γ.aux_sym_9982 fun a => Fin (p a) → Fin (p a)) fun s => ∏ j, M s.1 (j, s.2 j) := (aux_sym_297 K (aux_sym_7006 K hp') p0 :)
  have a2 : aux_sym_2464 (Γ.aux_sym_9982 fun a => Fin (p a) → Fin (p a)) fun s => (Matrix.vandermonde fun j => (((s.2 j : ℕ) : ℤ) : ℂ)).det :=
    aux_sym_7754 K (Γ := Γ.aux_sym_9982 fun a => Fin (p a) → Fin (p a)) (p := fun s => p s.1) hp' (u := fun s j => (((s.2 j : ℕ) : ℤ) : ℂ)) (aux_decl_221 K (aux_sym_5884 K d) :)
  have a3 : aux_sym_2464 Γ fun a => (Matrix.vandermonde fun j : Fin (p a) => (((j : ℕ) : ℤ) : ℂ)).det :=
    aux_sym_7754 K hp (u := fun a j => (((j : ℕ) : ℤ) : ℂ)) (aux_decl_221 K (aux_sym_5884 K (aux_decl_434 K Γ fun a => Fin (p a))) :)
  have t : aux_sym_6522 Γ fun a => Fin (p a) → Fin (p a) := ((K.aux_sym_7902 Γ (fun a => Fin (p a)) (fun a => Fin (p a)) p).2.2.1 (aux_sym_7006 K hp)).2.1 hp
  exact aux_lem_26654 (aux_decl_448 K (aux_sym_10448 K t (aux_sym_255 K a1 a2)) a3) fun a => aux_decl_179 (M a)
end aux_sym_4033.aux_sym_7037.aux_sym_9284

open aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 in
theorem aux_sym_4033.aux_sym_7037.aux_lem_28782 : AuxStruct41 → aux_sym_4033.aux_sym_7037.auxDef_11555 := fun K =>
  ⟨fun _ _ _ h h' => ⟨aux_lem_6434 K h h', aux_decl_375 K h h'⟩, fun _ _ _ h h' => ⟨aux_sym_9284.aux_decl_130 K h, aux_sym_9284.aux_decl_448 K h h'⟩,
    fun _ _ _ _ t => ⟨fun _ h => (aux_sym_8502 K t h :), fun _ h => (aux_decl_794 K t h :)⟩, fun _ _ _ hp h => aux_sym_9284.det K hp h⟩
