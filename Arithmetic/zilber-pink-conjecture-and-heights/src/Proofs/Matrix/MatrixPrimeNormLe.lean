import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.IntermediateField.IntermediateFieldPolyMatrixExists
import Proofs.Padic.PadicMatrixSubmoduleLe3
import Proofs.Norm.NormLe3

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 80000
noncomputable section
namespace aux_sym_6671.aux_sym_10278.M
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 aux_sym_4729 aux_sym_4729.aux_sym_10314
variable [Sc] {D : AuxStruct54}
omit [Sc] in
theorem aux_sym_1813 {R : ℕ} (s : (aux_sym_10453 D.L).p R) (i j k) : |D.L.c i j k| ≤ R := Int.natCast_natAbs _ ▸ Int.ofNat_le.2 (s.2 i j k)
theorem prime_norm_le_lem (h : AuxNs3581 D) :
    aux_sym_10314.aux_sym_2678 (aux_sym_10453 D.L) 76 aux_sym_10453 fun r : ℕ => ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, aux_sym_6445 D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  have p := fun R => aux_sym_4729.W.prime_le_lem_3 (D := D) (R := R) K.AuxNs366.aux_lem_10622 K.AuxNs366.aux_lem_6471 K.AuxNs366.aux_sym_8548 K.AuxNs366.aux_sym_4696 K.AuxNs366.aux_sym_1298
  refine aux_sym_2678.aux_sym_1392 (j := 74) ?_ fun R b s => p R b s.1 (aux_sym_1813 s) h
  obtain ⟨H, e⟩ := (Set.finite_range fun p : _ × _ × _ => (D.L.c p.1 p.2.1 p.2.2).natAbs).bddAbove
  exact (p (65536 + D.n + H) (by unfold aux_sym_4729.aux_sym_6058; omega) (by omega)
    (aux_sym_1813 ⟨show D.n ≤ _ by omega, fun i j k => le_add_left (e ⟨(i, j, k), rfl⟩)⟩) h).imp fun _ => And.right
theorem aux_le_lem_3349 {n r R : ℕ} (a : n ≤ R) (b : r ≤ R) : aux_sym_4729.W.aux_sym_9191 n R + n * n + n.factorial * r ^ n ≤ aux_sym_8743 99 R := by
  have x : ∀ {m}, m ≤ R → aux_sym_5701 (aux_sym_10453 R) (aux_sym_10453 m) 0 := fun l => ⟨fun _ e => l.trans e⟩
  have p := fun {a b i j} x y => @aux_sym_5701.add (aux_sym_10453 R) i j a b _ x y
  have m := fun {a b i j} x y => @aux_sym_5701.mul (aux_sym_10453 R) i j a b _ x y
  have w := fun {a b i j} x y => @aux_sym_5701.pow (aux_sym_10453 R) i j a b _ x y
  have s := fun {a i} x => @aux_sym_5701.aux_decl_289 (aux_sym_10453 R) i a _ x
  have f := fun {a i} x => @aux_sym_5701.aux_sym_111 (aux_sym_10453 R) i a _ x
  have q := m (x a) (x a)
  have u := w (s (m (x a) (x le_rfl))) q
  exact le_trans ((p (p (m (f q) (w (s (m q (m u u))) q)) q) (m (f (x a)) (w (x b) (x a)))).le R le_rfl) (aux_lem_29977 (by decide) le_rfl)
theorem norm_le_of_prime_lem_30 {r : ℕ} [Fact r.Prime] {Z₀} (h₀ : aux_sym_6445 D (K := ℚ_[r]) Z₀) (hz : ∀ i j, ‖Z₀ i j‖ ≤ 1) :
    aux_sym_10314.aux_sym_2678 ((aux_sym_10453 D.L).aux_decl_400 (aux_sym_10453 r)) 99 aux_sym_10453 fun c : ℕ => ∀ D' ι (X : ℕ), W.aux_sym_8415 D D' ι X X → ∃ (Z : _) (ν : aux_sym_5046 D'.n ℚ_[r] → ℝ → Prop),
    aux_sym_6445 D' (K := ℚ_[r]) Z ∧ ν 1 1 ∧ (∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) ∧
    (∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (aux_sym_10624 D' (t • Z i j)) (2 ^ c)) ∧ ∀ g a, ν g a → ‖g‖ ≤ a * (X + 2) ^ c :=
  .aux_decl_157 (aux_sym_9030 h₀) fun R s => (aux_sym_4729.W.aux_sym_9030 h₀ (aux_sym_1813 s.1) hz).imp fun c h => ⟨h.1.trans (aux_le_lem_3349 s.1.1 s.2), h.2⟩
end aux_sym_6671.aux_sym_10278.M
