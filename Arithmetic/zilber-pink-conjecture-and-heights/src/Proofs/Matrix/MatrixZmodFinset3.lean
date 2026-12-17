import Proofs.Valuation.ValuationMatrixRingHomEq
import Proofs.Matrix.MatrixTraceFinrank15

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_9078.aux_sym_6397
open aux_sym_2832.aux_sym_2594 (aux_sym_2926)
variable {g r : ℕ}

def aux_sym_3452 {R : Type} (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) R) (j k : Fin r) : AuxNs196 g R := of fun i i' => P (i, j) (i', k)
lemma eq_of_matrix_lem_387 {R : Type} [CommRing R] (A : AuxNs196 g R) (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) R) (p q : aux_sym_6975 g × Fin r) :
    (aux_sym_2926 (Fin r) A * P) p q = (A * aux_sym_3452 P p.2 q.2) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, aux_sym_2926, blockDiagonal_apply, aux_sym_3452, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma eq_of_matrix_lem_825 {R : Type} [CommRing R] (A : AuxNs196 g R) (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) R) (p q : aux_sym_6975 g × Fin r) :
    (P * aux_sym_2926 (Fin r) A) p q = (aux_sym_3452 P p.2 q.2 * A) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, aux_sym_2926, blockDiagonal_apply, aux_sym_3452, of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
lemma eq_of_matrix_zmod_lem_85 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℤ} (h : ∀ N : ℕ, 0 < N →
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B) : A = B := by
  ext i j
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (A i j) (B i j) ((B i j - A i j).natAbs + 1)).1
    (congrFun (congrFun (h ((B i j - A i j).natAbs + 1) (Nat.succ_pos _)) i) j)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by rw [Int.natAbs_natCast]; omega)
  omega

theorem aux_sym_5659 (aux_sym_7594 : auxDef_798) : aux_sym_6662.matrixDef_252 := by
  intro g r σ τ τ' u D P mk ⟨aux_sym_1531, p1, p2, aux_sym_838⟩
  obtain ⟨⟨u', -, hu⟩, hφ⟩ := aux_sym_7594 g σ τ τ' u mk
  have inv : ∀ N : ℕ, 0 < N → (Int.castRingHom (ZMod N)).mapMatrix (u N) *
      (Int.castRingHom (ZMod N)).mapMatrix (u' N) = 1 := fun N aux_sym_3759 =>
    mul_eq_one_comm.1 (by rw [← map_mul, zmod_iff_lem_20.1 (hu N aux_sym_3759), map_one])
  have : ∀ j k, ∃ B : AuxNs196 g ℤ, aux_sym_822 τ' * toR (aux_sym_345 B) = toR (aux_sym_345 B) * aux_sym_822 τ' ∧
      ∀ N : ℕ, 0 < N → AuxNs1940 N (u N * aux_sym_3452 P j k) (B * u N) := fun j k => by
    obtain ⟨φ', ⟨e, A, B, e0, hA, hB, hc⟩, cm⟩ := hφ (aux_sym_345 (aux_sym_3452 P j k)) (by
      ext i i'
      have := congrFun (congrFun aux_sym_838 (i, j)) (i', k)
      rw [eq_of_matrix_lem_387, eq_of_matrix_lem_825] at this
      exact this)
    have aux_sym_1855 : (e : ℚ) ≠ 0 := by exact_mod_cast e0.ne'
    obtain rfl : A = (e : ℤ) • aux_sym_3452 P j k := Matrix.map_injective (Int.cast_injective (α := ℚ))
      (hA.trans (aux_eq_lem_8133 (e : ℤ) _).symm)
    obtain ⟨C, rfl⟩ := (aux_sym_4059 (N := e) (A := B) (B := 0)).1 (by
      have z : AuxNs1940 e ((e : ℤ) • aux_sym_3452 P j k) 0 := aux_sym_4059.2 ⟨_, (zero_add _).symm⟩
      rw [zmod_iff_lem_20, ← mul_one ((Int.castRingHom (ZMod e)).mapMatrix B), ← inv e e0, ← mul_assoc, ← map_mul,
        ← zmod_iff_lem_20.1 (hc e e0), map_mul, zmod_iff_lem_20.1 z, map_zero, mul_zero, zero_mul])
    rw [zero_add] at hB hc
    rw [aux_eq_lem_8133, Int.cast_natCast] at hB
    refine ⟨C, by rwa [smul_right_injective _ aux_sym_1855 hB], fun N aux_sym_3759 => ?_⟩
    have h1 : AuxNs1940 N (u (e * N) * aux_sym_3452 P j k) (C * u (e * N)) := fun a b => by
      have := hc (e * N) (Nat.mul_pos e0 aux_sym_3759) a b
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
      exact Int.dvd_of_mul_dvd_mul_left (by omega) this
    rw [zmod_iff_lem_20, map_mul, map_mul] at h1 ⊢
    rwa [zmod_iff_lem_20.1 (mk.aux_sym_6375 N _ (Nat.mul_pos e0 aux_sym_3759) (Dvd.intro_left e rfl))]
  choose B aux_sym_8407 aux_sym_6691 using this
  obtain ⟨P', hP⟩ : ∃ P' : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ, ∀ j k, aux_sym_3452 P' j k = B j k :=
    ⟨of fun p q => B p.2 q.2 p.1 q.1, fun _ _ => rfl⟩
  have aux_sym_3308 : ∀ N : ℕ, 0 < N → aux_sym_6091.aux_sym_4569 N (aux_sym_2926 (Fin r) (u N) * P - P' * aux_sym_2926 (Fin r) (u N)) := fun N aux_sym_3759 p q => by
    rw [Matrix.sub_apply, eq_of_matrix_lem_387, eq_of_matrix_lem_825, hP]; exact aux_sym_6691 _ _ N aux_sym_3759 _ _
  have aux_sym_2756 : ∀ (N : ℕ) (A : AuxNs196 g ℤ), (Int.castRingHom (ZMod N)).mapMatrix (aux_sym_2926 (Fin r) A) =
      aux_sym_2926 (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix A) := fun N A => blockDiagonal_map _ _ (map_zero _)
  have key : ∀ N : ℕ, 0 < N → ∃ (U : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) (ZMod N)) (k : ℤ), IsUnit U ∧
      U * (Int.castRingHom (ZMod N)).mapMatrix P = (Int.castRingHom (ZMod N)).mapMatrix P' * U ∧
      Uᵀ * (Int.castRingHom (ZMod N)).mapMatrix (aux_sym_2926 (Fin r) (J (Fin g) ℤ)) * U =
        k • (Int.castRingHom (ZMod N)).mapMatrix (aux_sym_2926 (Fin r) (J (Fin g) ℤ)) := fun N aux_sym_3759 => by
    obtain ⟨k, -, hk⟩ := mk.mul N aux_sym_3759
    refine ⟨(Int.castRingHom (ZMod N)).mapMatrix (aux_sym_2926 (Fin r) (u N)), k,
      IsUnit.of_mul_eq_one (aux_sym_2926 (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix (u' N))) ?_, ?_, ?_⟩
    · rw [aux_sym_2756, aux_sym_2926, aux_sym_2926, ← blockDiagonal_mul]
      simp only [inv N aux_sym_3759]; exact blockDiagonal_one
    · rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      ext p q; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (aux_sym_3308 N aux_sym_3759 p q)
    · rw [zmod_iff_lem_20, map_mul, map_mul, map_zsmul] at hk
      rw [aux_sym_2756, aux_sym_2756, aux_sym_2926, aux_sym_2926, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
      exact congrArg _ (funext fun _ => hk)
  refine ⟨P', ⟨aux_sym_1531, eq_of_matrix_zmod_lem_85 fun N aux_sym_3759 => ?_, eq_of_matrix_zmod_lem_85 fun N aux_sym_3759 => ?_, ?_⟩, aux_sym_3308⟩
  · obtain ⟨U, k, h1, h2, -⟩ := key N aux_sym_3759
    refine h1.mul_right_cancel ?_
    rw [map_mul, map_zsmul, smul_mul_assoc, mul_assoc, ← h2, ← mul_assoc, ← h2, mul_assoc, ← map_mul, p1, map_zsmul,
      mul_smul_comm]
  · obtain ⟨U, k, h1, h2, h3⟩ := key N aux_sym_3759
    have t : ∀ X : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ, (Int.castRingHom (ZMod N)).mapMatrix Xᵀ =
      ((Int.castRingHom (ZMod N)).mapMatrix X)ᵀ := fun _ => rfl
    have q := congrArg (Int.castRingHom (ZMod N)).mapMatrix p2
    rw [map_mul, map_mul, t] at q ⊢
    refine h1.mul_right_cancel (((isUnit_transpose _).2 h1).mul_left_cancel ?_)
    generalize (Int.castRingHom (ZMod N)).mapMatrix P = X at h2 q
    generalize (Int.castRingHom (ZMod N)).mapMatrix P' = X' at h2
    generalize (Int.castRingHom (ZMod N)).mapMatrix (aux_sym_2926 (Fin r) (J (Fin g) ℤ)) = W at h3 q
    calc Uᵀ * (X'ᵀ * W * U) = (X' * U)ᵀ * W * U := by simp only [transpose_mul, mul_assoc]
      _ = Xᵀ * (Uᵀ * W * U) := by rw [← h2]; simp only [transpose_mul, mul_assoc]
      _ = Uᵀ * W * U * X := by rw [h3, mul_smul_comm, smul_mul_assoc, q]
      _ = Uᵀ * (W * X' * U) := by rw [mul_assoc, h2]; simp only [mul_assoc]
  · change _ * _ = _ * _
    ext p q
    have := congrFun (congrFun (aux_sym_8407 p.2 q.2) p.1) q.1
    rw [← hP] at this
    rw [eq_of_matrix_lem_387, eq_of_matrix_lem_825]; exact this

theorem aux_lem_6863 : aux_sym_6662.auxDef_12511 := fun E => aux_sym_5659 E.fr.aux_sym_9185

end aux_sym_2832.aux_sym_6397
