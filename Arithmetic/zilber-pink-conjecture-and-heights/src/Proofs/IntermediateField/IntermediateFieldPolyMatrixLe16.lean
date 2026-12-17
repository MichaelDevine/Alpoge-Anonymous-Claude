import Proofs.Matrix.MatrixFinrankPrime
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60
import Proofs.Complex.DetComplexLe
import Proofs.Norm.NormLe3
import Proofs.General.AuxLemmas1470

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs301
open aux_sym_6671 AuxNs4961 Matrix
variable {F : ℕ → ℕ} {S : aux_sym_10109} {D : AuxStruct54} {R R' a b i j : ℕ}
theorem aux_le_lem_3118 (g : AuxStruct114 F) (i x : ℕ) : A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← aux_eq_lem_6854]; exact (g.le _).trans (g.mono h)
theorem st' (g : AuxStruct114 F) (i k : ℕ) (h : a ≤ A j (F^[i] R)) (l : j + 9 * i ≤ 9 * k := by decide) : a ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show i ≤ k by omega)
  exact h.trans ((aux_le_lem_8047 (by omega)).trans ((aux_le_lem_3118 g m _).trans_eq (Function.iterate_add_apply F m i R).symm))
theorem aux_lem_27089 {K : Type} [CommRing K] {z : K} (h : aux_sym_1701 a z) (l : a ≤ b) : aux_sym_1701 b z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (by exact_mod_cast l), h.2.2.2⟩
theorem aux_lem_30134 (h : aux_sym_2788 D a) (l : a ≤ b) : aux_sym_2788 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => aux_lem_27089 (h.2.2 j) l⟩
theorem aux_lem_13301 (h : aux_sym_2788 D R) : AuxNs4961.aux_sym_1601 D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem aux_lem_8513 (g : AuxStruct114 F) (nm : AuxNs3439 F S) {y} (sd : aux_sym_2788 D R) (cm : aux_sym_6445.aux_sym_1951 D R y) : aux_sym_6445.aux_sym_1633 (A 5 (F R)) ((S.C D).θ 3 y) := by
  have aux_sym_8675 : aux_sym_6058 (F R) := sd.1.trans ((aux_sym_151 le_rfl).trans (g.le R))
  have lv : AuxNs34 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  have aux_sym_1252 := (nm.nm D 3 R sd lv).r
  have h := nm.aux_sym_8744 D D 0 y 3 3 R sd sd lv lv (fun _ _ => ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using le_trans (by decide) sd.1,
    fun i => by
      have : (1 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) sd.1
      rw [Polynomial.coeff_X]; split_ifs <;> simp [this], by simp⟩) cm.2 ⟨fun x => by simp, ⟨by simp [aux_sym_4062], cm.1.2⟩, fun x _ => by
        simpa [aux_sym_4062] using cm.1.1⟩
  have c0 : aux_decl_368 ℂ Unit = 0 := Fintype.card_empty
  have c1 : aux_decl_368 ℂ ((Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card ((Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (AuxNs4961.ad (j := 0) aux_sym_8675 aux_sym_1252 aux_sym_1252)
  have c2 : aux_decl_368 ℂ (Unit × (Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card (Empty ⊕ (Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (AuxNs4961.ad (j := 0) aux_sym_8675 aux_sym_1252 aux_sym_1252)
  have d := (K.AuxNs366.aux_sym_5331 ℂ _ _ _ (aux_sym_7269 (j := 1) aux_sym_8675) c2 c1).2.2.2.2.2.2 auxDef_12410 _ _ (K.AuxNs366.aux_sym_5331 ℂ _ _ _ (aux_sym_7269 (j := 1) aux_sym_8675) (c0.trans_le (Nat.zero_le _)) c1).2.2.1
    (fun w a w' a' e => h w a w' a' fun P Q p q => e P Q ⟨aux_sym_151 p.1, fun m => aux_sym_7446 (p.2 m) (aux_sym_151 le_rfl)⟩ ⟨aux_sym_151 q.1, fun m => aux_sym_7446 (q.2 m) (aux_sym_151 le_rfl)⟩)
  obtain ⟨b, ⟨x, -, s, s', -, s0, e⟩, aux_sym_638⟩ := (K.AuxNs366.aux_lem_6471 _ _ _ (aux_sym_7269 (j := 1) (aux_sym_7269 (j := 1) aux_sym_8675)) (c0.trans_le (Nat.zero_le _)) (aux_sym_151 c1) _ d () ()
    (_, _) ⟨D.y₀, mem_connectedComponentIn D.mem, 1, 1, one_ne_zero, one_ne_zero, rfl⟩).1
  have a := K.AuxNs366.aux_sym_8548.1 _ _ _ (aux_sym_7269 (j := 2) (aux_sym_7269 (j := 1) (aux_sym_7269 (j := 1) aux_sym_8675))) (c0.trans_le (Nat.zero_le _)) (aux_sym_151 (aux_sym_151 c1)) () b (fun j => j.elim) aux_sym_638
  subst e
  refine ⟨((S.C D).base 3 three_pos dvd_rfl).1.model.ne y cm.1.1, s', s0, fun i => ?_⟩
  have := a (.inr (i, ()))
  simp only [aux_sym_4062, aux_eq_lem_6854, Matrix.map_zero _ Rat.cast_zero, zero_mulVec, zero_add] at this
  exact this
theorem of_complex_lem_181 (aux_sym_8675 : aux_sym_6058 b) {z : ℂ} (h : aux_sym_1701 b z) : W.aux_sym_1830 (A 2 b : ℕ) (b.factorial * z) := ⟨(K.AuxNs366.aux_sym_1298 b z h).2.2.2.2.1, fun σ => by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (K.AuxNs366.aux_sym_1298 b _ ((K.AuxNs366.aux_sym_1298 b z h).2.2.2.1 σ)).1 (Nat.cast_nonneg _)).trans
    (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  exact_mod_cast aux_sym_255 aux_sym_8675 (aux_sym_3081 (j := 0) aux_sym_8675 le_rfl) (AuxNs4961.ad (j := 0) (b := 1) aux_sym_8675 le_rfl (aux_sym_2745 aux_sym_8675 (by decide)))⟩
theorem aux_lem_20224 (g : AuxStruct114 F) (nm : AuxNs3439 F S) (sp : aux_sym_6445.AuxNs1962 F) {y} (sd : aux_sym_2788 D R) (h : W.aux_sym_5458 D R y) :
    W.AuxNs173 (A 7 (F^[2] R) : ℕ) ((S.C D).θ 3 y) := by
  obtain ⟨γ, m, c⟩ := (sp D R y sd h).1
  have l := J.aux_le_lem_12 g R
  obtain ⟨-, s, s0, p⟩ := aux_lem_8513 g nm (aux_lem_30134 sd l) c
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨r, aux_sym_6612, e⟩ := (b.sep y h.1.1 _ c.1.1).2 ⟨γ, m, rfl⟩
  refine ⟨b.model.ne y h.1.1, _ * (s * r), mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) (mul_ne_zero s0 aux_sym_6612), fun i => ?_⟩
  have := of_complex_lem_181 (aux_sym_7269 ((sd.1.trans l).trans (J.aux_le_lem_12 g _))) (p i)
  rwa [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc s, ← mul_assoc, aux_eq_lem_6854] at this
theorem aux_sym_8620 (g : AuxStruct114 F) (nm : AuxNs3439 F S) (cm : aux_sym_3388.aux_sym_3590 F) : AuxNs5415.finrankDef_50 S (aux_sym_8270 F) := fun D R b sd lb => by
  obtain ⟨y, m, c⟩ := cm D R _ sd le_rfl
  have l := J.aux_le_lem_12 g R
  have l' := J.aux_le_lem_12 g (F R)
  have aux_sym_8675 : aux_sym_6058 (A 5 (F (F R))) := aux_sym_7269 ((sd.1.trans l).trans l')
  obtain ⟨-, s, s0, p⟩ := aux_lem_8513 g nm (aux_lem_30134 sd l) ⟨⟨m.1, c.2⟩, c.1⟩
  have a : ∀ z ∈ insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i), aux_sym_1701 (A 5 (F (F R))) z :=
    Set.forall_mem_insert.2 ⟨aux_lem_27089 (nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩).ζ (aux_sym_151 l'), Set.forall_mem_range.2 p⟩
  obtain ⟨-, -, ζ, -, i, e, -, f⟩ := K.AuxNs366.aux_sym_4696 _ _ aux_sym_8675 a
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i))) :=
    e ▸ IntermediateField.adjoin.finiteDimensional i.tower_top
  have u := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem ((S.C D).ζ 3)
    (Set.mem_range_self (f := fun i => s * (S.C D).θ 3 y i) i))
  refine ⟨y, _, ⟨m.1, fd, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _), fun i j => mul_div_mul_left _ _ s0 ▸ div_mem (u i) (u j)⟩,
    ⟨b.cast_nonneg, _ * s, mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) s0, fun i => ?_⟩,
    (st' g 2 99 ((@f ⟨⟩).1.trans_eq aux_eq_lem_6854)).trans lb⟩
  rw [mul_assoc]
  exact ⟨mul_mem (natCast_mem _ _) (u i), (of_complex_lem_181 aux_sym_8675 (p i)).1, fun σ => ((of_complex_lem_181 aux_sym_8675 (p i)).2 σ).trans
    (Real.exp_le_exp.2 (Nat.cast_le.2 ((st' g 2 99 aux_eq_lem_6854.le).trans lb)))⟩
end aux_sym_4729.AuxNs301
