import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq34

set_option autoImplicit false
set_option pp.maxSteps 22
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_27)

theorem aux_lem_15505 (f1 : aux_sym_2859.aux_sym_5369) : finrankDef_59 := by
  intro ι _ _
  refine ⟨3 * (Fintype.card ι * Fintype.card ι + Fintype.card ι + 1), fun E J θ k _ w N T h hσ => ?_⟩
  classical
  haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  let G : (ι → ℤ) → (ι → ℤ) → ℂ := fun y b => aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N y) (aux_sym_53 N b) / 2) * aux_sym_1065 E (aux_sym_53 N (b + y)) θ w
  let F : (ι → ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) → (ι → Fin N) → ℂ := fun p a =>
    G ((of fun i j => ((p.1 i j).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) fun i => (p.2 i).cast
  obtain ⟨k', h1, h2, h3, h4⟩ := f1 k _ (fun p : (ι → Fin N) × (ι → Fin N) => aux_decl_224 E θ N w p.1 / aux_decl_224 E θ N w p.2)
    (insert 0 (Finset.univ.image fun p q => F p q.1 / F p q.2)) fun σ hk => by
      obtain ⟨u, b, H, -⟩ := hσ σ hk
      obtain ⟨s, hs⟩ := H N
      rw [Int.cast_natCast, div_self (Nat.cast_ne_zero.2 h.ne'), one_smul, one_smul] at hs
      have e : ∀ a, σ (aux_decl_224 E θ N w a) = s / aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_529 b) w / 2) * F (fun i j => u i j, aux_sym_27 N (N • b)) a := fun a => by
        have e1 := congrFun (eq_of_complex_lem_1000 (E := E) (aux_sym_53 N (N • b)) (aux_sym_53 N (u *ᵥ fun i => ((a i : ℕ) : ℤ))) θ) w
        have r1 : aux_sym_27 N (u *ᵥ fun i => ((a i : ℕ) : ℤ)) =
            aux_sym_27 N ((of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) := funext fun i => by
          simp only [aux_sym_27, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ZMod.intCast_zmod_cast]
        have r2 : aux_sym_27 N (N • b) = aux_sym_27 N fun i => (aux_sym_27 N (N • b) i).cast := funext fun i => (ZMod.intCast_zmod_cast _).symm
        rw [← aux_eq_lem_16499, aux_eq_lem_10951 h r1 r2, aux_lem_20501 T h (a := N • b + u *ᵥ fun i => ((a i : ℕ) : ℤ)) (a' := (fun i => (aux_sym_27 N (N • b) i).cast) +
          (of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) (funext fun i =>
            (Int.cast_add _ _).trans ((congrArg₂ (· + ·) (congrFun r2 i) (congrFun r1 i)).trans (Int.cast_add _ _).symm)),
          aux_eq_lem_6825 h] at e1
        rw [aux_decl_224, hs, div_mul_eq_mul_div, mul_div_assoc]
        exact congrArg _ (eq_div_of_mul_eq (aux_ne_zero_lem_412 _) ((mul_comm _ _).trans e1))
      simp only [map_div₀, e]
      by_cases h0 : s / aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_529 b) w / 2) = 0
      · exact Finset.mem_insert.2 (.inl (funext fun q => by simp [h0]))
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun q => (mul_div_mul_left _ _ h0).symm⟩)
  refine ⟨k', h1, h2, h3.trans (Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ Finset.card_image_le).trans ?_))), fun i j => h4 (i, j)⟩
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_mul, ← pow_add]
  rw [pow_mul, pow_succ ((N + 2) ^ 3)]
  have h5 : 2 * N ^ 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3)]
  have aux_sym_10106 := Nat.pow_le_pow_left h5 (Fintype.card ι * Fintype.card ι + Fintype.card ι)
  have h7 : 0 < ((N + 2) ^ 3) ^ (Fintype.card ι * Fintype.card ι + Fintype.card ι) := by positivity
  have h_step_21241 : 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
  exact (Nat.add_le_add aux_sym_10106 h7).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ h_step_21241))

end aux_sym_2832.aux_sym_2594
