module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.WittSubspace.CombinatoricsGraphNs30WittWittLt2

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V.CombinatoricsGraphNs30 Polynomial

private theorem witt_subspace_prop_of_witt_teichmuller_lem_2 (N c n : ℕ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
    (θ : WittVector p S) (u : S) (hN : g.natDegree ≤ N) (hg : ∀ k, ArtinGaloisNs544 p K n x c (g.coeff k))
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : g.eval θ = 0) (hu : u * ((derivative g).eval θ).coeff 0 = 1)
    (hθ : ArtinGaloisNs544 p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : ArtinGaloisNs544 p K n x c (WittVector.teichmuller p u)) :
    ArtinGaloisNs544 p K n x (polynomial_rings_eq_lem_3634 N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_step_hyp_33792, -, int, h_step_hyp_21174, mulI, -⟩ := abs_eq_lem_1488 p K n η S x
  have h_step_hyp_44996 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → ArtinGaloisNs544 p K n x a z →
      ArtinGaloisNs544 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have h_step_hyp_15828 : ∀ a : ℕ, ArtinGaloisNs544 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_step_hyp_56294 : ∀ {a : ℕ} {z : WittVector p S}, ArtinGaloisNs544 p K n x a z → ∀ m : ℕ,
      ArtinGaloisNs544 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih =>
      rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have val_fld_6130 : ∀ {a : ℝ} {y : S}, y ∈ wittSubmoduleWittDef_2 p K n x a → ∀ m : ℕ,
      y ^ m ∈ wittSubmoduleWittDef_2 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_step_hyp_33792 _ _ _ _ ih hy
  have h_step_hyp_57568 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, ArtinGaloisNs544 p K n x C (f k)) → ArtinGaloisNs544 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (ArtinGaloisNs544 p K n x C) (fun a b ha hb => (h_step_hyp_21174 C a b ha hb).1)
      (h_step_hyp_15828 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ wittSubmoduleWittDef_2 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    convert val_fld_6130 h1 (p ^ j) using 2
    push_cast; ring
  have main : ∀ j < n,
      θ.coeff j ∈ wittSubmoduleWittDef_2 p K n x (polynomial_rings_eq_lem_3634 N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rwa [WittVector.teichmuller_coeff_zero] at h1
    | succ i =>
      have h_step_hyp_27092 : ArtinGaloisNs544 p K n x (polynomial_rings_eq_lem_3634 N c i) (polynomialRingsDef_204 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [polynomialRingsDef_204, WittVector.coeff_mk, hli, ↓reduceIte]
          exact mono (by gcongr; exact_mod_cast mono_le_lem_98 N c (show l ≤ i by omega))
            (ih l hli hl)
        · simp only [polynomialRingsDef_204, WittVector.coeff_mk, hli, ↓reduceIte]
          exact Submodule.zero_mem _
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ArtinGaloisNs544 p K n x (c + N * polynomial_rings_eq_lem_3634 N c i : ℕ) (g.eval (polynomialRingsDef_204 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine h_step_hyp_57568 _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_step_hyp_44996 (by gcongr) (mulI _ _ _ _ (hg k) (h_step_hyp_56294 h_step_hyp_27092 k))
      have coreArithmeticDef_2274 := deriv_coeff_eq_of_witt_lem (j := i + 1) g θ (by omega)
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138] at coreArithmeticDef_2274
      simp only [WittVector.zero_coeff] at coreArithmeticDef_2274
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_coeff_hyp_60 : θ.coeff (i + 1) =
          -(u ^ p ^ (i + 1) * (g.eval (polynomialRingsDef_204 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * coreArithmeticDef_2274.symm - θ.coeff (i + 1) * hD
      rw [h_coeff_hyp_60]
      refine Submodule.neg_mem _ (mono ?_ (h_step_hyp_33792 _ _ _ _ (hu0 (i + 1) hj) (matrix_linear_eq_of_mvpoly_poly_lem_12 (i + 1) hj)))
      have hb : c + (c + N * polynomial_rings_eq_lem_3634 N c i) ≤ polynomial_rings_eq_lem_3634 N c (i + 1) := by
        change _ ≤ 2 * c + (N + 1) * polynomial_rings_eq_lem_3634 N c i
        nlinarith [Nat.zero_le (polynomial_rings_eq_lem_3634 N c i)]
      calc _ = ((c + (c + N * polynomial_rings_eq_lem_3634 N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast mono_le_lem_98 N c hj.le) (main j hj)

private theorem abs_le_lem_1518 (N c : ℕ) : ∀ j, polynomial_rings_eq_lem_3634 N c j ≤ (N + 3) ^ j * c
  | 0 => by simp [polynomial_rings_eq_lem_3634]
  | j + 1 => by
    have ih := abs_le_lem_1518 N c j
    have h1 : 1 ≤ (N + 3) ^ j := Nat.one_le_pow _ _ (by omega)
    change 2 * c + (N + 1) * polynomial_rings_eq_lem_3634 N c j ≤ _
    rw [pow_succ]
    nlinarith [Nat.zero_le c, Nat.zero_le ((N + 1) * polynomial_rings_eq_lem_3634 N c j)]

private theorem witt_subspace_le_lem_128 (N c n : ℕ) :
    polynomial_rings_eq_lem_3634 N c n ≤ (N + c + n + 2) ^ (N + c + n + 2) := by
  refine (abs_le_lem_1518 N c n).trans ?_
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  calc (N + 3) ^ n * c ≤ (N + c + n + 2) ^ n * (N + c + n + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by omega)
    _ = (N + c + n + 2) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem witt_subspace_le_lem_640 : WittSubspaceNs502 := by
  rintro G G' ⟨⟨-, hG⟩, matrix_eq_zero_lem_168⟩ N c n
  have coreArithmeticDef_2274 : id ≤ G := fun b =>
    (by omega : b ≤ b + 2).trans ((Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans (hG b))
  refine ⟨polynomial_rings_eq_lem_3634 N c n, ?_, fun p _ K _ _ η S _ _ x g θ u =>
    witt_subspace_prop_of_witt_teichmuller_lem_2 N c n p K η S x g θ u⟩
  set b := N + c + n
  have h1 : 1 ≤ G^[99] b :=
    (Nat.one_le_pow _ _ (by omega)).trans ((hG b).trans
      (Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (by omega : 1 ≤ 99) b))
  calc polynomial_rings_eq_lem_3634 N c n ≤ G b := (witt_subspace_le_lem_128 N c n).trans (hG b)
    _ = G^[1] b := rfl
    _ ≤ jump G b := Function.monotone_iterate_of_id_le coreArithmeticDef_2274 h1 b
    _ = jump^[1] G b := rfl
    _ ≤ G' b := matrix_eq_zero_lem_168 b

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
