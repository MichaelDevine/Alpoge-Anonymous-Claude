import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace WittSubspaceNs326

theorem witt_subspace_prop_of_witt_lem_82 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : ArtinGaloisNs544 p K n w c a) : ArtinGaloisNs544 p K n w c' a := fun j hj =>
  (witt_subspace_eq_of_mvpoly_poly_lem_350 p K n η S w).1 (by gcongr) (ha j hj)

theorem witt_subspace_prop_of_witt_prime_lem_34 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type} (P : WittSubspaceNs422 s r φ)
    (z : CoreArithmeticNs64 s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, ArtinGaloisNs544 p K n w g (z.ν l a)) (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : ArtinGaloisNs544 p K n w g (P.matrixDef_10 z j l a) := by
  have hint := (witt_subspace_eq_of_mvpoly_poly_lem_350 p K n η S w).2.2.2.2.1
  have h0 : ArtinGaloisNs544 p K n w g (0 : WittVector p S) :=
    witt_subspace_prop_of_witt_lem_82 witt_subspace_eq_of_mvpoly_poly_lem_350 (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : ArtinGaloisNs544 p K n w g (1 : WittVector p S) :=
    witt_subspace_prop_of_witt_lem_82 witt_subspace_eq_of_mvpoly_poly_lem_350 (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold WittSubspaceNs422.matrixDef_10
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end WittSubspaceNs326

theorem witt_subspace_eq_lem_1260 : WittSubspaceNs326 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 normal convex_measure_le_lem_254 weight h_step_hyp_45584 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 I hC hΓ hk
    h_le_hyp_4390 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x (P.matrixDef_68 z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ h_le_hyp_4390 hI ?_
  · have hrel : submodulePrimeDef_6 p K (m + 1) k (fun i : Fin r × Option A => i.2.elim (wittMvpolyPolyDef_6 p K z.x (ρ i.1))
          fun a => ∑ l, wittMvpolyPolyDef_6 p K z.x (pderiv l (ρ i.1)) * P.matrixDef_68 z s l a) ≤ submoduleWittMvpolyDef_6 p m k ρ z := by
      have h := h_step_hyp_45584 p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (primePrimeDef (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold submoduleWittMvpolyDef_6
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [primePrimeDef, wittMvpolyPolyDef_6, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, primePrimeDef, WittSubspaceNs422.matrixDef_68, WittSubspaceNs422.matrixDef_10,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, absDef_436 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.prime_eq_lem_28.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact convex_measure_le_lem_254 p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.val_iff_lem_182
  · intro l
    have hx : ArtinGaloisNs544 p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨WittSubspaceNs326.witt_subspace_prop_of_witt_lem_82 witt_subspace_eq_of_mvpoly_poly_lem_350 hle hx, fun a => ?_⟩
    have h := (witt_subspace_eq_of_mvpoly_poly_lem_350 p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (WittSubspaceNs326.witt_subspace_prop_of_witt_prime_lem_34 witt_subspace_eq_of_mvpoly_poly_lem_350 P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show ArtinGaloisNs544 p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.matrixDef_10 z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.val_fld_2242
    exact ⟨WittSubspaceNs326.witt_subspace_prop_of_witt_lem_82 witt_subspace_eq_of_mvpoly_poly_lem_350 hle h1, a', ha', WittSubspaceNs326.witt_subspace_prop_of_witt_lem_82 witt_subspace_eq_of_mvpoly_poly_lem_350 hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.matrix_linear_le_lem_2140.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end Arithmetic2.FixedDegree
