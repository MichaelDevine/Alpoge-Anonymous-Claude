import Proofs.LinearRecurrence.CoreArithmeticNs2434LinearRecurrenceEq

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
open Genus (CoreArithmeticEchelonNs2)
open LinearRecurrenceNs130 (coeff_tot_deg_le_of_abs_lem CoreArithmeticEchelonNs MatrixLinearNs1476 matrix_linear_nonempty_lem_12 shift)

private lemma combinatorics_graph_prop_lem_404 {A : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : A} {u : Plane k d}
    (h : coeff_tot_deg_le_of_abs_lem u.1 φ f = 0) (x : A →ₐ[ℂ] ℂ) : (u.F (x φ)).IsRoot (x f) := by
  have hx := congrArg x h
  simp only [coeff_tot_deg_le_of_abs_lem, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero, smul_eq_mul] at hx
  simpa [Plane.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc] using hx

private lemma separable_prop_of_ncard_lem {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : Plane k d} {T : ℂ}
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : LinearRecurrenceNs130.IsSeparableNatDegEventuallyPred) (hA : CoreArithmeticEchelonNs A γ) (hk : 0 < k) (hu : MatrixLinearNs1476 φ f u)
    (hcard : k ≤ (matrix_linear_nonempty_lem_12 φ T).ncard) (hinj : InjOn (fun x => x f) (matrix_linear_nonempty_lem_12 φ T)) : (u.F T).Separable := by
  classical
  obtain ⟨-, -, hfin, hF⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨h_step_hyp_18768, IsPolyCoeffNatDegLePred6, -⟩ := (hF d u hu.2.2.1).2 T
  have coeff_ne_zero_of_val_lem : u.F T ≠ 0 := h_step_hyp_18768.ne_zero
  have hs : ((hfin T).toFinset.image fun x => x f).card = (matrix_linear_nonempty_lem_12 φ T).ncard := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj),
      Set.ncard_eq_toFinset_card _ (hfin T)]
  have hsub : ((hfin T).toFinset.image fun x => x f) ⊆ (u.F T).roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Multiset.mem_toFinset, mem_roots coeff_ne_zero_of_val_lem]
    have := combinatorics_graph_prop_lem_404 hu.2.2.1 x
    rwa [show x φ = T from hx] at this
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le (u.F T).roots
  have h3 := Polynomial.card_roots' (u.F T)
  have hnd : (u.F T).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  exact (nodup_roots_iff_of_splits coeff_ne_zero_of_val_lem (IsAlgClosed.splits _)).mp hnd

private lemma mvpoly_poly_eq_lem_642 {k : ℕ} (Q : MvPolynomial (Fin k) ℂ) (p : Fin k → ℂ) :
    MvPolynomial.aeval (fun j (q : Fin k → ℂ) => q j) Q p = MvPolynomial.eval p Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

private lemma combinatorics_graph_ne_zero_of_mvpoly_poly_lem_4 {k : ℕ} {Q : MvPolynomial (Fin k) ℂ} {p : Fin k → ℂ}
    (h : MvPolynomial.eval p Q ≠ 0) : Q ≠ 0 := by
  rintro rfl
  simp at h

theorem combinatorics_graph_eq_lem_6346 : IsLinearRecurrenceEqPred8 := by
  intro e sumDef_588 h_step_hyp_26934 hsep g n k d M a' hM hk hd
  obtain ⟨hC, matrix_linear_exists_lem_288⟩ := hM
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have polynomial_rings_eq_lem_148 := e.val_fld_2524 g ℂ M.toCoreArithmeticNs2430 hC
  have hA : CoreArithmeticEchelonNs M.ring g := e.val_fld_2382.1 g M.toCoreArithmeticNs2430 hC
  have hmono : ∀ (j : ℕ) (b : Fin j → ℂ), 2 * g ≤ j →
      shift M.toCoreArithmeticNs2430 j b ∈ M.ring ∧ CoreArithmeticEchelonNs2 j (shift M.toCoreArithmeticNs2430 j b) :=
    fun j b hj => (polynomial_rings_eq_lem_148.2.2.2.1 j hj _).2 ⟨b, rfl⟩
  let f : M.ring := ⟨_, (hmono (k + 1) a' (by omega)).1⟩
  let φ : (Fin k → ℂ) → M.ring := fun a => ⟨_, (hmono k a (by omega)).1⟩
  have matrix_linear_eq_lem_8968 := e.points ℂ g M.toCoreArithmeticNs2430 hC
  choose x hx using fun i => (matrix_linear_eq_lem_8968.2 (M.val i) (matrix_linear_exists_lem_288 i)).1
  have zmodDef_48 : ∀ a (v : LinearRecurrenceNs90 k d n), IsLinearRecurrenceEqPred242 M a a' v → ∀ i, v.2 i = (x i (φ a), x i f) := by
    intro a v core_arithmetic_eq_lem_15176 i
    rw [core_arithmetic_eq_lem_15176.2 i, hx, hx]
  have h_inj_hyp_270 : Function.Injective M.val → Function.Injective x := by
    intro hinj i j hij
    apply hinj
    funext l
    have hl := congrArg (fun χ : M.ring →ₐ[ℂ] ℂ => χ ⟨M.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩) hij
    simp only [hx] at hl
    rwa [(matrix_linear_eq_lem_8968.2 _ (matrix_linear_exists_lem_288 i)).2.1 l, (matrix_linear_eq_lem_8968.2 _ (matrix_linear_exists_lem_288 j)).2.1 l] at hl
  let S : Subalgebra ℂ ((Fin k → ℂ) → ℂ) := (MvPolynomial.aeval fun j (q : Fin k → ℂ) => q j).range
  have hconst : ∀ c : ℂ, (fun _ : Fin k → ℂ => c) ∈ S := fun c =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.C c, by ext p; rw [mvpoly_poly_eq_lem_642]; simp⟩
  have h_step_hyp_46074 : ∀ j, (fun p : Fin k → ℂ => p j) ∈ S := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, by ext p; rw [mvpoly_poly_eq_lem_642]; simp⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ h ∈ S, ∃ Q : MvPolynomial (Fin k) ℂ, ∀ p, h p = MvPolynomial.eval p Q := by
    rintro h ⟨Q, rfl⟩
    exact ⟨Q, fun p => mvpoly_poly_eq_lem_642 Q p⟩
  obtain ⟨u, h_step_hyp_13814, τ, -, -, -, hu⟩ := sumDef_588 g n k d (Fin k → ℂ) S M.card_le_of_prime_lem_16 (fun _ => M) id (fun _ => a') core_arithmetic_exists_lem_758
    (by omega) hd (fun _ => ⟨⟨hC, matrix_linear_exists_lem_288⟩, rfl⟩) (fun _ => hconst _) h_step_hyp_46074 (fun _ => hconst _)
  let M₀ : SchemesCurvesNs12 ℂ g 0 := ⟨M.toCoreArithmeticNs2430, Fin.elim0⟩
  obtain ⟨u₀, val_fld_6330, h_step_hyp_22570, -, -, -, h_ne_zero_hyp_810⟩ := sumDef_588 g 0 k d (Fin k → ℂ) S M.card_le_of_prime_lem_16 (fun _ => M₀) id (fun _ => a') core_arithmetic_exists_lem_758
    (by omega) hd (fun _ => ⟨⟨hC, fun i => i.elim0⟩, rfl⟩) (fun _ => hconst _) h_step_hyp_46074 (fun _ => hconst _)
  choose h_step_hyp_12102 h_mem_hyp_746 using fun i => matrix_linear_eq_of_mvpoly_poly_lem_444 _ (τ i).2
  obtain ⟨Θ, hΘ⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 _ val_fld_6330.2
  by_cases hic : IsIntegrallyClosed M.ring
  swap
  · refine ⟨1, one_ne_zero, fun a v _ core_arithmetic_eq_lem_15176 => ?_⟩
    have hN := (e.val_fld_1196 M.ring g k d (φ a) f v.1 hA core_arithmetic_exists_lem_758 (core_arithmetic_eq_lem_15176.1 (φ a) f rfl rfl)).1
    exact ⟨fun h => absurd (hN.1 h) hic, ⟨fun h => absurd (hN.1 h.1) hic, fun h => absurd h.1 hic⟩,
      fun h => absurd h.1 hic⟩
  obtain ⟨φ₁, hφ₁, h_step_hyp_47926⟩ := e.val_fld_4252 g k M.toCoreArithmeticNs2430 hC hic hk
  obtain ⟨a₁, ha₁⟩ := (polynomial_rings_eq_lem_148.2.2.2.1 k (by omega) φ₁.1).1 ⟨φ₁.2, hφ₁⟩
  have h_le_hyp_6660 : Θ ≠ 0 := by
    apply combinatorics_graph_ne_zero_of_mvpoly_poly_lem_4 (p := a₁)
    rw [← hΘ]
    apply (h_ne_zero_hyp_810 a₁).2.1.2
    have core_arithmetic_eq_lem_15176 := ((h_ne_zero_hyp_810 a₁).1 (u₀ a₁)).2 rfl
    exact ⟨(e.val_fld_1196 M.ring g k d φ₁ f (u₀ a₁).1 hA core_arithmetic_exists_lem_758 (core_arithmetic_eq_lem_15176.1 φ₁ f ha₁ rfl)).2.2 hic h_step_hyp_47926,
      fun i => i.elim0, fun i => i.elim0⟩
  have h_step_hyp_58940 : ∀ a, MvPolynomial.eval a Θ ≠ 0 → (u a).1.CoreArithmeticNs3170 := by
    intro a h
    have core_arithmetic_eq_lem_15176 := ((hu a).1 (u a)).2 rfl
    have h0 : ((u a).1, (Fin.elim0 : Fin 0 → ℂ × ℂ)) = u₀ a := ((h_ne_zero_hyp_810 a).1 _).1 ⟨core_arithmetic_eq_lem_15176.1, fun i => i.elim0⟩
    have h1 := (h_ne_zero_hyp_810 a).2.1.1 (by rw [hΘ]; exact h)
    rw [← h0] at h1
    exact h1.1
  have h_ne_zero_hyp_254 : ∀ i, h_step_hyp_12102 i ≠ 0 := by
    intro i
    obtain ⟨φ₂, hφ₂, hcard, hinj⟩ := h_step_hyp_26934 g k M.toCoreArithmeticNs2430 (x i) f hC hic hk (hmono (k + 1) a' (by omega)).2
    obtain ⟨a₂, ha₂⟩ := (polynomial_rings_eq_lem_148.2.2.2.1 k (by omega) φ₂.1).1 ⟨φ₂.2, hφ₂⟩
    apply combinatorics_graph_ne_zero_of_mvpoly_poly_lem_4 (p := a₂)
    rw [← h_mem_hyp_746]
    apply ((hu a₂).2.2 i).2.2
    have core_arithmetic_eq_lem_15176 := ((hu a₂).1 (u a₂)).2 rfl
    have hφ : φ₂ = φ a₂ := Subtype.ext ha₂
    rw [zmodDef_48 a₂ _ core_arithmetic_eq_lem_15176 i, ← hφ]
    exact separable_prop_of_ncard_lem e.val_fld_3280 hA core_arithmetic_exists_lem_758 (core_arithmetic_eq_lem_15176.1 φ₂ f ha₂ rfl) hcard hinj
  obtain ⟨B, -, hB, -⟩ := (e.val_fld_2382.2 M.ring g hA).2.2.2
  obtain ⟨Qs, h_ne_zero_hyp_1212, hQs⟩ := (hsep g k M.toCoreArithmeticNs2430 hC (by omega)).2 B (range x) hB (finite_range x)
  refine ⟨Θ * Qs * ∏ i, h_step_hyp_12102 i,
    mul_ne_zero (mul_ne_zero h_le_hyp_6660 h_ne_zero_hyp_1212) (Finset.prod_ne_zero_iff.2 fun i _ => h_ne_zero_hyp_254 i), ?_⟩
  intro a v hQ core_arithmetic_eq_lem_15176
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hQ
  obtain ⟨⟨h_step_hyp_55406, h_lt_hyp_898⟩, hQP⟩ := hQ
  obtain rfl := ((hu a).1 v).1 core_arithmetic_eq_lem_15176
  have hN := (e.val_fld_1196 M.ring g k d (φ a) f (u a).1 hA core_arithmetic_exists_lem_758 (core_arithmetic_eq_lem_15176.1 (φ a) f rfl rfl)).1
  have h_step_hyp_53388 : ∀ i, ((u a).1.F ((u a).2 i).1).Separable := fun i =>
    ((hu a).2.2 i).2.1 (by rw [h_mem_hyp_746]; exact hQP i (Finset.mem_univ i))
  have hfst : Function.Injective M.val → Function.Injective fun i => ((u a).2 i).1 := by
    intro hinj i j hij
    simp only [zmodDef_48 a _ core_arithmetic_eq_lem_15176] at hij
    exact h_inj_hyp_270 hinj (hQs a (φ a) h_lt_hyp_898 rfl (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) hij)
  refine ⟨fun _ => h_step_hyp_53388, ⟨fun h => ⟨hic, ?_⟩, fun h => ⟨hN.2 hic, ?_⟩⟩,
    fun h => ⟨h_step_hyp_58940 a h_step_hyp_55406, fun i => ⟨mem_univ _, h_step_hyp_53388 i, ((hu a).2.2 i).1⟩, hfst h.2⟩⟩
  · intro i j hij
    apply h.2
    rw [core_arithmetic_eq_lem_15176.2 i, core_arithmetic_eq_lem_15176.2 j, hij]
  · intro i j hij
    exact hfst h.2 (congrArg Prod.fst hij)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
