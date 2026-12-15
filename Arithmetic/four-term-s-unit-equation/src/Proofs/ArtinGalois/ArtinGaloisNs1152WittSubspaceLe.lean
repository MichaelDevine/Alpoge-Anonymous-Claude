module
public import Proofs.PolynomialRings.ArtinGaloisNs1152MvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.ArtinGaloisNs1152
open MvPolynomial

variable {G : ℕ → ℕ}

theorem witt_subspace_le_lem_1242 (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem combinatorics_graph_le_lem_1332 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  nlinarith [witt_subspace_le_lem_1242 hG b]

theorem abs_le_lem_1902 (hG : CoreArithmeticNs3170 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (combinatorics_graph_le_lem_1332 hG _)

theorem polynomial_rings_le_lem_778 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact abs_le_lem_1902 hG k _

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  let ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := hx
  ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 h h_step_hyp_60686, hH⟩

theorem artin_galois_prop_lem_1890 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : K} (hx : AlgOfSize g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, h_ne_zero_hyp_280, -, hH⟩ := hx
  refine not_not.mp fun h => h_ne_zero_hyp_280 ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

theorem artin_galois_eq_lem_3494 {ι K : Type} [Field K] [CharZero K] {y : ι → K} {x : K}
    (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x) :
    ¬ AlgebraicIndependent ℚ (fun o : Option ι => o.elim x y) := fun h =>
  (AlgebraicIndependent.option_iff.mp h).2 hx

theorem artin_galois_prop_lem_1962 {τ γ K : Type} [Field K] [CharZero K] (y : τ → K) (c : γ → K) :
    ∃ Y₂ J : Set K, Y₂ ⊆ Set.range y ∧ J ⊆ Set.range c ∪ Y₂ ∧
      AlgebraicIndependent (gen c) (Subtype.val : Y₂ → K) ∧
      AlgebraicIndependent ℚ (Subtype.val : J → K) ∧
      ∀ x : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x →
        IsAlgebraic (Algebra.adjoin ℚ J) x := by
  obtain ⟨Y₂, h_eq_hyp_428⟩ := (AlgebraicIndependent.matroid (gen c) K).exists_isBasis (Set.range y)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (Set.range c ∪ Y₂)
  have h_eq_hyp_7678 := AlgebraicIndependent.matroid_isBasis_iff.mp h_eq_hyp_428
  have hJ' := AlgebraicIndependent.matroid_isBasis_iff.mp matrix_eq_zero_lem_168
  refine ⟨Y₂, J, h_eq_hyp_7678.2.1, hJ'.2.1, h_eq_hyp_7678.1, hJ'.1, fun x hx =>
    IsAlgebraic.adjoin_of_forall_isAlgebraic (R := ℚ) (S := K) (t := J) ?_ hx⟩
  rintro _ ⟨⟨i, rfl⟩, -⟩
  rw [AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis matrix_eq_zero_lem_168]
  have h1 : IsAlgebraic (IntermediateField.adjoin (gen c) Y₂) (y i) :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr (h_eq_hyp_7678.2.2 _ ⟨i, rfl⟩)
  have h2 : IsAlgebraic ((IntermediateField.adjoin (gen c) Y₂).restrictScalars ℚ) (y i) := h1
  rw [IntermediateField.adjoin_adjoin_left] at h2
  exact IntermediateField.isAlgebraic_adjoin_iff.mp h2

theorem submodule_mem_lem_206 {K : Type} [Field K] [CharZero K] {L F : IntermediateField ℚ K}
    (h : L ≤ F) {s : Set K} {x : K} (hx : x ∈ Submodule.span L s) : x ∈ Submodule.span F s := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨a, h a.2⟩ : F) hx

theorem artin_galois_prop_of_mvpoly_poly_lem_110 (hG : CoreArithmeticNs3170 G) (h_step_hyp_56674 : WittSubspaceNs60 G) (h_mem_hyp_258 : MatrixLinearNs724 G)
    (E : ArtinGaloisNs758) {g e : ℕ} {γ ι B Y : Type} [Fintype ι] (c : γ → E.K)
    (hc : ∀ i, AlgOfSize g E.y (c i)) (IsSumExistsPred28 : g ≤ e) (hι : Fintype.card ι ≤ e) (y₂ : Y → E.K)
    (hy₂ : AlgebraicIndependent (gen c) y₂) (R : Option ι → B → MvPolynomial (Y ⊕ γ) ℤ)
    (hR : ∀ k b, Bounded2 e (R k b)) (a : ι → E.K) (ha : ∀ j, a j ∈ gen c)
    (h_exists_hyp_20 : ∀ b, aeval (Sum.elim y₂ c) (R none b) =
      ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b)) :
    ∃ a' : ι → E.K, (∀ j, a' j ∈ gen c ∧ AlgOfSize (G (G e)) E.y (a' j)) ∧
      ∀ b, aeval (Sum.elim y₂ c) (R none b) =
        ∑ j, a' j * aeval (Sum.elim y₂ c) (R (some j) b) := by
  classical
  let artinGaloisDef_1328 : γ → gen c := fun i => ⟨c i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial γ ℤ →+* gen c := aeval (R := ℤ) artinGaloisDef_1328
  let f : MvPolynomial (Y ⊕ γ) ℤ → (Y →₀ ℕ) → E.K := fun P m =>
    (ψ ((sumAlgEquiv ℤ Y γ P).coeff m) : E.K)
  have hf : ∀ P m, f P m = aeval c ((sumAlgEquiv ℤ Y γ P).coeff m) := fun P m => by
    change algebraMap (gen c) E.K (aeval artinGaloisDef_1328 _) = _
    rw [← aeval_algebraMap_apply]
    rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P, aeval y₂ (map ψ (sumAlgEquiv ℤ Y γ P)) = aeval (Sum.elim y₂ c) P := fun P => by
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_734]
    rfl
  have key : ∀ a : ι → E.K, (∀ j, a j ∈ gen c) → ∀ b,
      (aeval (Sum.elim y₂ c) (R none b) = ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) ↔
        ∀ m, f (R none b) m = ∑ j, a j * f (R (some j) b) m) := by
    intro a ha b
    let galoisPrimeDef_2 : ι → gen c := fun j => ⟨a j, ha j⟩
    let Φ := map ψ (sumAlgEquiv ℤ Y γ (R none b)) -
      ∑ j, C (galoisPrimeDef_2 j) * map ψ (sumAlgEquiv ℤ Y γ (R (some j) b))
    have h1 : aeval y₂ Φ = aeval (Sum.elim y₂ c) (R none b) -
        ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) := by
      simp [Φ, matrix_linear_eq_of_mvpoly_poly_lem_12, galoisPrimeDef_2]
    have h2 : ∀ m, ((Φ.coeff m : gen c) : E.K) =
        f (R none b) m - ∑ j, a j * f (R (some j) b) m := by
      intro m
      simp [Φ, f, galoisPrimeDef_2, coeff_map]
    rw [← sub_eq_zero, ← h1]
    constructor
    · intro h m
      have hΦ : Φ = 0 := hy₂ (by rw [h, map_zero])
      rw [← sub_eq_zero, ← h2, hΦ]
      simp
    · intro h
      have hΦ : Φ = 0 := by
        ext m
        have := h2 m
        rw [h m, sub_self] at this
        exact_mod_cast this
      rw [hΦ, map_zero]
  have hentry : ∀ k b m, f (R k b) m ∈ gen c ∧ AlgOfSize (G e) E.y (f (R k b) m) := fun k b m =>
    ⟨SetLike.coe_mem _, (h_step_hyp_56674 E e γ).1 c _ (fun l => artin_galois_prop_lem_3028 IsSumExistsPred28 (hc l))
      ⟨_, 1, coeff_prop_of_mvpoly_poly_lem_66 (hR k b) m, witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.zero_le _) mvpoly_poly_eq_lem_34,
        by simp, by rw [hf]; simp⟩⟩
  obtain ⟨a', ha', h_sum_hyp_126⟩ := h_mem_hyp_258 E (G e) (gen c) (B × (Y →₀ ℕ)) ι
    (fun p j => f (R (some j) p.1) p.2) (fun p => f (R none p.1) p.2)
    (hι.trans (combinatorics_graph_le_lem_1332 hG e)) (fun p => ⟨hentry _ _ _, fun j => hentry _ _ _⟩)
    ⟨a, fun p => by rw [(key a ha p.1).mp (h_exists_hyp_20 p.1) p.2]; simp [mul_comm]⟩
  refine ⟨a', ha', fun b => (key a' (fun j => (ha' j).1) b).mpr fun m => ?_⟩
  rw [← h_sum_hyp_126 (b, m)]
  simp [mul_comm]

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.ArtinGaloisNs1152
