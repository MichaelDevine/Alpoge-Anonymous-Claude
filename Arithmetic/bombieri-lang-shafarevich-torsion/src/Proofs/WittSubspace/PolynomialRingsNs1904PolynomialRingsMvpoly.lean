module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.PolynomialRings.AbelianHeightsSumMemMvpoly
public import Proofs.WittSubspace.PolynomialRingsNs1904WittSubspaceEqPart4
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Arithmetic2.PolynomialRingsNs260 Arithmetic2.AbelianHeights Fintype
open scoped Nat

variable {g : ℕ}

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_220 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem mvpoly_poly_prod_eq_lem_16 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem mvpoly_poly_prod_prop_lem_2 {ι : Type} {m : ℕ} (γ : Fin m → ι) :
    Bounded2 m (∏ i, X (γ i) : MvPolynomial ι ℤ) := by
  have hX := (combinatorics_graph_eq_lem_6106 ι ι 1 1 0 0).2.2.1
  have := ((combinatorics_graph_eq_lem_6106 ι (Fin m) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun i => X (γ i))
    fun i _ => hX (γ i)).2
  simpa using this

private theorem witt_subspace_prop_of_mvpoly_poly_lem_356 {Λ : Type} {wt : Λ → ℕ} {g : ℕ} {P : MvPolynomial Λ ℤ} (hP : Bounded2 g P)
    (d : ℕ) : Bounded2 g (weightedHomogeneousComponent wt d P) := by
  classical
  have hsub : (weightedHomogeneousComponent wt d P).support ⊆ P.support := by
    rw [support_weightedHomogeneousComponent]
    exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent wt d P).support,
        ((weightedHomogeneousComponent wt d P).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent wt d P).support, (P.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := ha
        rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha'
        simp [coeff_weightedHomogeneousComponent, ha'.2]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem artin_galois_prop_lem_3028 {K τ : Type} [Field K] {y₀ : τ → K} {g g' : ℕ} (h : g ≤ g') {z : K}
    (hz : AlgOfSize g y₀ z) : AlgOfSize g' y₀ z := by
  obtain ⟨P, hP0, hP, hPz⟩ := hz
  exact ⟨P, hP0, polynomial_rings_prop_of_mvpoly_poly_lem_220 h hP, hPz⟩

private theorem artin_galois_prop_of_mvpoly_poly_lem_342 {G : ℕ → ℕ} (h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {Λ : Type} (x : Λ → E.K)
    {g : ℕ} (hx : ∀ l, AlgOfSize g E.y (x l)) {P : MvPolynomial Λ ℤ} (hP : Bounded2 g P) :
    AlgOfSize (G g) E.y (aeval x P) :=
  (h_step_hyp_56674 E g Λ).1 x _ hx ⟨P, 1, hP, mvpoly_poly_prod_eq_lem_16 g, by simp, by simp⟩

private theorem witt_subspace_mem_of_mvpoly_poly_lem_24 {Λ K : Type} [Field K] [CharZero K] (N : ℕ) (x : Λ → K)
    (P : MvPolynomial Λ ℤ) : aeval x P ∈ mvpolyPolyIdealDef_44 N x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

private theorem sum_eq_of_ideal_lem_6 {A θ : Type} [CommRing A] [Fintype θ] (t : θ → A)
    (h_mem_hyp_2074 : Ideal.span (Set.range t) = ⊤) (n : ℕ) : ∃ u : θ → A, ∑ a, u a * t a ^ n = 1 := by
  have h1 : Ideal.span (Set.range fun a => t a ^ n) = ⊤ := by
    rw [← Ideal.span_pow_eq_top _ h_mem_hyp_2074 n, ← Set.range_comp]
    rfl
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)


theorem witt_subspace_prop_of_mvpoly_poly_lem_152 {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hA : IsWittSubspaceEqPred448 G) {s : ℕ}
    (log_height_finrank_log_le_lem_8 : WittSubspaceStruct272 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded2 s (H i)) (h_ne_zero_hyp_280 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (val_fld_4070 : 0 < N) (hN : (G^[25] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (wt : Λ → ℕ) (hwt : ∀ l, wt l ≤ s)
    (hgr : ∀ F : MvPolynomial Λ ℤ, aeval w F = 0 → ∀ d, aeval w (weightedHomogeneousComponent wt d F) = 0)
    (σ : K →+* K) (h_step_hyp_43952 : ∀ l, σ (algebraMap R K (w l)) = 2 ^ wt l * algebraMap R K (w l))
    (h_step_hyp_11542 : ∀ a, σ (y a) = y a)
    {θ : Type} [Fintype θ] (t : θ → Λ) (ht : ∀ a, wt (t a) = 1)
    (h_mem_hyp_2074 : ∀ i, Ideal.span (Set.range fun a => algebraMap R (matrixLinearDef_4 K (D i)) (w (t a))) = ⊤) (m : ℕ)
    (hm : m ≤ G^[21] s) (hp : ∀ i, Module.Projective (matrixLinearDef_4 K (D i)) (abs_exists_lem_108 (matrixLinearDef_4 K (D i)) y m)) :
    ∃ (L d : ℕ) (V : Fin L → (Fin m → ι) → MvPolynomial Λ ℤ)
      (l : ∀ i, Fin L → abs_exists_lem_108 (matrixLinearDef_4 K (D i)) y m →ₗ[matrixLinearDef_4 K (D i)] matrixLinearDef_4 K (D i)),
      L ≤ G^[40] s ∧ d ≤ G^[40] s ∧ (∀ j γ, Bounded2 (G^[40] s) (V j γ) ∧ (V j γ).IsWeightedHomogeneous wt d) ∧
      (∀ i j γ, l i j ⟨prodDef_62 y γ, matrix_linear_mem_lem_1108 _ _ _⟩ = algebraMap R (matrixLinearDef_4 K (D i)) (aeval w (V j γ))) ∧
      ∀ i, ∃ t' : Fin L → abs_exists_lem_108 (matrixLinearDef_4 K (D i)) y m, ∀ u, u = ∑ j, l i j u • t' j := by
  classical
  obtain ⟨⟨⟨-, h_step_hyp_56674, -⟩, -⟩, -, ⟨-, -, h_step_hyp_34406, -⟩⟩ := hA
  obtain ⟨τ, _, y₀, h₀, h_step_hyp_33298, hcard, hsz'⟩ := log_height_finrank_log_le_lem_8
  let E : ArtinGaloisNs758 := ArtinGaloisNs758.mk K τ y₀ h₀
  set x : Λ → K := fun l => algebraMap R K (w l) with h_step_hyp_6264
  have hx : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval x P := fun P =>
    (aeval_algebraMap_apply K w P).symm
  have hxs : ∀ l, AlgOfSize s y₀ (x l) := fun l => hsz' (Sum.inl l)
  have core_arithmetic_eq_lem_9086 : ∀ a, AlgOfSize s y₀ (y a) := fun a => hsz' (Sum.inr a)
  have h_card_le_hyp_218 : Fintype.card Λ ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have h_le_hyp_12378 : Fintype.card ι ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have it : ∀ n, G (G^[n] s) = G^[n + 1] s := fun n => (Function.iterate_succ_apply' G n s).symm
  have up : ∀ {i j : ℕ} {z : ℕ}, z ≤ G^[i] s → i ≤ j → z ≤ G^[j] s := fun hz hij => hG.up hz hij
  have hs : ∀ n, s ≤ G^[n] s := fun n => hG.core_arithmetic_le_lem_262 n s
  have hmono : ∀ γ : Fin m → ι, AlgOfSize (G^[22] s) y₀ (prodDef_62 y γ) := by
    intro γ
    rw [← it 21]
    exact (h_step_hyp_56674 E (G^[21] s) ι).1 y _ (fun a => artin_galois_prop_lem_3028 (hs 21) (core_arithmetic_eq_lem_9086 a))
      ⟨∏ i, X (γ i), 1, polynomial_rings_prop_of_mvpoly_poly_lem_220 hm (mvpoly_poly_prod_prop_lem_2 γ), mvpoly_poly_prod_eq_lem_16 _, by simp,
        by simp [prodDef_62, map_prod]⟩
  have h_mem_hyp_1262 : Fintype.card (Fin m → ι) ≤ G^[22] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.artin_galois_le_of_nat_deg_lem (h_le_hyp_12378.trans (hs 21)) hm
  have hfx : ∀ n, E.ConvexMeasureNs1988 (G^[n] s) x := fun n =>
    ⟨h_step_hyp_33298.trans (hs n), h_card_le_hyp_218.trans (hs n), fun l => artin_galois_prop_lem_3028 (hs n) (hxs l)⟩
  let v₁ : (Fin m → ι) × Unit → K := fun p => prodDef_62 y p.1
  have h_step_hyp_17076 : E.ConvexMeasureNs1988 (G^[22] s) v₁ :=
    ⟨h_step_hyp_33298.trans (hs 22), by simpa [Fintype.card_prod] using h_mem_hyp_1262, fun p => hmono p.1⟩
  obtain ⟨b₁, h_step_hyp_35714, h_step_hyp_37092, h_step_hyp_31644⟩ := h_step_hyp_34406 E (G^[22] s) Λ (Fin m → ι) Unit x v₁ (hfx 22) h_step_hyp_17076 h_mem_hyp_1262
  have h_step_hyp_6598 : ∀ i j, Bounded2 (G^[23] s) (b₁ i j) := fun i j => by rw [← it 22]; exact h_step_hyp_35714 i j
  let v₂ : (Fin m → ι) × Fin (G (G^[22] s)) → K := fun p => aeval x (b₁ p.2 p.1)
  have h_step_hyp_2162 : E.ConvexMeasureNs1988 (G^[24] s) v₂ := by
    refine ⟨h_step_hyp_33298.trans (hs 24), ?_, fun p => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, it 22]
      exact hG.tensor_liouville_le_lem_8 (up h_mem_hyp_1262 (by norm_num)) le_rfl
    · rw [← it 23]
      exact artin_galois_prop_of_mvpoly_poly_lem_342 h_step_hyp_56674 E x (fun l => artin_galois_prop_lem_3028 (hs 23) (hxs l)) (h_step_hyp_6598 _ _)
  obtain ⟨c, h_eq_hyp_5226, h_step_hyp_41604, h_mem_hyp_3238⟩ :=
    h_step_hyp_34406 E (G^[24] s) Λ (Fin m → ι) (Fin (G (G^[22] s))) x v₂ (hfx 24) h_step_hyp_2162 (up h_mem_hyp_1262 (by norm_num))
  have h_sum_mem_hyp_92 : ∀ i j, Bounded2 (G^[25] s) (c i j) := fun i j => by rw [← it 24]; exact h_eq_hyp_5226 i j
  have hR : ∀ (N : ℕ) (r : R), algebraMap R K r ∈ mvpolyPolyIdealDef_44 N x := fun N r => by
    obtain ⟨P, rfl⟩ := hw r
    rw [hx]
    exact witt_subspace_mem_of_mvpoly_poly_lem_24 N x P
  have h_step_hyp_46772 : ∀ j, WittSubspaceNs516 R y m fun γ => aeval x (c j γ) := by
    intro j b hb
    obtain ⟨z, hz⟩ := h_step_hyp_31644 (G (G^[22] s))! (Nat.factorial_ne_zero _) dvd_rfl
      (fun γ => ⟨_, hR _ (b γ)⟩) (fun _ => by simpa [v₁] using hb)
    calc ∑ γ, algebraMap R K (b γ) * aeval x (c j γ)
        = ∑ γ, (∑ k, (z k : K) * aeval x (b₁ k γ)) * aeval x (c j γ) :=
          Finset.sum_congr rfl fun γ _ => by rw [← hz γ]
      _ = ∑ k, (z k : K) * ∑ γ, aeval x (c j γ) * v₂ (γ, k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => by ring
      _ = 0 := by simp only [h_step_hyp_41604 j, mul_zero, Finset.sum_const_zero]
  set D₀ := s * G^[25] s + 1 with h_eq_hyp_3386
  let T := Fin (G (G^[24] s)) × Fin D₀ × Set.range t
  let IsFinrankSumSubmoduleIffPred : T → (Fin m → ι) → MvPolynomial Λ ℤ := fun q γ =>
    X (q.2.2 : Λ) ^ (D₀ - q.2.1) * weightedHomogeneousComponent wt q.2.1 (c q.1 γ)
  let eT := Fintype.equivFin T
  let V : Fin (Fintype.card T) → (Fin m → ι) → MvPolynomial Λ ℤ := fun j => IsFinrankSumSubmoduleIffPred (eT.symm j)
  have h_step_hyp_61366 : ∀ j, WittSubspaceNs516 R y m fun γ => algebraMap R K (aeval w (V j γ)) := by
    intro j
    have := (witt_subspace_eq_of_mvpoly_poly_lem_268 hw σ h_step_hyp_43952 h_step_hyp_11542 (h_step_hyp_46772 (eT.symm j).1) (eT.symm j).2.1).sum_mem_lem_8
      (x (eT.symm j).2.2 ^ (D₀ - (eT.symm j).2.1))
    simpa [hx, V, IsFinrankSumSubmoduleIffPred] using this
  have h_exists_hyp_268 : ∀ j γ, aeval x (c j γ) = ∑ d' : Fin D₀, aeval x (weightedHomogeneousComponent wt d' (c j γ)) := by
    intro j γ
    rw [← map_sum, Fin.sum_univ_eq_sum_range (fun d => weightedHomogeneousComponent wt d (c j γ)) D₀,
      sum_mem_of_mvpoly_poly_lem_34 _ fun a ha => ?_]
    have := tot_deg_le_of_mvpoly_poly_lem_212 hwt ha
    have h2 := Nat.mul_le_mul_left s (h_sum_mem_hyp_92 j γ).1
    omega
  have hD0 : ∀ i, D i ≠ 0 := by
    intro i h0
    have := congrArg (algebraMap R K) (hD i)
    rw [h0, map_zero, map_mul, map_natCast, hx] at this
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => h_ne_zero_hyp_280 i (hinj (by rw [h, map_zero]))
    exact mul_ne_zero (by exact_mod_cast val_fld_4070.ne') hHK this.symm
  have hgen : ∀ i, ∀ a : (Fin m → ι) → matrixLinearDef_4 K (D i), (∀ b : (Fin m → ι) → matrixLinearDef_4 K (D i),
      ∑ γ, (b γ : K) * prodDef_62 y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
      ∃ z : Fin (Fintype.card T) → matrixLinearDef_4 K (D i), ∀ γ,
        (a γ : K) = ∑ j, (z j : K) * algebraMap R K (aeval w (V j γ)) := by
    intro i a ha
    have h_ne_zero_hyp_1494 : algebraMap R K (D i) = (N : K) * aeval x (H i) := by rw [hD, map_mul, map_natCast, hx]
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => h_ne_zero_hyp_280 i (hinj (by rw [h, map_zero]))
    have val_fld_532 : (N : K) ≠ 0 := by exact_mod_cast val_fld_4070.ne'
    have h_mem_hyp_990 : (algebraMap R K (D i))⁻¹ ∈ matrixLinearDef_4 K (D i) := Algebra.subset_adjoin rfl
    have h_step_hyp_8998 : (N : K)⁻¹ ∈ matrixLinearDef_4 K (D i) := by
      have e : (N : K)⁻¹ = aeval x (H i) * (algebraMap R K (D i))⁻¹ := by
        rw [h_ne_zero_hyp_1494]; field_simp
      rw [e, ← hx]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) h_mem_hyp_990
    have h_mem_hyp_3154 : (aeval x (H i))⁻¹ ∈ matrixLinearDef_4 K (D i) := by
      have e : (aeval x (H i))⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
        rw [h_ne_zero_hyp_1494]; field_simp
      rw [e]
      exact mul_mem (natCast_mem _ N) h_mem_hyp_990
    have hle : ∀ z ∈ mvpolyPolyIdealDef_44 N x, z ∈ matrixLinearDef_4 K (D i) := by
      intro z hz
      refine (Subring.closure_le (t := (matrixLinearDef_4 K (D i)).toSubring)).2 ?_ hz
      rintro _ (rfl | ⟨l, rfl⟩)
      · exact h_step_hyp_8998
      · exact Subalgebra.algebraMap_mem _ (w l)
    have hcoe : ∀ r : R, ((algebraMap R (matrixLinearDef_4 K (D i)) r : matrixLinearDef_4 K (D i)) : K) = algebraMap R K r := fun r => rfl
    have h1 : ∀ k, ∑ γ, (a γ : K) * v₂ (γ, k) = 0 := by
      intro k
      have := ha (fun γ => algebraMap R _ (aeval w (b₁ k γ))) (by
        simp only [hcoe, hx]
        exact h_step_hyp_37092 k ())
      rw [← this]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hcoe, hx, mul_comm]
    obtain ⟨e, r, hr⟩ := matrix_linear_exists_of_inj_lem_6 hinj (hD0 i) a
    have ha' : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) ∈ mvpolyPolyIdealDef_44 N x := fun γ =>
      mul_mem (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) e) (hR N (r γ))
    have zmodDef_48 : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) = aeval x (H i) ^ e * a γ := fun γ => by
      rw [hr, h_ne_zero_hyp_1494, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ val_fld_532, one_pow, one_mul]
    obtain ⟨z, hz⟩ := h_mem_hyp_3238 N val_fld_4070.ne' (by rw [it 24]; exact hN) (fun γ => ⟨_, ha' γ⟩) (fun k => by
      simp only [zmodDef_48]
      simp_rw [mul_assoc, ← Finset.mul_sum, h1 k, mul_zero])
    have h_eq_hyp_4730 : Ideal.span (Set.range fun l : Set.range t => algebraMap R (matrixLinearDef_4 K (D i)) (w l)) = ⊤ := by
      rw [← h_mem_hyp_2074 i]
      congr 1
      ext u
      constructor
      · rintro ⟨⟨_, a₀, rfl⟩, rfl⟩
        exact ⟨a₀, rfl⟩
      · rintro ⟨a₀, rfl⟩
        exact ⟨⟨_, a₀, rfl⟩, rfl⟩
    choose u hu using fun d' : Fin D₀ => sum_eq_of_ideal_lem_6 _ h_eq_hyp_4730 (D₀ - d')
    have hu' : ∀ d' : Fin D₀, ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') = 1 := fun d' => by
      simpa using congrArg Subtype.val (hu d')
    let h_step_hyp_23782 : T → matrixLinearDef_4 K (D i) := fun q =>
      (⟨_, h_mem_hyp_3154⟩ : matrixLinearDef_4 K (D i)) ^ e * ⟨z q.1, hle _ (z q.1).2⟩ * u q.2.1 q.2.2
    refine ⟨fun j => h_step_hyp_23782 (eT.symm j), fun γ => ?_⟩
    have key : (a γ : K) = (aeval x (H i))⁻¹ ^ e * ∑ j, (z j : K) * ∑ d' : Fin D₀,
        aeval x (weightedHomogeneousComponent wt d' (c j γ)) * ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') := by
      simp_rw [hu', mul_one, ← h_exists_hyp_268, ← hz γ]
      change _ = _ * ((N : K)⁻¹ ^ e * algebraMap R K (r γ))
      rw [zmodDef_48, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hHK, one_pow, one_mul]
    calc (a γ : K) = _ := key
      _ = ∑ q : Fin (G (G^[24] s)) × Fin D₀ × Set.range t, (h_step_hyp_23782 q : K) * algebraMap R K (aeval w (IsFinrankSumSubmoduleIffPred q γ)) := by
        simp only [hx, IsFinrankSumSubmoduleIffPred, h_step_hyp_23782]
        simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast
        simp only [map_mul, map_pow, aeval_X]
        ring
      _ = _ := (Equiv.sum_comp eT.symm _).symm
  choose l hl hsplit using fun i => by
    haveI := hp i
    exact matrix_linear_prop_of_inj_sum_lem hinj (hD0 i) (fun j γ => aeval w (V j γ)) h_step_hyp_61366 (hgen i)
  have h_le_hyp_13856 : D₀ ≤ G^[27] s := by
    have h1 : s * G^[25] s ≤ G^[26] s := hG.tensor_liouville_le_lem_8 (hs 25) le_rfl
    have h2 : 1 ≤ G^[26] s := by have := hG.artin_galois_le_lem_3310 26 s; omega
    exact hG.log_le_lem_14 h1 h2
  have h_finrank_hyp_70 : Fintype.card T ≤ G^[29] s := by
    have hθ : Fintype.card (Set.range t) ≤ s :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans h_card_le_hyp_218
    show Fintype.card (Fin (G (G^[24] s)) × Fin D₀ × Set.range t) ≤ _
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [it 24]
    have h3 : D₀ * Fintype.card (Set.range t) ≤ G^[28] s := hG.tensor_liouville_le_lem_8 h_le_hyp_13856 (hθ.trans (hs 27))
    exact hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) h3
  refine ⟨Fintype.card T, D₀, V, l, up h_finrank_hyp_70 (by norm_num), up h_le_hyp_13856 (by norm_num), fun j γ => ⟨?_, ?_⟩, hl,
    hsplit⟩
  · have h_step_hyp_7792 := (combinatorics_graph_eq_lem_6106 Λ Λ 1 1 (X ((eT.symm j).2.2 : Λ)) 0).2.2.2.2.2.2.2.1
      ((combinatorics_graph_eq_lem_6106 Λ Λ 1 1 0 0).2.2.1 _) (D₀ - (eT.symm j).2.1)
    have hmul := (combinatorics_graph_eq_lem_6106 Λ Λ ((D₀ - (eT.symm j).2.1) * 1) (G^[25] s) (X ((eT.symm j).2.2 : Λ) ^
      (D₀ - (eT.symm j).2.1))
      (weightedHomogeneousComponent wt (eT.symm j).2.1 (c (eT.symm j).1 γ))).2.2.2.2.2.2.1 h_step_hyp_7792
      (witt_subspace_prop_of_mvpoly_poly_lem_356 (wt := wt) (h_sum_mem_hyp_92 (eT.symm j).1 γ) (eT.symm j).2.1)
    refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_ hmul
    have h4 : (D₀ - (eT.symm j).2.1) * 1 ≤ G^[27] s := by rw [mul_one]; exact (Nat.sub_le _ _).trans h_le_hyp_13856
    exact up (hG.log_le_lem_14 h4 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)) (by norm_num)
  · obtain ⟨a₀, ha₀⟩ := (eT.symm j).2.2.2
    have hX := ((isWeightedHomogeneous_X (R := ℤ) wt ((eT.symm j).2.2 : Λ)).pow (D₀ - (eT.symm j).2.1)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous ((eT.symm j).2.1 : ℕ) (c (eT.symm j).1 γ))
    convert hX using 1
    rw [← ha₀, ht, smul_eq_mul, mul_one]
    have := (eT.symm j).2.1.2
    omega

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
