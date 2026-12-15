module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.ArtinGalois.WittSubspaceNs620ValPolynomialRingsEq
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs1112
open NumberField MvPolynomial Arithmetic2.V.EffectiveForm GeneratedCotangent

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1264 {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) (u : Fin (r + 1) → R) :
    aeval u (specialise θ p) = aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k R θ) u) p := by
  induction p using MvPolynomial.induction_on with
  | C m => simp [specialise]
  | add p p' hp hp' => simp only [specialise, map_add] at hp hp' ⊢; rw [hp, hp']
  | mul_X p v hp =>
    simp only [specialise, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem artin_galois_mem_of_mvpoly_poly_lem_66 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {n : Type} (u : n → K)
    (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial n ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (fun l => z.val (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C m =>
    have hm : ((m : ℤ) : K) ∈ z.A := intCast_mem z.A m
    have e1 : aeval u (C m : MvPolynomial n ℤ) = (m : K) := by simp
    have e2 : aeval (fun l => z.val (u l)) (C m : MvPolynomial n ℤ) = (m : F) := by simp
    rw [e1, e2]
    refine ⟨hm, ?_⟩
    simp only [Arithmetic2.V.CoreArithmeticNs62.val, dif_pos hm]
    have : (⟨(m : K), hm⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    refine ⟨by rw [map_add]; exact z.A.add_mem hp.1 hp'.1, ?_⟩
    rw [map_add, map_add, WittSubspaceNs620.artin_galois_mem_lem_22 z hp.1 hp'.1, hp.2, hp'.2]
  | mul_X p l hp =>
    refine ⟨by rw [map_mul, aeval_X]; exact z.A.mul_mem hp.1 (hu l), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, WittSubspaceNs620.artin_galois_mem_lem_24 z hp.1 (hu l), hp.2]

theorem artin_galois_eq_lem_2670 {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {r : ℕ} {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) :
    gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) = ⊤ := by
  set S := gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) with hS
  have h_mem_hyp_2630 : algebraMap k K θ ∈ S := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
  have h_step_hyp_8448 : ∀ l, ξ l ∈ S := fun l => IntermediateField.subset_adjoin ℚ _ ⟨some l, rfl⟩
  have hk : ∀ c : k, algebraMap k K c ∈ S := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := by rw [hθ]; exact IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h_mem_hyp_2630
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply]
      exact S.algebraMap_mem x
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact S.inv_mem hx
  let CoreArithmeticNs2466 : IntermediateField k K :=
    { S.toSubfield with algebraMap_mem' := hk }
  have hle : IntermediateField.adjoin k (Set.range ξ) ≤ CoreArithmeticNs2466 :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨l, rfl⟩; exact h_step_hyp_8448 l)
  rw [hξ] at hle
  refine eq_top_iff.2 fun x _ => ?_
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField k K))

variable {k : Type} [Field k] {r : ℕ} {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}

theorem mvpoly_poly_ne_zero_lem_8 [CharZero k] {G : ℕ → ℕ} (h_step_hyp_6276 : IsMvpolyPolyExistsPred276 G) {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    {K : Type} [Field K] [CharZero K] [Algebra k K] {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) {τ : Type} [Fintype τ] (y : τ → K)
    (hy : AlgebraicIndependent ℚ y) (n : ℕ) (hcard : Fintype.card τ ≤ n) (hr : r + 2 ≤ n)
    (h_exp_hyp_94 : AlgOfSize n y (algebraMap k K θ)) (h_step_hyp_17156 : ∀ l, AlgOfSize n y (ξ l)) :
    ∃ h : MvPolynomial (Option (Fin (r + 1))) ℤ, Bounded2 (G n) h ∧
      aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) h ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (x : Fin (r + 1) → F),
        (∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0) →
        aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 →
        ∃ wittSubspaceDef_942 : Arithmetic2.V.CoreArithmeticNs62 K F, IsTendstoExistsPred6 n y wittSubspaceDef_942 ∧ wittSubspaceDef_942.val (algebraMap k K θ) = algebraMap k F θ ∧
          ∀ l, wittSubspaceDef_942.val (ξ l) = x l := by
  classical
  let E : ArtinGaloisNs758 := ⟨K, τ, y, hy⟩
  let w : Option (Fin (r + 1)) → K := fun v => v.elim (algebraMap k K θ) ξ
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 n w := by
    refine ⟨hcard, by simp [hr], fun v => ?_⟩
    cases v with
    | none => exact h_exp_hyp_94
    | some l => exact h_step_hyp_17156 l
  obtain ⟨h, hh, hw0, matrix_linear_exists_lem_288⟩ := h_step_hyp_6276 E n (Option (Fin (r + 1))) w matrix_linear_le_lem_2438 (artin_galois_eq_lem_2670 hθ hξ)
  refine ⟨h, hh, hw0, fun F _ _ x hspec hx => ?_⟩
  have mvpoly_poly_submodule_exists_lem_6 : Specialises w (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) := by
    intro f hf
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1264] at hf ⊢
    exact hspec _ hf
  obtain ⟨wittSubspaceDef_942, hD, core_arithmetic_eq_lem_15176⟩ := matrix_linear_exists_lem_288 F _ mvpoly_poly_submodule_exists_lem_6 hx
  exact ⟨wittSubspaceDef_942, hD, core_arithmetic_eq_lem_15176 none, fun l => core_arithmetic_eq_lem_15176 (some l)⟩

section sizes
open MvPolynomial

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P 0).1 hg hP

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1 i

theorem artin_galois_prop_lem_3028 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (hg : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hg hb, he⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_236 {k : Type} [Field k] {r : ℕ} {g : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k}
    (hp : Sized2 g θ p) : IsMvpolyPolyMvpolyExistsPred8 g (fun _ : Unit => θ) p := by
  obtain ⟨q, hq, rfl⟩ := hp
  refine ⟨rename (fun v : Option (Fin (r + 1)) => v.elim (Sum.inl ()) Sum.inr) q,
    (combinatorics_graph_eq_lem_6106 _ _ g g q 0).2.2.2.2.2.2.2.2.2.1 hq _, ?_⟩
  rw [aeval_rename]
  unfold specialise
  exact congrArg (fun f => aeval f q) (funext fun v => by cases v <;> rfl)

theorem artin_galois_prop_of_mvpoly_poly_lem_288 {γ k : Type} [Field k] {r : ℕ} {g g' : ℕ} {c : γ → k} {p : MvPolynomial (Fin (r + 1)) k}
    (hg : g ≤ g') (hp : IsMvpolyPolyMvpolyExistsPred8 g c p) : IsMvpolyPolyMvpolyExistsPred8 g' c p := by
  obtain ⟨q, hq, he⟩ := hp
  exact ⟨q, witt_subspace_prop_of_mvpoly_poly_lem_190 hg hq, he⟩

theorem artin_galois_prop_lem_2314 {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.SchemesCurvesNs168 o ξ} {g g' : ℕ} {c : γ → k} {U : Finset γ}
    {T : Finset (Fin (r + 1))} (hΦ : Φ.PolynomialRingsNs1340 g c U T) (hg : g ≤ g') : Φ.PolynomialRingsNs1340 g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := hΦ
  refine ⟨h1, h2.trans hg, fun a b l => ?_, h4, h5, fun j => artin_galois_prop_lem_3028 hg (core_arithmetic_eq_lem_23628 j), fun l =>
    ⟨artin_galois_prop_lem_3028 hg (h7 l).1, fun i => artin_galois_prop_lem_3028 hg ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, he⟩ := h3 a b l
  exact ⟨q, witt_subspace_prop_of_mvpoly_poly_lem_190 hg hq, he⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_292 {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {g g' : ℕ} {θ : k} (h : PolynomialRingsNs1504 g θ ρ ω)
    (hg : g ≤ g') : PolynomialRingsNs1504 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, h_step_hyp_38966, h_step_hyp_47262⟩, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
  refine ⟨h1, ⟨μ, hμ, witt_subspace_prop_of_mvpoly_poly_lem_190 hg h_step_hyp_38966, h_step_hyp_47262⟩, h3.trans hg, h4.trans hg, h5.trans hg, core_arithmetic_eq_lem_23628.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, he⟩ := h7 i
    exact ⟨q, witt_subspace_prop_of_mvpoly_poly_lem_190 hg hq, he⟩
  · obtain ⟨q, hq, he⟩ := h_dvd_hyp_98 a b l
    exact ⟨q, witt_subspace_prop_of_mvpoly_poly_lem_190 hg hq, he⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_72 {k K τ : Type} [Field k] [Field K] [Algebra k K] {θ : k} {g : ℕ}
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0) (y : τ → K) :
    AlgOfSize g y (algebraMap k K θ) := by
  obtain ⟨μ, hμ, hb, he⟩ := hμ
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, ?_, (combinatorics_graph_eq_lem_6106 _ _ g g μ 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact fun h0 => hμ (rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero]))
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap k K θ) y) ∘ fun _ : Unit => (none : Option τ)) =
        fun _ => algebraMap k K θ := rfl
    rw [this]
    have h2 := congrArg (algebraMap k K) he
    rw [map_zero, ← aeval_algebraMap_apply] at h2
    exact h2

theorem artin_galois_mem_of_mvpoly_poly_lem_78 {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (z : Arithmetic2.V.CoreArithmeticNs62 K F) {θ : k} (hθ : algebraMap k K θ ∈ z.A) (h_step_hyp_13444 : z.val (algebraMap k K θ) = algebraMap k F θ)
    {r : ℕ} (u : Fin (r + 1) → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval u (specialise θ p) ∈ z.A ∧ z.val (aeval u (specialise θ p)) = aeval (fun l => z.val (u l)) (specialise θ p) := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1264, polynomial_rings_eq_of_mvpoly_poly_lem_1264]
  obtain ⟨h1, h2⟩ := artin_galois_mem_of_mvpoly_poly_lem_66 z (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) u)
    (fun v => by cases v with | none => exact hθ | some l => exact hu l) p
  refine ⟨h1, ?_⟩
  rw [h2]
  refine congrArg (fun f => aeval f p) (funext fun v => ?_)
  cases v with
  | none => exact h_step_hyp_13444
  | some l => rfl

theorem tot_deg_le_of_mvpoly_poly_lem_114 {k : Type} [Field k] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) : (specialise θ p).totalDegree ≤ p.totalDegree := by
  classical
  unfold specialise
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun i => d i) fun i _ => (totalDegree_pow _ _).trans ?_) (le_totalDegree hd)
  have h1 : (Option.elim i (C θ) X : MvPolynomial (Fin (r + 1)) k).totalDegree ≤ 1 := by
    cases i with
    | none => simp
    | some l => exact (totalDegree_X l).le
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ h1
    _ = d i := mul_one _

end sizes

end Corollaries.LogCotangent.WittSubspaceNs1112
