module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.PolynomialRings.LogCotangentLinearSubmoduleSumIff
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem combinatorics_graph_prop_lem_1144 {τ K : Type} [CommRing K] (y : τ → K) (c : ℤ) (hc : c.natAbs ≤ 2) :
    AlgOfSize 2 y (c : K) := by
  refine ⟨X none - C c, fun h => ?_, (mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_tot_deg_le_lem_60 c (by simpa using hc)), by simp⟩
  have := congrArg (eval fun _ => c + 1) h
  simp at this

private theorem artin_galois_mem_of_mvpoly_poly_lem_90 {σ K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) (w : σ → K)
    (hw : ∀ i, w i ∈ F) (P : MvPolynomial σ ℤ) : aeval w P ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem sum_exists_lem {G : ℕ → ℕ} (hG : PolynomialRingsNs10.WittSubspaceStruct6 G) (hG' : CoreArithmeticNs3170 G) {κ τ Ω₁ : Type} [Fintype κ]
    [Fintype τ] [Field Ω₁] [CharZero Ω₁] (u : κ → Ω₁) {y : τ → Ω₁} (hy : AlgebraicIndependent ℚ y) {m : ℕ}
    (hcard : Fintype.card κ + Fintype.card τ ≤ m) (hsize : ∀ j, AlgOfSize m y (u j)) :
    ∃ T₀ : Finset κ, AlgebraicIndependent ℚ (fun t : T₀ => u t) ∧
      (∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j)) ∧
      ∀ j, AlgOfSize (G m) (fun t : T₀ => u t) (u j) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset κ => AlgebraicIndepOn ℚ u (T : Set κ))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ u (T : Set κ) := (Finset.mem_filter.1 hT).2
  have halg : ∀ j ∉ T, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun t : T => u t)) (u j) := by
    intro j hj
    by_contra matrix_linear_mem_lem_1702
    have h_mem_hyp_2722 : AlgebraicIndepOn ℚ u (insert j (T : Set κ)) := hTi.insert (by rwa [Set.image_eq_range])
    have := hmax (insert j T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h_mem_hyp_2722⟩)
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  refine ⟨T, hTi, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j ∈ T
    · exact isAlgebraic_algebraMap
        (⟨u j, IntermediateField.subset_adjoin ℚ _ ⟨⟨j, hj⟩, rfl⟩⟩ :
          IntermediateField.adjoin ℚ (Set.range fun t : T => u t))
    · exact (halg j hj).tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
  · by_cases hj : j ∈ T
    · refine ⟨X none - X (some ⟨j, hj⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
      exact ((mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_inj_le_lem_8 _)).mono (hG'.witt_subspace_le_lem_236 m |>.trans' (by omega))
    · refine hG { K := Ω₁, τ := τ, y := y, indep := hy } m (Option T) _
        ⟨show Fintype.card τ ≤ m by omega, ?_, fun o => ?_⟩ fun hind => ?_
      · have h2 : T ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hj (h ▸ Finset.mem_univ j)⟩
        have := Finset.card_lt_card h2
        rw [Finset.card_univ] at this
        simp only [Fintype.card_option, Fintype.card_coe]
        omega
      · rcases o with _ | t
        · exact hsize j
        · exact hsize t
      · exact (AlgebraicIndependent.option_iff.1 hind).2 (halg j hj)

private theorem polynomial_rings_eq_lem_2502 (S : MatrixLinearNs708) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (hind : AlgebraicIndependent ℚ (fun t : T₀ => u t)) (t : T₀) :
    ∃ D : Derivation S.E Ω₁ Ω₁, (∀ t' : T₀, D (u t') = if t = t' then 1 else 0) ∧ ∀ x ∈ gen u, D x ∈ gen u := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hF : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have h_step_hyp_38500 : AlgebraicIndependent ℚ (fun t : T₀ => (⟨u t, hF t⟩ : gen u)) :=
    AlgebraicIndependent.of_comp (gen u).val hind
  obtain ⟨D₀, h_eq_hyp_3386⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_168 (K := gen u) h_step_hyp_38500
    fun t' => if t = t' then (1 : gen u) else 0
  obtain ⟨D, hD⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := Ω₁) D₀
  have hE : ∀ e : S.E, D (algebraMap S.E Ω₁ e) = 0 := fun e =>
    MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 D (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem D hE
  refine ⟨v, fun t' => ?_, fun x hx => ?_⟩
  · rw [core_arithmetic_eq_lem_15176]
    have h := hD ⟨u t', hF t'⟩
    rw [h_eq_hyp_3386] at h
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    split_ifs <;> simp
  · rw [core_arithmetic_eq_lem_15176]
    have h := hD ⟨x, hx⟩
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    exact (D₀ _).2

private theorem sum_mem_lem_590 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (s : Finset ι)
    (c : ι → A) (D : ι → Derivation R A A) (x : A) : (∑ t ∈ s, c t • D t) x = ∑ t ∈ s, c t * D t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem sum_eq_lem_1888 (S : MatrixLinearNs708) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (halg : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j))
    (PolynomialRingsNs280 : T₀ → Derivation S.E Ω₁ Ω₁) (h_step_hyp_24056 : ∀ t t' : T₀, PolynomialRingsNs280 t (u t') = if t = t' then 1 else 0)
    (D : Derivation S.E Ω₁ Ω₁) (j : κ) : D (u j) = ∑ t : T₀, D (u t) * PolynomialRingsNs280 t (u j) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h := MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 ((D - ∑ t : T₀, D (u t) • PolynomialRingsNs280 t).restrictScalars ℚ)
    (S := Set.range fun t : T₀ => u t) ?_ (halg j)
  · rw [Derivation.coe_restrictScalars, Derivation.sub_apply, sum_mem_lem_590, sub_eq_zero] at h
    exact h
  · rintro _ ⟨t', rfl⟩
    rw [Derivation.coe_restrictScalars, Derivation.sub_apply, sum_mem_lem_590, sub_eq_zero]
    simp [h_step_hyp_24056]

private theorem sum_eq_of_mvpoly_poly_lem_36 (S : MatrixLinearNs708) {g : ℕ} {θ : S.k} (hc : ∀ a b l, Sized2 g θ (S.ω.c a b l))
    (hr : S.r + 1 ≤ g) (h_le_hyp_10964 : S.ω.g ≤ g) {κ Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] (u : κ → Ω₁) (h_step_hyp_3510 : κ)
    (h_step_hyp_32970 : u h_step_hyp_3510 = algebraMap S.k Ω₁ θ) {p : ℕ} (h_step_hyp_4760 : Fin p → Fin S.ω.g → κ) (o : Fin (S.r + 1))
    (sl : Fin (S.r + 1) → κ) (b : Fin p) :
    ∃ P : MvPolynomial (κ ⊕ κ) ℤ, Bounded2 (3 * g + 3) P ∧ ∀ d : κ → Ω₁,
      ∑ a, u (h_step_hyp_4760 b a) * ∑ l, aeval (fun l => u (sl l)) (S.ω.c a o l) * d (sl l) = aeval (Sum.elim u d) P := by
  classical
  choose q hq h_step_hyp_14030 using hc
  let f : Option (Fin (S.r + 1)) → κ ⊕ κ := fun o' => o'.elim (Sum.inl h_step_hyp_3510) fun l => Sum.inl (sl l)
  refine ⟨∑ a, X (Sum.inl (h_step_hyp_4760 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)), ?_, fun d => ?_⟩
  · have h1 : ∀ a, Bounded2 (1 + (g + 1 + (S.r + 1)))
        (X (Sum.inl (h_step_hyp_4760 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)) : MvPolynomial (κ ⊕ κ) ℤ) := by
      intro a
      have := Bounded2.core_arithmetic_prop_lem_8 Finset.univ (fun l => rename f (q a o l) * X (Sum.inr (sl l)))
        fun l _ => ((hq a o l).rename f).mul (mvpoly_poly_inj_le_lem_8 _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact (mvpoly_poly_inj_le_lem_8 _).mul this
    have := Bounded2.core_arithmetic_prop_lem_8 Finset.univ _ fun a _ => h1 a
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.mono (by omega)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← h_step_hyp_14030 a o l, GeneratedCotangent.polynomial_rings_eq_of_mvpoly_poly_lem_426 θ (q a o l) (Sum.elim u d ∘ f) (by simp [f, h_step_hyp_32970])]
    rfl

theorem artin_galois_prop_of_card_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {κ τ : Type} [Fintype κ] [Fintype τ] (u : κ → Ω₁) (y : τ → Ω₁)
    (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hgm : g ≤ m) (hcard : Fintype.card κ + Fintype.card τ ≤ m)
    (hsize : ∀ j, AlgOfSize m y (u j)) (h_step_hyp_3510 : κ) (h_step_hyp_32970 : u h_step_hyp_3510 = algebraMap S.k Ω₁ θ) {n p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (h_step_hyp_4760 : Fin p → Fin S.ω.g → κ)
    (h_step_hyp_6090 : ∀ b a, u (h_step_hyp_4760 b a) = algebraMap S.E Ω₁ (lam b a)) (o : Fin (S.r + 1))
    (ArtinGaloisNs1088 : Fin n → S.G.CoreArithmeticNs62 Ω₁) (artinGaloisDef_450 : Fin n → Fin (S.r + 1) → κ)
    (h_step_hyp_29500 : ∀ i, (ArtinGaloisNs1088 i).ConvexMeasureNs74 fun l => u (artinGaloisDef_450 i l)) (ho : ∀ i, S.ω.IsAbelianHeightsEqZeroPred8 o fun l => u (artinGaloisDef_450 i l)) :
    ∃ (q : ℕ) (e : Fin q → Fin n × Fin p → Ω₁) (h_step_hyp_18852 : Fin q → Fin n × Fin p),
      (∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ib.1) a)) ∧
      (∀ t t', e t (h_step_hyp_18852 t') = if t = t' then 1 else 0) ∧
      (∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ib.1) a), v = ∑ t, v (h_step_hyp_18852 t) • e t) ∧
      ∀ t ib, ∃ A B : MvPolynomial κ ℤ, Bounded2 (G^[20] m) A ∧ Bounded2 (G^[20] m) B ∧ aeval u B ≠ 0 ∧
        aeval u B * e t ib = aeval u A := by
  classical
  obtain ⟨-, h_step_hyp_56674, h_step_hyp_33998, -, h_step_hyp_23118, -, -, h_step_hyp_12012, -⟩ := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨T₀, hind, halg, log_height_finrank_log_le_lem_8⟩ := sum_exists_lem h_step_hyp_33998 hG u hy hcard hsize
  choose PolynomialRingsNs280 h_step_hyp_24056 h_step_hyp_16616 using polynomial_rings_eq_lem_2502 S u hind
  have hT₀ : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by omega)
  let B : ArtinGaloisNs758 := { K := Ω₁, τ := T₀, y := fun t : T₀ => u t, indep := hind }
  set vec : Derivation S.E Ω₁ Ω₁ → Fin n × Fin p → Ω₁ :=
    fun D ib => ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ib.1) a
  have h_step_hyp_1538 : ∀ D ib, vec D ib = ∑ a, u (h_step_hyp_4760 ib.2 a) *
      ∑ l, aeval (fun l => u (artinGaloisDef_450 ib.1 l)) (S.ω.c a o l) * D (u (artinGaloisDef_450 ib.1 l)) := by
    intro D ib
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ArtinGaloisNs1502.CoreArithmeticProdNs.artin_galois_eq_lem_7614 S (h_step_hyp_29500 ib.1) (ho ib.1) D a, Algebra.smul_def, h_step_hyp_6090]
    rfl
  have h_step_hyp_57016 : ∀ D, vec D = ∑ t : T₀, D (u t) • vec (PolynomialRingsNs280 t) := by
    intro D
    funext ib
    rw [Finset.sum_apply, h_step_hyp_1538]
    simp only [Pi.smul_apply, smul_eq_mul, h_step_hyp_1538]
    calc ∑ a, u (h_step_hyp_4760 ib.2 a) * ∑ l, aeval (fun l => u (artinGaloisDef_450 ib.1 l)) (S.ω.c a o l) * D (u (artinGaloisDef_450 ib.1 l))
        = ∑ a, u (h_step_hyp_4760 ib.2 a) * ∑ l, aeval (fun l => u (artinGaloisDef_450 ib.1 l)) (S.ω.c a o l) *
            ∑ t : T₀, D (u t) * PolynomialRingsNs280 t (u (artinGaloisDef_450 ib.1 l)) := by
          refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
          rw [sum_eq_lem_1888 S u halg PolynomialRingsNs280 h_step_hyp_24056 D]
      _ = _ := by
          simp only [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_mem_hyp_2074 : Submodule.span Ω₁ (Set.range vec) = Submodule.span Ω₁ (Set.range fun t : T₀ => vec (PolynomialRingsNs280 t)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.range_subset_iff.2 fun t => ⟨PolynomialRingsNs280 t, rfl⟩))
    rintro _ ⟨D, rfl⟩
    rw [h_step_hyp_57016 D]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have h_eq_zero_hyp_76 : ∀ j, AlgOfSize (G (G m)) B.y (u j) := fun j => (log_height_finrank_log_le_lem_8 j).mono (hG.core_arithmetic_le_lem_36 _).le
  have h_step_hyp_59170 : ∀ (t : T₀) j, AlgOfSize (G (G m)) B.y (PolynomialRingsNs280 t (u j)) := by
    intro t j
    refine h_step_hyp_12012 B (G m) ((PolynomialRingsNs280 t).restrictScalars ℚ) (u j) ⟨hT₀.trans (hG.core_arithmetic_le_lem_262 1 m), hT₀.trans (hG.core_arithmetic_le_lem_262 1 m),
      fun s => ?_⟩ (log_height_finrank_log_le_lem_8 j)
    have h2 : 2 ≤ G m := (hG.witt_subspace_le_lem_236 m).trans' (by omega)
    change AlgOfSize (G m) B.y (PolynomialRingsNs280 t (u s))
    rw [h_step_hyp_24056]
    split_ifs
    · exact (by simpa using combinatorics_graph_prop_lem_1144 B.y 1 (by norm_num) : AlgOfSize 2 B.y (1 : Ω₁)).mono h2
    · exact (by simpa using combinatorics_graph_prop_lem_1144 B.y 0 (by norm_num) : AlgOfSize 2 B.y (0 : Ω₁)).mono h2
  have hW : ∀ (t : T₀) ib, vec (PolynomialRingsNs280 t) ib ∈ gen u ∧ AlgOfSize (G^[3] m) B.y (vec (PolynomialRingsNs280 t) ib) := by
    intro t ib
    obtain ⟨P, hP, hPe⟩ := sum_eq_of_mvpoly_poly_lem_36 S hD.2.2.2.2.2.2.2 hD.2.2.2.1 hD.2.2.2.2.2.1 u h_step_hyp_3510 h_step_hyp_32970 h_step_hyp_4760 o
      (artinGaloisDef_450 ib.1) ib.2
    have hx : vec (PolynomialRingsNs280 t) ib = aeval (Sum.elim u fun j => PolynomialRingsNs280 t (u j)) P := (h_step_hyp_1538 (PolynomialRingsNs280 t) ib).trans (hPe fun j => PolynomialRingsNs280 t (u j))
    have hmem : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
    refine ⟨hx ▸ artin_galois_mem_of_mvpoly_poly_lem_90 _ _ (fun i => ?_) P, ?_⟩
    · rcases i with j | j
      · exact hmem j
      · exact h_step_hyp_16616 t _ (hmem j)
    · have hPb : Bounded2 (G (G m)) P := hP.mono (by
        have h1 := hG.2 m
        have h2 : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : G m ≤ G (G m) := (hG.core_arithmetic_le_lem_36 _).le
        nlinarith)
      rw [hx, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      refine (h_step_hyp_56674 B (G (G m)) (κ ⊕ κ)).1 (Sum.elim u fun j => PolynomialRingsNs280 t (u j)) _ (fun i => ?_) ⟨P, 1, hPb, mvpoly_poly_eq_lem_34 _, by simp, by simp⟩
      rcases i with j | j
      · exact h_eq_zero_hyp_76 j
      · exact h_step_hyp_59170 t j
  let e' : Fin (Fintype.card (Fin n × Fin p)) ≃ Fin n × Fin p := (Fintype.equivFin _).symm
  let W : T₀ → Fin (Fintype.card (Fin n × Fin p)) → Ω₁ := fun t k => vec (PolynomialRingsNs280 t) (e' k)
  obtain ⟨q, e, σ, he, hδ, mvpoly_poly_submodule_exists_lem_6⟩ := MatrixLinearNs1930.submodule_exists_lem_8 (Submodule.span Ω₁ (Set.range W))
  obtain ⟨-, core_arithmetic_eq_lem_4516⟩ := ArtinGaloisNs1502.matrix_linear_prop_of_submodule_card_lem_4 hT.1 hG hind (m := G^[3] m) (gen u) W
    (hT₀.trans (hG.core_arithmetic_le_lem_262 3 m)) (fun t k => hW t (e' k)) e σ he hδ mvpoly_poly_submodule_exists_lem_6
  let PolynomialRingsNs1076 : (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) →ₗ[Ω₁] (Fin n × Fin p → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'.symm
  let IsNcardAbsEqZeroPred : (Fin n × Fin p → Ω₁) →ₗ[Ω₁] (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'
  have h_submodule_eq_hyp_2 : (Submodule.span Ω₁ (Set.range W)).map PolynomialRingsNs1076 = Submodule.span Ω₁ (Set.range vec) := by
    rw [h_mem_hyp_2074, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext t ib
    simp [PolynomialRingsNs1076, W, LinearMap.funLeft_apply]
  have h_submodule_eq_hyp_20 : (Submodule.span Ω₁ (Set.range vec)).map IsNcardAbsEqZeroPred = Submodule.span Ω₁ (Set.range W) := by
    rw [h_mem_hyp_2074, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨q, fun s => PolynomialRingsNs1076 (e s), fun s => e' (σ s), fun s => ?_, fun s s' => ?_, fun v core_arithmetic_eq_lem_15176 => ?_, fun s ib => ?_⟩
  · rw [← h_submodule_eq_hyp_2]
    exact Submodule.mem_map_of_mem (he s)
  · simpa [PolynomialRingsNs1076, LinearMap.funLeft_apply] using hδ s s'
  · have hv' : IsNcardAbsEqZeroPred v ∈ Submodule.span Ω₁ (Set.range W) := h_submodule_eq_hyp_20 ▸ Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176
    funext ib
    have := congrFun (mvpoly_poly_submodule_exists_lem_6 _ hv') (e'.symm ib)
    simpa [IsNcardAbsEqZeroPred, PolynomialRingsNs1076, LinearMap.funLeft_apply, Finset.sum_apply] using this
  · obtain ⟨hmem, hs⟩ := core_arithmetic_eq_lem_4516 s (e'.symm ib)
    rw [← Function.iterate_add_apply] at hs
    obtain ⟨A, B', hA, hB, hB0, hAB⟩ := h_step_hyp_23118 B (G^[3 + 3] m) κ u _
      ⟨hT₀.trans (hG.core_arithmetic_le_lem_262 _ m), (Nat.le_of_add_right_le hcard).trans (hG.core_arithmetic_le_lem_262 _ m),
        fun j => (log_height_finrank_log_le_lem_8 j).mono (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)⟩ hs hmem
    have hb : G (G^[3 + 3] m) ≤ G^[20] m := by
      rw [← Function.iterate_succ_apply' G]
      exact hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    exact ⟨A, B', hA.mono hb, hB.mono hb, hB0, hAB⟩

end Corollaries.LogCotangent.MatrixLinearNs1844
