module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.MatrixLinear.MatrixLinearNs2712MatrixLinearEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open AbcStatement Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (norm_iff_lem)
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, he⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X_same]
    simpa using Nat.one_le_two_pow

private theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y 1 := by
  classical
  have coeff_ne_zero_of_val_lem : (Finsupp.single (none : Option τ) 1) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  set P : MvPolynomial (Option τ) ℤ := MvPolynomial.X none - 1 with hP
  have hc : ∀ a, P.coeff a = (if Finsupp.single none 1 = a then 1 else 0) - if 0 = a then 1 else 0 :=
    fun a => by rw [hP, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
  refine ⟨P, fun h => ?_, ⟨?_, ?_⟩, by simp [hP]⟩
  · have h0 := hc 0
    rw [h, if_neg coeff_ne_zero_of_val_lem, if_pos rfl] at h0
    simp at h0
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]
    simpa using hg
  · calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (P.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset fun a ha => ?_
          rw [MvPolynomial.mem_support_iff, hc] at ha
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          push_neg at h
          rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
          exact ha (sub_self 0)
      _ = 2 := by
          rw [Finset.sum_pair coeff_ne_zero_of_val_lem, hc, hc, if_pos rfl, if_neg coeff_ne_zero_of_val_lem.symm, if_neg coeff_ne_zero_of_val_lem, if_pos rfl]
          norm_num
      _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem matrix_linear_prop_lem_824 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) (p : Prop)
    [Decidable p] : AlgOfSize g y (if p then 1 else 0) := by
  split_ifs
  exacts [polynomial_rings_prop_lem_778 y hg, matrix_linear_le_lem_1434 y hg]

private theorem card_le_lem_1130 {X : ComplexAnalyticNs64} {g : ℕ} (h : X.PolynomialRingsNs10 g) : X.s ≤ g :=
  le_trans (Nat.le_add_left _ _) h.card_le

private theorem submodule_eq_zero_lem_4 {X : ComplexAnalyticNs64} {g : ℕ} (h : X.PolynomialRingsNs10 g) (i : Fin X.s) : 1 ≤ g :=
  (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne').trans (card_le_lem_1130 h)

private theorem submodule_mem_lem_320 (expansion : SumStruct56) (X : ComplexAnalyticNs64) {E : Derivation ℚ X.K X.K}
    (hE : ∀ x ∈ X.κ, E x = 0) : E ∈ Submodule.span X.K (Set.range X.D) := by
  rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ E hE]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem lin_indep_prop_lem_78 (X : ComplexAnalyticNs64) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun E : Derivation ℚ X.K X.K => E (X.T i)) hc
  simpa [sum_mem_lem_792, X.dual] using h

private theorem polynomial_rings_eq_lem_764 (X : ComplexAnalyticNs64) {g : ℕ} (hX : X.PolynomialRingsNs10 g) : X.MatrixLinearNs220 g X.D :=
  ⟨X.vertical, lin_indep_prop_lem_78 X, fun a i => by
    rw [X.dual]
    exact matrix_linear_prop_lem_824 _ (submodule_eq_zero_lem_4 hX i) _⟩

private theorem MatrixDetLinIndepStruct2 (expansion : SumStruct56) (X : ComplexAnalyticNs64) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (h_mem_hyp_1530 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (core_arithmetic_eq_lem_15176 : LinearIndependent X.K v) :
    ∃ (μ : Type) (_ : Fintype μ) (ι : μ → Fin X.s), LinearIndependent X.K (Sum.elim v (X.D ∘ ι)) ∧
      Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) = Submodule.span X.K (Set.range X.D) := by
  classical
  have hs : LinearIndepOn X.K id (Set.range v) := core_arithmetic_eq_lem_15176.linearIndepOn_id
  have hst : Set.range v ⊆ Set.range v ∪ Set.range X.D := Set.subset_union_left
  have hbt := hs.extend_subset hst
  have hvb := hs.subset_extend hst
  have val_prod_le_lem_4 := hs.subset_span_extend hst
  have h_eq_hyp_1432 := hs.linearIndepOn_extend hst
  set b := hs.extend hst
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range X.D)).subset (Set.sdiff_subset.trans hbt)
  have h_le_hyp_3840 : Set.range v ∪ Set.range X.D ⊆ Submodule.span X.K (Set.range X.D) := by
    rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
    · exact submodule_mem_lem_320 expansion X (h_mem_hyp_1530 a)
    · exact Submodule.subset_span ⟨l, rfl⟩
  let d : ↥(b \ Set.range v) → Derivation ℚ X.K X.K := fun x => x.1
  have h_le_hyp_12744 : ∀ x : ↥(b \ Set.range v), ∃ l, X.D l = x.1 := fun x => by
    rcases hbt x.2.1 with h | h
    · exact absurd h x.2.2
    · exact h
  choose ι hι using h_le_hyp_12744
  have h_step_hyp_45606 : X.D ∘ ι = d := funext hι
  have hrange : b ⊆ Set.range (Sum.elim v d) := by
    intro y hy
    by_cases h : y ∈ Set.range v
    · obtain ⟨a, rfl⟩ := h
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr ⟨y, hy, h⟩, rfl⟩
  have hsub : Set.range (Sum.elim v d) ⊆ b := by
    rintro _ ⟨k | x, rfl⟩
    · exact hvb ⟨k, rfl⟩
    · exact x.2.1
  have hinj : Function.Injective (Sum.elim v d) := by
    rintro (a | x) (a' | x') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (core_arithmetic_eq_lem_15176.injective h)
    · exact absurd ⟨a, h⟩ x'.2.2
    · exact absurd ⟨a', h.symm⟩ x.2.2
    · exact congrArg _ (Subtype.ext h)
  have hli : LinearIndependent X.K (Sum.elim v d) :=
    h_eq_hyp_1432.comp (fun k => (⟨Sum.elim v d k, hsub ⟨k, rfl⟩⟩ : b)) fun k k' h => hinj (congrArg Subtype.val h)
  have hmem : ∀ k, Sum.elim v d k ∈ Submodule.span X.K (Set.range X.D) := fun k => h_le_hyp_3840 (hbt (hsub ⟨k, rfl⟩))
  refine ⟨↥(b \ Set.range v), hfin.fintype, ι, ?_, ?_⟩ <;> rw [h_step_hyp_45606]
  · exact hli
  · refine le_antisymm ?_ ?_
    · exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hmem k)
    · rw [Submodule.span_le]
      intro y hy
      exact Submodule.span_mono hrange (val_prod_le_lem_4 (Or.inr hy))

private theorem matrix_linear_eq_zero_of_lin_indep_submodule_lem (expansion : SumStruct56) (X : ComplexAnalyticNs64) {K' : Type} [Field K']
    (j : X.K →+* K') {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → Derivation ℚ X.K X.K)
    (hu : LinearIndependent X.K u) (hκ : ∀ k, ∀ x ∈ X.κ, u k x = 0)
    (h_mem_hyp_2074 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range X.D)) (g : κ → K')
    (hg : ∀ x, ∑ k, g k * j (u k x) = 0) : g = 0 := by
  have hD : ∀ l, ∃ c : κ → X.K, ∑ k, c k • u k = X.D l := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun, h_mem_hyp_2074]
    exact Submodule.subset_span ⟨l, rfl⟩
  choose F hF using hD
  have matrix_linear_eq_lem_5150 : ∀ k, u k = ∑ m, u k (X.T m) • X.D m := fun k =>
    expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (u k) (hκ k)
  have key : ∀ k i, ∑ m, u k (X.T m) * F m i = if k = i then 1 else 0 := by
    intro k
    have h2 : ∑ i, (∑ m, u k (X.T m) * F m i) • u i = u k := by
      conv_rhs => rw [matrix_linear_eq_lem_5150 k]
      simp only [← hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h1 : ∑ i, ((∑ m, u k (X.T m) * F m i) - if k = i then 1 else 0) • u i = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, h2, ite_smul]
    intro i
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hu _ h1 i)
  funext k
  calc g k = ∑ i, g i * j (∑ m, u i (X.T m) * F m k) := by simp [key, apply_ite j]
    _ = ∑ m, (∑ i, g i * j (u i (X.T m))) * j (F m k) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hg]

variable {X X' : ComplexAnalyticNs64} (ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X')

private theorem sum_eq_lem_718 (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (E : Derivation ℚ X'.K X'.K)
    (hE : ∀ x ∈ X'.κ, E x = 0) (x : X.K) : E (ε.j x) = ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l x) := by
  let _ : Algebra X.K X'.K := ε.j.toAlgebra
  let f : X.K →ₗ[ℚ] X'.K := E.toLinearMap.comp ε.j.toRatAlgHom.toLinearMap -
    ∑ l, E (X'.T (ε.e l)) • ε.j.toRatAlgHom.toLinearMap.comp (X.D l).toLinearMap
  have hf : ∀ y, f y = E (ε.j y) - ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l y) := fun y => by simp [f]
  let F : Derivation ℚ X.K X'.K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul,
      Derivation.leibniz]
    have hs : ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l (a * b)) =
        ε.j a * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l b) + ε.j b * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := ext X.K X.κ X'.K (Fin X.s) X.T X.basis F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ X.K X'.K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · rw [hF0, hf, hE _ (ε.const y hy)]
    simp [X.vertical _ y hy]
  · rw [hF0, hf, ← ε.coord]
    simp [X.dual, apply_ite, Finset.sum_ite_eq']

private theorem matrix_linear_eq_lem_8646 (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (l : Fin X.s) (y : X.K) :
    X'.D (ε.e l) (ε.j y) = ε.j (X.D l y) := by
  rw [sum_eq_lem_718 ε ext _ (X'.vertical _) y]
  simp [X'.dual]

private theorem matrix_linear_eq_zero_lem_524 (ext : MatrixLinearNs2526.PolynomialRingsStruct226) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) (y : X.K) :
    X'.D i (ε.j y) = 0 := by
  rw [sum_eq_lem_718 ε ext _ (X'.vertical _) y]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (Ne.symm (hi m)), zero_mul]

private def lift (u : Derivation ℚ X.K X.K) : Derivation ℚ X'.K X'.K :=
  ∑ l, ε.j (u (X.T l)) • X'.D (ε.e l)

private theorem witt_subspace_eq_lem_16 (u : Derivation ℚ X.K X.K) (x : X'.K) :
    lift ε u x = ∑ l, ε.j (u (X.T l)) * X'.D (ε.e l) x := by
  simp only [lift, sum_mem_lem_792, Derivation.smul_apply, smul_eq_mul]

private theorem matrix_linear_eq_zero_lem_592 (u : Derivation ℚ X.K X.K) : ∀ x ∈ X'.κ, lift ε u x = 0 := fun x hx => by
  rw [witt_subspace_eq_lem_16]
  simp [X'.vertical _ x hx]

private theorem matrix_eq_lem_4 (expansion : SumStruct56) (ext : MatrixLinearNs2526.PolynomialRingsStruct226) {u : Derivation ℚ X.K X.K}
    (hu : ∀ x ∈ X.κ, u x = 0) (y : X.K) : lift ε u (ε.j y) = ε.j (u y) := by
  rw [witt_subspace_eq_lem_16]
  simp_rw [matrix_linear_eq_lem_8646 ε ext]
  conv_rhs => rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i z hz => X.vertical i z hz, X.dual⟩ u hu]
  simp [map_sum]

private theorem matrix_linear_eq_zero_lem_1514 (u : Derivation ℚ X.K X.K) (l : Fin X.s) :
    lift ε u (X'.T (ε.e l)) = ε.j (u (X.T l)) := by
  rw [witt_subspace_eq_lem_16]
  simp [X'.dual]

private theorem matrix_linear_eq_zero_lem_694 (u : Derivation ℚ X.K X.K) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) :
    lift ε u (X'.T i) = 0 := by
  rw [witt_subspace_eq_lem_16]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (hi m), mul_zero]

private theorem submodule_ne_lem_4 (expansion : SumStruct56) {E : Derivation ℚ X'.K X'.K}
    (hE : ∀ x ∈ X'.κ, E x = 0) (h0 : ∀ m, E (X'.T (ε.e m)) = 0) :
    E ∈ Submodule.span X'.K (Set.range fun i : {i : Fin X'.s // ∀ l, ε.e l ≠ i} => X'.D i.1) := by
  rw [expansion X'.K X'.κ X'.s X'.T X'.D X'.basis ⟨fun i x hx => X'.vertical i x hx, X'.dual⟩ E hE]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : ∃ l, ε.e l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · push_neg at hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

private theorem padic_norm_prime_abs_lt_lem (w : Option Nat.Primes) : padicNormAbsPrimeDef w 1 = 1 := by
  cases w <;> simp [padicNormAbsPrimeDef]

private theorem log_height_le_lem_50 (x : ℚ) : 0 ≤ ht x := by
  unfold AbcStatement.ht
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Height.zero_le_logHeight₁ x

private theorem matrix_linear_prop_lem_1478 {Y : ComplexAnalyticNs64} {g e e' : ℕ} {J : ℝ} (h : Y.SchemesCurvesNs180 g e J) (he : e' ≤ e) :
    Y.SchemesCurvesNs180 g e' J := by
  obtain ⟨hs, hT, ⟨matrix_eq_zero_lem_168, hc⟩, hgen⟩ := h
  refine ⟨hs, hT, ⟨le_trans (by exact_mod_cast he) matrix_eq_zero_lem_168, fun k => le_trans ?_ (hc k)⟩,
    fun f hf => hgen f (artin_galois_prop_lem_3028 hf he)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (log_height_le_lem_50 _)

private abbrev MatrixLinearStruct266 : Type := {i : Fin X'.s // ∀ l, ε.e l ≠ i}

private def matrixLinearDef_1598 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ MatrixLinearStruct266 ε → Derivation ℚ X'.K X'.K :=
  Sum.elim (fun a => lift ε (v a)) fun i => X'.D i.1

private def matrixLinearDef_846 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) {μ : Type} (ι : μ → Fin X.s) :
    (Fin r ⊕ MatrixLinearStruct266 ε) ⊕ μ → Derivation ℚ X'.K X'.K :=
  Sum.elim (matrixLinearDef_1598 ε v) fun b => X'.D (ε.e (ι b))

omit ε in
theorem matrix_linear_eq_lem_13800 : IsMatrixLinearEqPred2004 := by
  intro expansion ext val_fld_5104 G G' hGG' witt_subspace_eq_of_mvpoly_poly_lem_350 IsAbsProdExistsPred4 val_fld_2906 quotient X X' ε E Φ Φ' r r' g g' v v' J hgg' h_step_hyp_61424
    h_le_hyp_11940 hΦ h_step_hyp_48670 h_mem_hyp_1876 core_arithmetic_eq_lem_15176 hv' hP
  classical
  have hG : CoreArithmeticNs3170 G := hGG'.1
  have h_le_hyp_14222 : ∀ b, G b ≤ G' b := fun b => hGG'.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hX : X.SchemesCurvesNs180 g (G g) J := matrix_linear_prop_lem_1478 h_step_hyp_61424 (h_le_hyp_14222 g)
  have hX' : X'.SchemesCurvesNs180 g' (G g') J := matrix_linear_prop_lem_1478 h_le_hyp_11940 (h_le_hyp_14222 g')
  obtain ⟨μ, _, ι, hli, h_mem_hyp_2074⟩ := MatrixDetLinIndepStruct2 expansion X core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.1
  have h_mem_hyp_662 : ∀ k, ∀ x ∈ X.κ, Sum.elim v (X.D ∘ ι) k x = 0 := by
    rintro (a | b)
    exacts [core_arithmetic_eq_lem_15176.1 a, X.vertical _]
  have h_step_hyp_16524 : X.MatrixLinearNs220 g (Sum.elim v (X.D ∘ ι)) := ⟨h_mem_hyp_662, hli, by
    rintro (a | b) i
    · exact core_arithmetic_eq_lem_15176.2.2 a i
    · show AlgOfSize g X.y (X.D (ι b) (X.T i))
      rw [X.dual]
      exact matrix_linear_prop_lem_824 _ (submodule_eq_zero_lem_4 hX.1 i) _⟩
  have hlm : ∀ a y, lift ε (v a) (ε.j y) = ε.j (v a y) := fun a y => matrix_eq_lem_4 ε expansion ext (core_arithmetic_eq_lem_15176.1 a) y
  have f1 : ∀ a y, matrixLinearDef_846 ε v ι (.inl (.inl a)) (ε.j y) = ε.j (v a y) := hlm
  have f2 : ∀ (i : MatrixLinearStruct266 ε) y, matrixLinearDef_846 ε v ι (.inl (.inr i)) (ε.j y) = 0 := fun i y =>
    matrix_linear_eq_zero_lem_524 ε ext i.2 y
  have linear_recurrence_eq_lem_228 : ∀ b y, matrixLinearDef_846 ε v ι (.inr b) (ε.j y) = ε.j (X.D (ι b) y) := fun b y =>
    matrix_linear_eq_lem_8646 ε ext (ι b) y
  have h_mem_hyp_3612 : ∀ k, ∀ x ∈ X'.κ, matrixLinearDef_846 ε v ι k x = 0 := by
    rintro ((a | i) | b)
    exacts [matrix_linear_eq_zero_lem_592 ε _, X'.vertical _, X'.vertical _]
  have h_lin_indep_hyp_126 : LinearIndependent X'.K (matrixLinearDef_846 ε v ι) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnew : ∀ i : MatrixLinearStruct266 ε, c (.inl (.inr i)) = 0 := by
      intro i
      have e1 : ∀ a, matrixLinearDef_846 ε v ι (.inl (.inl a)) (X'.T i.1) = 0 := fun a => matrix_linear_eq_zero_lem_694 ε (v a) i.2
      have e2 : ∀ k : MatrixLinearStruct266 ε, matrixLinearDef_846 ε v ι (.inl (.inr k)) (X'.T i.1) = if k = i then 1 else 0 :=
        fun k => by
          show X'.D k.1 (X'.T i.1) = _
          rw [X'.dual]
          simp [Subtype.ext_iff]
      have matrix_linear_eq_lem_9940 : ∀ b, matrixLinearDef_846 ε v ι (.inr b) (X'.T i.1) = 0 := fun b => by
        show X'.D (ε.e (ι b)) (X'.T i.1) = 0
        rw [X'.dual, if_neg (i.2 (ι b))]
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (X'.T i.1)) hc
      simpa [sum_mem_lem_792, Fintype.sum_sum_type, e1, e2, matrix_linear_eq_lem_9940] using h
    have h_prod_mem_hyp_4 : (Sum.elim (fun a => c (.inl (.inl a))) fun b => c (.inr b) : Fin r ⊕ μ → X'.K) = 0 := by
      refine matrix_linear_eq_zero_of_lin_indep_submodule_lem expansion X ε.j _ hli h_mem_hyp_662 h_mem_hyp_2074 _ fun y => ?_
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (ε.j y)) hc
      simp only [Fintype.sum_sum_type, Derivation.add_apply, sum_mem_lem_792, Derivation.smul_apply,
        smul_eq_mul, Derivation.zero_apply] at h
      have linear_recurrence_eq_lem_486 : ∑ a, c (.inl (.inl a)) * matrixLinearDef_846 ε v ι (.inl (.inl a)) (ε.j y) =
          ∑ a, c (.inl (.inl a)) * ε.j (v a y) := Finset.sum_congr rfl fun a _ => by rw [f1]
      have linear_recurrence_eq_lem_500 : ∑ i, c (.inl (.inr i)) * matrixLinearDef_846 ε v ι (.inl (.inr i)) (ε.j y) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [f2, mul_zero]
      have linear_recurrence_eq_lem_320 : ∑ b, c (.inr b) * matrixLinearDef_846 ε v ι (.inr b) (ε.j y) =
          ∑ b, c (.inr b) * ε.j (X.D (ι b) y) := Finset.sum_congr rfl fun b _ => by rw [linear_recurrence_eq_lem_228]
      rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, add_zero] at h
      rw [Fintype.sum_sum_type]
      simpa using h
    rintro ((a | i) | b)
    · exact congrFun h_prod_mem_hyp_4 (.inl a)
    · exact hnew i
    · exact congrFun h_prod_mem_hyp_4 (.inr b)
  have h_step_hyp_20716 : ∀ k i, AlgOfSize g' X'.y (matrixLinearDef_846 ε v ι k (X'.T i)) := by
    rintro ((a | k) | b) i
    · show AlgOfSize g' X'.y (lift ε (v a) (X'.T i))
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [matrix_linear_eq_zero_lem_1514]
        exact artin_galois_prop_lem_3028 (ε.size g _ (core_arithmetic_eq_lem_15176.2.2 a l)) hgg'
      · push_neg at hi
        rw [matrix_linear_eq_zero_lem_694 ε _ hi]
        exact matrix_linear_le_lem_1434 _ (submodule_eq_zero_lem_4 hX'.1 i)
    · show AlgOfSize g' X'.y (X'.D k.1 (X'.T i))
      rw [X'.dual]
      exact matrix_linear_prop_lem_824 _ (submodule_eq_zero_lem_4 hX'.1 i) _
    · show AlgOfSize g' X'.y (X'.D (ε.e (ι b)) (X'.T i))
      rw [X'.dual]
      exact matrix_linear_prop_lem_824 _ (submodule_eq_zero_lem_4 hX'.1 i) _
  have h_step_hyp_49428 : X'.MatrixLinearNs220 g' (matrixLinearDef_846 ε v ι) := ⟨h_mem_hyp_3612, h_lin_indep_hyp_126, h_step_hyp_20716⟩
  have h_step_hyp_2710 : X'.MatrixLinearNs220 g' (matrixLinearDef_1598 ε v) :=
    ⟨fun k => h_mem_hyp_3612 (.inl k), h_lin_indep_hyp_126.comp Sum.inl Sum.inl_injective, fun k => h_step_hyp_20716 (.inl k)⟩
  have hS2 : Submodule.span X'.K (Set.range v') = Submodule.span X'.K (Set.range (matrixLinearDef_1598 ε v)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a', rfl⟩
      obtain ⟨-, c, hc⟩ := (hP (v' a')).1 (Submodule.subset_span ⟨a', rfl⟩)
      have hE : v' a' - ∑ a, c a • lift ε (v a) ∈
          Submodule.span X'.K (Set.range fun i : MatrixLinearStruct266 ε => X'.D i.1) := by
        refine submodule_ne_lem_4 ε expansion (fun x hx => ?_) fun m => ?_
        · have hk : ∀ a, lift ε (v a) x = 0 := fun a => matrix_linear_eq_zero_lem_592 ε (v a) x hx
          simp [sum_mem_lem_792, hv'.1 a' x hx, hk]
        · rw [ε.coord, Derivation.sub_apply, sum_mem_lem_792, hc]
          simp [hlm]
      have hsub : Submodule.span X'.K (Set.range fun i : MatrixLinearStruct266 ε => X'.D i.1) ≤
          Submodule.span X'.K (Set.range (matrixLinearDef_1598 ε v)) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)
      have h2 : ∑ a, c a • lift ε (v a) ∈ Submodule.span X'.K (Set.range (matrixLinearDef_1598 ε v)) :=
        Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
      simpa using Submodule.add_mem _ (hsub hE) h2
    · rintro _ ⟨a | i, rfl⟩
      · refine (hP _).2 ⟨matrix_linear_eq_zero_lem_592 ε _, fun b => if b = a then 1 else 0, fun x => ?_⟩
        show lift ε (v a) (ε.j x) = _
        rw [hlm]
        simp
      · refine (hP _).2 ⟨X'.vertical _, 0, fun x => ?_⟩
        show X'.D i.1 (ε.j x) = _
        rw [matrix_linear_eq_zero_lem_524 ε ext i.2]
        simp
  have val_fld_3972 : Submodule.span X'.K (Set.range (matrixLinearDef_846 ε v ι)) = Submodule.span X'.K (Set.range X'.D) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      exact submodule_mem_lem_320 expansion X' (h_mem_hyp_3612 k)
    · rintro _ ⟨i, rfl⟩
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        have h_discr_eq_hyp_4 : X.D l ∈ Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) := by
          rw [h_mem_hyp_2074]
          exact Submodule.subset_span ⟨l, rfl⟩
        obtain ⟨F, hF⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 h_discr_eq_hyp_4
        let up : Fin r ⊕ μ → Derivation ℚ X'.K X'.K :=
          Sum.elim (fun a => matrixLinearDef_846 ε v ι (.inl (.inl a))) fun b => matrixLinearDef_846 ε v ι (.inr b)
        have mvpoly_poly_ideal_exists_lem_42 : ∀ k y, up k (ε.j y) = ε.j (Sum.elim v (X.D ∘ ι) k y) := by
          rintro (a | b) y
          exacts [f1 a y, linear_recurrence_eq_lem_228 b y]
        have h_mem_hyp_768 : ∀ k, ∀ x ∈ X'.κ, up k x = 0 := by
          rintro (a | b)
          exacts [h_mem_hyp_3612 (.inl (.inl a)), h_mem_hyp_3612 (.inr b)]
        have h_submodule_mem_hyp_52 : ∀ k, up k ∈ Submodule.span X'.K (Set.range (matrixLinearDef_846 ε v ι)) := by
          rintro (a | b)
          exacts [Submodule.subset_span ⟨.inl (.inl a), rfl⟩, Submodule.subset_span ⟨.inr b, rfl⟩]
        have hE : X'.D (ε.e l) - ∑ k, ε.j (F k) • up k ∈
            Submodule.span X'.K (Set.range fun i : MatrixLinearStruct266 ε => X'.D i.1) := by
          refine submodule_ne_lem_4 ε expansion (fun x hx => ?_) fun m => ?_
          · have hk : ∀ k, up k x = 0 := fun k => h_mem_hyp_768 k x hx
            simp [X'.vertical _ x hx, hk]
          · rw [ε.coord, Derivation.sub_apply, matrix_linear_eq_lem_8646 ε ext, sum_mem_lem_792, ← hF,
              sum_mem_lem_792]
            simp [mvpoly_poly_ideal_exists_lem_42, map_sum]
        have hsub : Submodule.span X'.K (Set.range fun i : MatrixLinearStruct266 ε => X'.D i.1) ≤
            Submodule.span X'.K (Set.range (matrixLinearDef_846 ε v ι)) :=
          Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl (.inr i), rfl⟩)
        have h2 : ∑ k, ε.j (F k) • up k ∈ Submodule.span X'.K (Set.range (matrixLinearDef_846 ε v ι)) :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h_submodule_mem_hyp_52 k)
        simpa using Submodule.add_mem _ (hsub hE) h2
      · push_neg at hi
        exact Submodule.subset_span ⟨.inl (.inr ⟨i, hi⟩), rfl⟩
  obtain ⟨h_step_hyp_32518, h_step_hyp_38710, -, h_eq_hyp_996⟩ := val_fld_2906 X E Φ g (Fin r ⊕ μ) (Sum.elim v (X.D ∘ ι)) J hX hΦ h_step_hyp_16524
  obtain ⟨h_lt_hyp_2148, h_step_hyp_31584, -, -⟩ := val_fld_2906 X E Φ g (Fin r) v J hX hΦ core_arithmetic_eq_lem_15176
  obtain ⟨h_step_hyp_16902, h_step_hyp_42226, -, h_step_hyp_52360⟩ := val_fld_2906 X' E Φ' g' _ (matrixLinearDef_1598 ε v) J hX' h_step_hyp_48670 h_step_hyp_2710
  obtain ⟨h_step_hyp_4254, h_finrank_eq_hyp_34, -, h_sum_hyp_248⟩ := val_fld_2906 X' E Φ' g' _ (matrixLinearDef_846 ε v ι) J hX' h_step_hyp_48670 h_step_hyp_49428
  have h_eq_hyp_7680 : X.convex_measure_eq_lem_7024 E Φ X.D = X.convex_measure_eq_lem_7024 E Φ (Sum.elim v (X.D ∘ ι)) :=
    h_eq_hyp_996 (Fin X.s) X.D (polynomial_rings_eq_lem_764 X hX.1) h_mem_hyp_2074.symm
  have h_step_hyp_26844 : X'.convex_measure_eq_lem_7024 E Φ' v' = X'.convex_measure_eq_lem_7024 E Φ' (matrixLinearDef_1598 ε v) := h_step_hyp_52360 (Fin r') v' hv' hS2
  have h_step_hyp_14598 : X'.convex_measure_eq_lem_7024 E Φ' X'.D = X'.convex_measure_eq_lem_7024 E Φ' (matrixLinearDef_846 ε v ι) :=
    h_sum_hyp_248 (Fin X'.s) X'.D (polynomial_rings_eq_lem_764 X' hX'.1) val_fld_3972.symm
  have hmem : ∀ x ∈ Φ, x ∈ X.z.A ∧ X.z.val x ≠ 0 ∧ ∀ k, Sum.elim v (X.D ∘ ι) k x / x ∈ X.z.A := by
    intro x hx
    have hxs : AlgOfSize g X.y x := hΦ.1.2 x hx
    have hxA : x ∈ X.z.A := hX.2.2.2 x (artin_galois_prop_lem_3028 hxs (hG.core_arithmetic_le_lem_36 g).le)
    let B : ArtinGaloisNs758 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.1.indep }
    have hinv : AlgOfSize (G g) X.y x⁻¹ := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 B g x x hxs hxs).2.2.2.1
    have h_step_hyp_62490 : x⁻¹ ∈ X.z.A := hX.2.2.2 _ hinv
    have hx0 : x ≠ 0 := hΦ.2.1 x hx
    have zmodDef_48 : X.z.val x ≠ 0 := by
      intro h0
      have h1 := artin_galois_mem_lem_24 X.z hxA h_step_hyp_62490
      rw [mul_inv_cancel₀ hx0, tensor_liouville_eq_zero_lem_2, h0, zero_mul] at h1
      exact one_ne_zero h1
    refine ⟨hxA, zmodDef_48, fun k => ?_⟩
    have hk : Sum.elim v (X.D ∘ ι) k x ∈ X.z.A := hX.2.2.2 _ ((IsAbsProdExistsPred4 X g _ _ hX.1 h_step_hyp_16524).2.1 k x hxs)
    exact (polynomial_rings_mem_lem_6 X.z X.isLocal hk hxA zmodDef_48).1
  set CoreArithmeticNs3504 := card ↥Φ + card ↥Φ' + card (Fin r) + card (Fin r ⊕ MatrixLinearStruct266 ε) + card μ with h_le_hyp_12796
  have hloc : ∀ w, X.IsMatrixDetPrimeMemPred E Φ (Sum.elim v (X.D ∘ ι)) w * X'.IsMatrixDetPrimeMemPred E Φ' (matrixLinearDef_1598 ε v) w ≤
      matrixLinearDef_886 (norm_iff_lem w) (G CoreArithmeticNs3504) * (X'.IsMatrixDetPrimeMemPred E Φ' (matrixLinearDef_846 ε v ι) w * X.IsMatrixDetPrimeMemPred E Φ v w) := by
    intro w
    let A : ↥Φ → (Fin r ⊕ μ) → ℚ :=
      fun f => if X.MatrixLinearNs2364 E w f then X.row (Sum.elim v (X.D ∘ ι)) f else 0
    let A' : ↥Φ' → (Fin r ⊕ MatrixLinearStruct266 ε) ⊕ μ → ℚ :=
      fun f => if X'.MatrixLinearNs2364 E w f then X'.row (matrixLinearDef_846 ε v ι) f else 0
    let m : Fin r → Fin r ⊕ MatrixLinearStruct266 ε → ℚ := fun a => Sum.elim (fun b => if a = b then 1 else 0) fun _ => 0
    have core_arithmetic_eq_lem_7230 : ∀ f : ↥Φ, X'.MatrixLinearNs2364 E w (ε.j f) ↔ X.MatrixLinearNs2364 E w f := fun f => by
      unfold ComplexAnalyticNs64.MatrixLinearNs2364
      rw [(ε.val f.1 (hmem f.1 f.2).1).2]
    have artin_galois_le_lem_3434 : ∀ (f : ↥Φ) k, X'.z.val (ε.j (Sum.elim v (X.D ∘ ι) k f.1 / f.1)) =
        X.z.val (Sum.elim v (X.D ∘ ι) k f.1 / f.1) := fun f k => (ε.val _ ((hmem f.1 f.2).2.2 k)).2
    have h := quotient (↥Φ) (↥Φ') (Fin r) (Fin r ⊕ MatrixLinearStruct266 ε) μ ℚ (norm_iff_lem w) A A'
      (fun f => ⟨ε.j f, h_mem_hyp_1876 f f.2⟩) m (h_step_hyp_32518 w).1 (h_step_hyp_4254 w).1 ?_ ?_
    · have e1 : (fun α => A α ∘ Sum.inl) = fun f : ↥Φ => if X.MatrixLinearNs2364 E w f then X.row v f else 0 := by
        funext f
        simp only [A]
        split_ifs <;> rfl
      have e2 : (fun α => A' α ∘ Sum.inl) =
          fun f : ↥Φ' => if X'.MatrixLinearNs2364 E w f then X'.row (matrixLinearDef_1598 ε v) f else 0 := by
        funext f
        simp only [A']
        split_ifs <;> rfl
      rw [e1, e2] at h
      exact h
    · intro f a'
      dsimp only [A, A']
      by_cases hf : X.MatrixLinearNs2364 E w f
      · rw [if_pos ((core_arithmetic_eq_lem_7230 f).2 hf), if_pos hf]
        rcases a' with b | i
        · have h1 := artin_galois_le_lem_3434 f (.inl b)
          simp only [Sum.elim_inl, map_div₀] at h1
          simpa [ComplexAnalyticNs64.row, f1, m] using h1
        · simp [ComplexAnalyticNs64.row, f2, m, artin_galois_eq_zero_lem_6]
      · rw [if_neg (mt (core_arithmetic_eq_lem_7230 f).1 hf), if_neg hf]
        simp
    · intro f b
      dsimp only [A, A']
      by_cases hf : X.MatrixLinearNs2364 E w f
      · rw [if_pos ((core_arithmetic_eq_lem_7230 f).2 hf), if_pos hf]
        have h1 := artin_galois_le_lem_3434 f (.inr b)
        simp only [Sum.elim_inr, map_div₀] at h1
        simpa [ComplexAnalyticNs64.row, linear_recurrence_eq_lem_228] using h1
      · rw [if_neg (mt (core_arithmetic_eq_lem_7230 f).1 hf), if_neg hf]
        rfl
  obtain ⟨matrix_eq_lem_2288, hsa⟩ := Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.MatrixLinearNs2712.log_supp_eq_of_prime_lem (fun w => (h_step_hyp_32518 w).1) (fun w => (h_step_hyp_16902 w).1) h_step_hyp_38710 h_step_hyp_42226
  obtain ⟨hfa', h_le_hyp_13482⟩ := Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.MatrixLinearNs2712.log_supp_eq_of_prime_lem (fun w => (h_step_hyp_4254 w).1) (fun w => (h_lt_hyp_2148 w).1) h_finrank_eq_hyp_34 h_step_hyp_31584
  have hsum := val_fld_5104
    (fun w => X.IsMatrixDetPrimeMemPred E Φ (Sum.elim v (X.D ∘ ι)) w * X'.IsMatrixDetPrimeMemPred E Φ' (matrixLinearDef_1598 ε v) w)
    (fun w => X'.IsMatrixDetPrimeMemPred E Φ' (matrixLinearDef_846 ε v ι) w * X.IsMatrixDetPrimeMemPred E Φ v w) 0 (G CoreArithmeticNs3504) 0 1 one_ne_zero matrix_eq_lem_2288 hfa'
    fun w => ⟨mul_pos (h_step_hyp_32518 w).1 (h_step_hyp_16902 w).1, mul_pos (h_step_hyp_4254 w).1 (h_lt_hyp_2148 w).1, by
      rw [padic_norm_prime_abs_lt_lem, one_mul, pow_zero, mul_one]
      exact hloc w⟩
  have key : X.convex_measure_eq_lem_7024 E Φ (Sum.elim v (X.D ∘ ι)) + X'.convex_measure_eq_lem_7024 E Φ' (matrixLinearDef_1598 ε v) ≤
      X'.convex_measure_eq_lem_7024 E Φ' (matrixLinearDef_846 ε v ι) + X.convex_measure_eq_lem_7024 E Φ v + G CoreArithmeticNs3504 := by
    rw [hsa, h_le_hyp_13482] at hsum
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
    exact hsum
  have h_eq_hyp_9486 := (IsAbsProdExistsPred4 X g _ _ hX.1 h_step_hyp_16524).1
  have h_card_hyp_10 := (IsAbsProdExistsPred4 X' g' _ _ hX'.1 h_step_hyp_2710).1
  have hs := card_le_lem_1130 hX.1
  have hs' := card_le_lem_1130 hX'.1
  have h_cont_hyp_42 : card ↥Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have h_le_hyp_6912 : card ↥Φ' ≤ g' := by rw [Fintype.card_coe]; exact h_step_hyp_48670.1.1
  rw [Fintype.card_sum, Fintype.card_fin] at h_eq_hyp_9486
  have h_abs_le_hyp_192 : CoreArithmeticNs3504 ≤ 4 * g' := by
    rw [h_le_hyp_12796, Fintype.card_fin]
    omega
  have hN : (G CoreArithmeticNs3504 : ℝ) ≤ G' g' := by
    have h4 : 4 * g' ≤ G^[3] g' :=
      hG.tensor_liouville_le_lem_8 (by have := hG.core_arithmetic_le_lem_2840 g'; omega) (hG.core_arithmetic_le_lem_262 2 g')
    have h5 : G CoreArithmeticNs3504 ≤ G^[4] g' := (hG.1 h_abs_le_hyp_192).trans (hG.abelian_heights_le_lem_2 h4)
    exact_mod_cast hGG'.le h5 (by norm_num)
  show X.convex_measure_eq_lem_7024 E Φ X.D - X.convex_measure_eq_lem_7024 E Φ v ≤ X'.convex_measure_eq_lem_7024 E Φ' X'.D - X'.convex_measure_eq_lem_7024 E Φ' v' + G' g'
  rw [h_eq_hyp_7680, h_step_hyp_14598, h_step_hyp_26844]
  linarith

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
