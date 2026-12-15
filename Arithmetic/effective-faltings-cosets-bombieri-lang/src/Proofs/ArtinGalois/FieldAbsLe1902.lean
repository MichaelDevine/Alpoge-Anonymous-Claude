module
public import Proofs.PolynomialRings.FieldSized2
public import Proofs.ArtinGalois.ArtinGaloisNs3096ArtinGalois1490
public import Proofs.ArtinGalois.ArtinGaloisNs3096ArtinGaloisEq
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48 mvpoly_poly_le_lem_272 mvpoly_poly_supp_le_lem_90 mvpoly_poly_prod_le_lem_10 mvpoly_poly_supp_eq_zero_lem_6)
open Arithmetic2.V.ArtinGaloisNs3096 (artin_galois_eq_of_mvpoly_poly_lem_180 artin_galois_mem_of_mvpoly_poly_lem_42 artin_galois_eq_lem_1508)

private theorem abs_le_lem_1902 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n b : ℕ) : b ≤ G^[n] b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 c))
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact (hle b).trans (by rw [Function.iterate_succ_apply]; exact ih _)

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := abs_le_lem_1902 hG k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem core_arithmetic_le_lem_4444 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {n t : ℕ} (hn : n ≤ t) : (n + 1) * t ≤ G t :=
  calc (n + 1) * t ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G t := hG.2 t

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {h h' : ℕ} {P : MvPolynomial σ ℤ} (hh : h ≤ h')
    (hP : Bounded2 h P) : Bounded2 h' P :=
  ⟨hP.1.trans hh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {h h' : ℕ}
    (hh : h ≤ h') (hx : AlgOfSize h y x) : AlgOfSize h' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hh hb, he⟩

private theorem mvpoly_poly_le_lem_90 {σ : Type} (h : ℕ) : Bounded2 h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (h : ℕ) : Bounded2 h (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by
    change mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [mvpoly_poly_prod_le_lem_10]
    exact Nat.one_le_two_pow⟩

private theorem mvpoly_poly_tot_deg_eq_lem_20 {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 h P) :
    Bounded2 h (-P) :=
  ⟨by rw [totalDegree_neg]; exact hP.1, by change mvpolyPolySuppDef_48 (-P) ≤ 2 ^ h; rw [mvpoly_poly_supp_le_lem_90]; exact hP.2⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {h h' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 h P)
    (hQ : Bounded2 h' Q) : Bounded2 (h + h') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (mvpoly_poly_le_lem_272 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem prod_mem_of_mvpoly_poly_lem_12 {σ κ : Type} {h : ℕ} (s : Finset κ) (b : κ → MvPolynomial σ ℤ)
    (hb : ∀ i ∈ s, Bounded2 h (b i)) : Bounded2 (s.card * h) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact mvpoly_poly_eq_lem_34 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hb j (Finset.mem_insert_self j s))
      (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 h P) (k : ℕ) :
    Bounded2 (k * h) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact mvpoly_poly_eq_lem_34 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact polynomial_rings_prop_of_mvpoly_poly_lem_300 ih hP

private theorem mvpoly_poly_prop_lem_302 {σ : Type} (i : σ) {j h : ℕ} (hj : j ≤ h) :
    Bounded2 h (X i ^ j : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X_pow]; exact hj, by
    change mvpolyPolySuppDef_48 (X i ^ j : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [X_pow_eq_monomial, mvpoly_poly_supp_eq_zero_lem_6]; exact Nat.one_le_two_pow⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {h h' : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (hh : h ≤ h') (ha : PolynomialRingsNs1488 h a) : PolynomialRingsNs1488 h' a :=
  ⟨ha.1.trans hh, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 hh (ha.2 k)⟩

private theorem artin_galois_lt_of_poly_coeff_lem {R : Type} [Semiring R] {d : ℕ} (f : Fin d → R) (n : ℕ) :
    (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff n =
      if h : n < d then f ⟨n, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro e
      exact absurd (Fin.ext e.symm) hi
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ite_eq_right_iff]
    intro e
    have := i.2
    omega

private theorem poly_sum_prop_of_mvpoly_lem {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ) (hd : d ≤ h)
    (hf : ∀ i, Bounded2 h (f i)) :
    PolynomialRingsNs1488 h (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (i.2.le.trans hd), fun k => ?_⟩
  rw [artin_galois_lt_of_poly_coeff_lem]
  split_ifs
  exacts [hf _, mvpoly_poly_le_lem_90 h]

private theorem poly_sum_prop_of_mvpoly_lem_6 {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ)
    (hd : d ≤ h) (hf : ∀ i, Bounded2 h (f i)) :
    PolynomialRingsNs1488 h
      (Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (poly_sum_prop_of_mvpoly_lem f hd hf).1),
    fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; exact hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, artin_galois_lt_of_poly_coeff_lem]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · simpa [hlt.ne, hlt] using mvpoly_poly_tot_deg_eq_lem_20 (hf ⟨k, hlt⟩)
  · simpa using mvpoly_poly_eq_lem_34 (σ := σ) h
  · simpa [hgt.ne', not_lt.2 hgt.le] using mvpoly_poly_le_lem_90 (σ := σ) h

private theorem card_exists_of_log_height_lem {K σ : Type} [Field K] (v : σ → K) {d h : ℕ}
    (e : Fin d → K) (he : ∀ j, QuotOfSize h v (e j)) :
    ∃ (q : MvPolynomial σ ℤ) (N : Fin d → MvPolynomial σ ℤ),
      Bounded2 ((d + 1) * h) q ∧ (∀ j, Bounded2 ((d + 1) * h) (N j)) ∧ aeval v q ≠ 0 ∧
      ∀ j, aeval v q * e j = aeval v (N j) := by
  classical
  choose α β hα hβ h_ne_zero_hyp_1696 hαβ using he
  refine ⟨∏ i, β i, fun j => α j * ∏ i ∈ Finset.univ.erase j, β i, ?_, fun j => ?_, ?_, fun j => ?_⟩
  · have mvpoly_poly_tot_deg_le_lem_206 := prod_mem_of_mvpoly_poly_lem_12 Finset.univ β fun i _ => hβ i
    rw [Finset.card_univ, Fintype.card_fin] at mvpoly_poly_tot_deg_le_lem_206
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.mul_le_mul_right _ (Nat.le_succ d)) mvpoly_poly_tot_deg_le_lem_206
  · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hα j) (prod_mem_of_mvpoly_poly_lem_12 (Finset.univ.erase j) β fun i _ => hβ i))
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    calc h + (d - 1) * h ≤ h + d * h := by gcongr; exact Nat.sub_le d 1
      _ = (d + 1) * h := by ring
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => h_ne_zero_hyp_1696 i
  · simp only [map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => aeval v (β i)) (Finset.mem_univ j), ← hαβ j]
    ring

private theorem submodule_nat_deg_mem_of_mvpoly_poly_lem {L K : Type} [Field L] [Field K] [Algebra L K] {θ : K}
    (hint : IsIntegral L θ) (htop : IntermediateField.adjoin L {θ} = ⊤) {n : ℕ}
    (hn : (minpoly L θ).natDegree ≤ n) (x : K) :
    x ∈ Submodule.span L (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
  have hx : x ∈ IntermediateField.adjoin L {θ} := by rw [htop]; exact IntermediateField.mem_top
  have hx' : x ∈ Algebra.adjoin L {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hx'
  have h_step_hyp_18768 := minpoly.monic hint
  have coeff_ne_zero_of_val_lem : minpoly L θ ≠ 1 := fun h1 => by
    have := minpoly.natDegree_pos hint
    rw [h1, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have hlt : (p %ₘ minpoly L θ).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p h_step_hyp_18768 coeff_ne_zero_of_val_lem).trans_le hn
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L θ),
    Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem artin_galois_prop_lem_2916 {G : ℕ → ℕ} (hR : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {h j : ℕ} {θ : E.K}
    (hθ : AlgOfSize h E.y θ) (hj : j ≤ h) : AlgOfSize (G h) E.y (θ ^ j) :=
  (hR E h Unit).1 (fun _ => θ) _ (fun _ => hθ)
    ⟨X () ^ j, 1, mvpoly_poly_prop_lem_302 () hj, mvpoly_poly_eq_lem_34 h, by simp, by simp⟩

private theorem artin_galois_prop_of_mvpoly_poly_lem_342 {G : ℕ → ℕ} (hR : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {σ : Type}
    (v : σ → E.K) {h : ℕ} (core_arithmetic_eq_lem_15176 : ∀ i, AlgOfSize h E.y (v i)) {q : MvPolynomial σ ℤ}
    (hq : Bounded2 h q) :
    AlgOfSize (G h) E.y (aeval v q) :=
  (hR E h σ).1 v _ core_arithmetic_eq_lem_15176 ⟨q, 1, hq, mvpoly_poly_eq_lem_34 h, by simp, by simp⟩

theorem artin_galois_eq_lem_7284 : ArtinGaloisAlgebraNs := by
  intro G G' hGG' witt_subspace_eq_of_mvpoly_poly_lem_350 g X τ γ ι _ _ _ y c w hS
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, h_step_hyp_23118, h_step_hyp_60506, -, -, -, -, -, h_eq_hyp_8170⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350
  have hG := hGG'.1
  have hle : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (combinatorics_graph_le_lem_1586 hG hk le_rfl).trans (hGG'.2 b)
  have hgk : ∀ k, g ≤ G^[k] g := fun k => abs_le_lem_1902 hG k g
  have core_arithmetic_exists_lem_630 : ∀ {i j : ℕ} (b : ℕ), i ≤ j → G^[i] b ≤ G^[j] b := fun b hij =>
    combinatorics_graph_le_lem_1586 hG hij le_rfl
  let E : ArtinGaloisNs758 := ⟨X.K, τ, y, hS.indep⟩
  let v : γ ⊕ Fin X.s → X.K := Sum.elim c X.T
  have hcard := hS.card_le
  have h_step_hyp_9184 : ∀ i, AlgOfSize g y (v i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have h_le_hyp_4634 : ∀ h, g ≤ h → E.ConvexMeasureNs1988 h v := fun h hgh =>
    ⟨by change Fintype.card τ ≤ h; omega, by rw [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => artin_galois_prop_lem_3028 hgh (h_step_hyp_9184 i)⟩
  have hfin : FiniteDimensional (gen v) X.K := artin_galois_eq_lem_1508 X γ c hS.base
  obtain ⟨h_step_hyp_47282, -, h_le_hyp_12898, h_step_hyp_13236, h_le_hyp_922, h_step_hyp_52370⟩ := h_eq_hyp_8170 E g (γ ⊕ Fin X.s) ι v w (h_le_hyp_4634 g le_rfl)
    ⟨by change Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩
    fun l => IsAlgebraic.of_finite (gen v) (w l)
  obtain ⟨d, hd⟩ : ∃ d, (minpoly (gen v) h_step_hyp_47282).natDegree = d := ⟨_, rfl⟩
  rw [hd] at h_le_hyp_922
  have h_step_hyp_32194 : IsIntegral (gen v) h_step_hyp_47282 := h_step_hyp_13236.isIntegral
  have h_step_hyp_31738 : IntermediateField.adjoin (gen v) {h_step_hyp_47282} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsub : gen (Sum.elim c w) ≤ (IntermediateField.adjoin (gen v) {h_step_hyp_47282}).restrictScalars ℚ := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨j | l, rfl⟩
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (gen v) {h_step_hyp_47282})
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl j, rfl⟩⟩ : gen v)
      · exact h_step_hyp_52370 l
    exact hsub (by rw [hS.top]; exact IntermediateField.mem_top)
  have hd₂ : d ≤ G^[2] g := h_le_hyp_922.trans (core_arithmetic_exists_lem_630 (i := 1) g (by norm_num))
  have h_le_hyp_3686 : ∀ j ≤ d, AlgOfSize (G^[2] g) y (h_step_hyp_47282 ^ j) := fun j hj =>
    artin_galois_prop_lem_2916 h_step_hyp_56674 E h_le_hyp_12898 (hj.trans h_le_hyp_922)
  obtain ⟨a, ha, h_exists_hyp_268⟩ := h_step_hyp_60506 E (G^[2] g) (γ ⊕ Fin X.s) (Fin d) v (fun j : Fin d => h_step_hyp_47282 ^ (j : ℕ))
    (h_step_hyp_47282 ^ d) (h_le_hyp_4634 _ (hgk 2))
    ⟨by change Fintype.card τ ≤ _; have := hgk 2; omega, by rw [Fintype.card_fin]; exact hd₂,
      fun j => h_le_hyp_3686 j j.2.le⟩
    (h_le_hyp_3686 d le_rfl) (submodule_nat_deg_mem_of_mvpoly_poly_lem h_step_hyp_32194 h_step_hyp_31738 hd.le _)
  have h_step_hyp_55002 : ∀ j, QuotOfSize (G^[4] g) v (a j) := fun j =>
    h_step_hyp_23118 E (G^[3] g) _ v (a j) (h_le_hyp_4634 _ (hgk 3)) (ha j).2 (ha j).1
  obtain ⟨q₀, N, hq₀, hN, h_ne_zero_hyp_1386, h_step_hyp_29094⟩ := card_exists_of_log_height_lem v a h_step_hyp_55002
  have h_le_hyp_4632 : d ≤ G^[4] g := hd₂.trans (core_arithmetic_exists_lem_630 g (by norm_num))
  have h₅ : (d + 1) * G^[4] g ≤ G^[5] g :=
    (core_arithmetic_le_lem_4444 hG h_le_hyp_4632).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have h₆ : (d + 1) * G^[5] g ≤ G^[6] g :=
    (core_arithmetic_le_lem_4444 hG (h_le_hyp_4632.trans (core_arithmetic_exists_lem_630 g (by norm_num)))).trans_eq
      (Function.iterate_succ_apply' G 5 g).symm
  obtain ⟨ϑ, val_fld_2606⟩ : ∃ ϑ, ϑ = aeval v q₀ * h_step_hyp_47282 := ⟨_, rfl⟩
  obtain ⟨f, h_step_hyp_24744⟩ : ∃ f : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      f = fun k => N k * q₀ ^ (d - 1 - k) := ⟨_, rfl⟩
  have hf : ∀ k, Bounded2 (G^[6] g) (f k) := fun k => by
    rw [h_step_hyp_24744]
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hN k) (polynomial_rings_prop_of_mvpoly_poly_lem_318 hq₀ (d - 1 - k)))
    calc (d + 1) * G^[4] g + (d - 1 - k) * ((d + 1) * G^[4] g) ≤ G^[5] g + d * G^[5] g :=
          add_le_add h₅ (Nat.mul_le_mul (by omega) h₅)
      _ = (d + 1) * G^[5] g := by ring
      _ ≤ G^[6] g := h₆
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have h_step_hyp_40052 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt f)
  have h_tot_deg_le_hyp : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt f),
      Polynomial.degree_X_pow]
  have h_step_hyp_44912 : PolynomialRingsNs1488 (G^[6] g) W :=
    hW ▸ poly_sum_prop_of_mvpoly_lem_6 f (h_le_hyp_4632.trans ((core_arithmetic_exists_lem_630 g (by norm_num)))) hf
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : mvpolyPolyDef_1352 c X.T ϑ W = 0 := by
    simp only [mvpolyPolyDef_1352, hW, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [sub_eq_zero, val_fld_2606, mul_pow, h_exists_hyp_268, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : aeval v q₀ ^ d = aeval v q₀ ^ (d - 1 - k) * aeval v q₀ * aeval v q₀ ^ (k : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    change _ = aeval v (f k) * _
    rw [h_step_hyp_24744, map_mul, map_pow, ← h_step_hyp_29094 k, mul_pow, hk]
    ring
  have hbL : (aeval v q₀)⁻¹ ∈ gen v := inv_mem (artin_galois_mem_of_mvpoly_poly_lem_42 c X.T q₀)
  have htop : IntermediateField.adjoin (gen v) {ϑ} = ⊤ := by
    rw [eq_top_iff, ← h_step_hyp_31738, IntermediateField.adjoin_simple_le_iff]
    have h_step_hyp_24458 : h_step_hyp_47282 = algebraMap (gen v) X.K ⟨_, hbL⟩ * ϑ := by
      change h_step_hyp_47282 = (aeval v q₀)⁻¹ * ϑ
      rw [val_fld_2606, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_1386, one_mul]
    rw [h_step_hyp_24458]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ ϑ)
  have hint : IsIntegral (gen v) ϑ := IsIntegral.of_finite (gen v) ϑ
  have IsPolyCoeffNatDegLePred6 : (minpoly (gen v) ϑ).natDegree = d := by
    rw [← hd, ← IntermediateField.adjoin.finrank hint, ← IntermediateField.adjoin.finrank h_step_hyp_32194,
      htop, h_step_hyp_31738]
  have h_deg_hyp_14 : W.degree = (minpoly (gen v) ϑ).degree := by
    rw [h_tot_deg_le_hyp, Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), IsPolyCoeffNatDegLePred6]
  have artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs3096.IsMvpolyPolyPropPred4 c X.T ϑ W := by
    intro p hp h_step_hyp_15690 k
    have matrix_linear_eq_lem_8968 : p.map (abelianHeightsDef_36 c X.T) ∈ Polynomial.lifts (algebraMap (gen v) X.K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, artin_galois_mem_of_mvpoly_poly_lem_42 c X.T _⟩, rfl⟩
    obtain ⟨contDef_4, hpL⟩ := (Polynomial.mem_lifts _).1 matrix_linear_eq_lem_8968
    rw [← Polynomial.coeff_map, ← hpL]
    by_cases h0 : contDef_4 = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have h_poly_hyp_10 : Polynomial.aeval ϑ contDef_4 = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpL, ← artin_galois_eq_of_mvpoly_poly_lem_180, h_step_hyp_15690]
      have hle' := minpoly.degree_le_of_ne_zero (gen v) ϑ h0 h_poly_hyp_10
      have h1 : contDef_4.degree ≤ p.degree := by
        rw [← Polynomial.degree_map contDef_4 (algebraMap (gen v) X.K), hpL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle'.trans_lt (h1.trans_lt (hp.trans_eq h_deg_hyp_14)))
  have diff_deriv_eq_lem_12 : mvpolyPolyDef_1352 c X.T ϑ (Polynomial.derivative W) ≠ 0 := by
    intro diff_deriv_eq_lem_12
    have hpos : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        rw [Polynomial.eq_one_of_monic_natDegree_zero h_step_hyp_40052 h, artin_galois_eq_of_mvpoly_poly_lem_180,
          Polynomial.map_one, Polynomial.eval_one] at witt_subspace_prop_of_mvpoly_poly_lem_138
        exact one_ne_zero witt_subspace_prop_of_mvpoly_poly_lem_138
      · exact h
    have h := artin_galois_exists_of_submodule_matrix_lem _ (Polynomial.degree_derivative_lt h_step_hyp_40052.ne_zero) diff_deriv_eq_lem_12 (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, h_step_hyp_40052.coeff_natDegree, map_mul,
      map_one, one_mul, map_add, map_natCast, map_one] at h
    exact (Nat.cast_add_one_ne_zero (W.natDegree - 1)) h
  have h_step_hyp_6690 : AlgOfSize (G^[7] g) y ϑ := by
    have hb : AlgOfSize (G^[6] g) y (aeval v q₀) :=
      artin_galois_prop_of_mvpoly_poly_lem_342 h_step_hyp_56674 E v (fun i => artin_galois_prop_lem_3028 (hgk 5) (h_step_hyp_9184 i)) (witt_subspace_prop_of_mvpoly_poly_lem_190 h₅ hq₀)
    rw [val_fld_2606]
    exact (h_mem_hyp_2498 E (G^[6] g) _ _ hb (artin_galois_prop_lem_3028 (core_arithmetic_exists_lem_630 (i := 1) g (by norm_num)) h_le_hyp_12898)).2.1
  have h_le_hyp_15360 : d ≤ G^[7] g := h_le_hyp_4632.trans (core_arithmetic_exists_lem_630 g (by norm_num))
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j < d, AlgOfSize (G^[8] g) y (ϑ ^ j) := fun j hj =>
    artin_galois_prop_lem_2916 h_step_hyp_56674 E h_step_hyp_6690 (hj.le.trans h_le_hyp_15360)
  refine ⟨ϑ, W, artin_galois_prop_lem_3028 (hle 7 (by norm_num) g) h_step_hyp_6690,
    witt_subspace_prop_of_mvpoly_poly_lem_18 (hle 6 (by norm_num) g) h_step_hyp_44912, h_step_hyp_40052, witt_subspace_prop_of_mvpoly_poly_lem_138, diff_deriv_eq_lem_12, artin_galois_exists_of_submodule_matrix_lem, ?_⟩
  intro g' hg' x hx
  have hgg : ∀ k, G^[k] g ≤ G^[k] g' := fun k => combinatorics_graph_le_lem_1586 hG le_rfl hg'
  have h_le_hyp_4598 : ∀ k, g' ≤ G^[k] g' := fun k => abs_le_lem_1902 hG k g'
  have h_le_hyp_5174 : d ≤ G^[8] g' := h_le_hyp_15360.trans ((core_arithmetic_exists_lem_630 g (by norm_num)).trans (hgg 8))
  obtain ⟨e, he, h_step_hyp_712⟩ := h_step_hyp_60506 E (G^[8] g') (γ ⊕ Fin X.s) (Fin d) v
    (fun j : Fin d => ϑ ^ (j : ℕ)) x
    (h_le_hyp_4634 _ (hg'.trans (h_le_hyp_4598 8)))
    ⟨by change Fintype.card τ ≤ _; have := h_le_hyp_4598 8; omega, by rw [Fintype.card_fin]; exact h_le_hyp_5174,
      fun j => artin_galois_prop_lem_3028 (hgg 8) (deriv_coeff_nat_deg_le_lem_6 j j.2)⟩
    (artin_galois_prop_lem_3028 (h_le_hyp_4598 8) hx) (submodule_nat_deg_mem_of_mvpoly_poly_lem hint htop IsPolyCoeffNatDegLePred6.le x)
  have hquot : ∀ j, QuotOfSize (G^[10] g') v (e j) := fun j =>
    h_step_hyp_23118 E (G^[9] g') _ v (e j) (h_le_hyp_4634 _ (hg'.trans (h_le_hyp_4598 9))) (he j).2 (he j).1
  obtain ⟨q, N', hq, hN', h_ne_zero_hyp_142, h_le_hyp_4956⟩ := card_exists_of_log_height_lem v e hquot
  have h_le_hyp_3830 : d ≤ G^[10] g' := h_le_hyp_5174.trans (core_arithmetic_exists_lem_630 g' (by norm_num))
  have h₁₁ : (d + 1) * G^[10] g' ≤ G^[11] g' :=
    (core_arithmetic_le_lem_4444 hG h_le_hyp_3830).trans_eq (Function.iterate_succ_apply' G 10 g').symm
  refine ⟨q, ∑ k : Fin d, Polynomial.C (N' k) * Polynomial.X ^ (k : ℕ),
    witt_subspace_prop_of_mvpoly_poly_lem_190 (h₁₁.trans (hle 11 (by norm_num) g')) hq,
    witt_subspace_prop_of_mvpoly_poly_lem_18 (hle 11 (by norm_num) g')
      (poly_sum_prop_of_mvpoly_lem N' (h_le_hyp_3830.trans (core_arithmetic_exists_lem_630 g' (by norm_num))) fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h₁₁ (hN' k)),
    h_ne_zero_hyp_142, ?_⟩
  rw [h_step_hyp_712, Finset.mul_sum]
  simp only [mvpolyPolyDef_1352, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * ϑ ^ (k : ℕ)) (h_le_hyp_4956 k)

end Arithmetic2.V.EffectiveForm.Field
