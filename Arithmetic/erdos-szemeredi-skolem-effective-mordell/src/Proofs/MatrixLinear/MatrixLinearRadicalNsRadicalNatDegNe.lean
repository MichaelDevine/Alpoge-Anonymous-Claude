module
public import Proofs.ArtinGalois.CurvesDefsSubmoduleCoeffWitt
public import Proofs.CombinatoricsGraph.CorollariesAbsLe2018
public import Proofs.WittSubspace.CorollariesFinrankLt70
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.Curves.MatrixLinearRadicalNs
open NumberField Module Polynomial Arithmetic2.V.EffectiveForm AbcStatement UniqueFactorizationMonoid

section Radical
variable {F : Type} [Field F] [DecidableEq F]

theorem nat_deg_ne_zero_lem_24 (a : F[X]) : (radical a).Monic := by
  unfold radical
  refine monic_prod_of_monic _ _ fun p hp => ?_
  rw [mem_primeFactors] at hp
  rw [← normalize_normalized_factor p hp]
  exact monic_normalize (prime_of_normalized_factor p hp).ne_zero

theorem nat_deg_ne_zero_lem_26 :
    ∀ (n : ℕ) (a : F[X]), a ≠ 0 → a.natDegree = n → a ∣ radical a ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha h
  by_cases hu : IsUnit a
  · exact hu.dvd
  have hr : ¬ IsUnit (radical a) := by
    obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    intro h'
    exact hp.not_isUnit (isUnit_of_dvd_unit ((dvd_radical_iff_of_irreducible hp ha).2 hpa) h')
  have core_arithmetic_exists_lem_828 : EuclideanDomain.divRadical a ≠ 0 := EuclideanDomain.divRadical_ne_zero ha
  have IsPolyCoeffNatDegLePred6 : (radical a).natDegree + (EuclideanDomain.divRadical a).natDegree = n := by
    rw [← h, ← natDegree_mul radical_ne_zero core_arithmetic_exists_lem_828, EuclideanDomain.radical_mul_divRadical]
  have hpos : 0 < (radical a).natDegree := by
    rcases Nat.eq_zero_or_pos (radical a).natDegree with h0 | h0
    · exact absurd ((eq_one_of_monic_natDegree_zero (nat_deg_ne_zero_lem_24 a) h0) ▸ isUnit_one) hr
    · exact h0
  have h1 := ih _ (by omega) _ core_arithmetic_exists_lem_828 rfl
  have h2 : radical (EuclideanDomain.divRadical a) ∣ radical a :=
    radical_dvd_radical (EuclideanDomain.divRadical_dvd_self a) ha
  calc a = radical a * EuclideanDomain.divRadical a :=
        EuclideanDomain.radical_mul_divRadical.symm
    _ ∣ radical a * radical a ^ (EuclideanDomain.divRadical a).natDegree :=
        mul_dvd_mul_left _ (h1.trans (pow_dvd_pow_of_dvd h2 _))
    _ = radical a ^ ((EuclideanDomain.divRadical a).natDegree + 1) := by ring
    _ ∣ radical a ^ n := pow_dvd_pow _ (by omega)

theorem deriv_dvd_lem_8 [CharZero F] (a : F[X]) :
    ∀ r q : F[X], r * derivative a = q * a → radical a ∣ r := by
  induction a using induction_on_coprime with
  | h0 => intro r q _; simp
  | @h1 x hx => intro r q _; simp [radical_of_isUnit hx]
  | @hpr p i hp =>
    intro r q hrq
    cases i with
    | zero => simp
    | succ j =>
      rw [radical_pow_of_prime hp j.succ_ne_zero, normalize_dvd_iff]
      rw [derivative_pow_succ] at hrq
      have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
      have h' : r * (C ((j : F) + 1) * derivative p) = q * p := by
        apply mul_right_cancel₀ hpj
        linear_combination hrq
      have hdvd : p ∣ r * (C ((j : F) + 1) * derivative p) := h' ▸ dvd_mul_left p q
      rcases hp.dvd_or_dvd hdvd with h | h
      · exact h
      rcases hp.dvd_or_dvd h with h | h
      · exact absurd (isUnit_of_dvd_unit h (isUnit_C.mpr (IsUnit.mk0 _
          (Nat.cast_add_one_ne_zero j)))) hp.not_isUnit
      · exfalso
        have IsPolyCoeffNatDegLePred6 : 0 < p.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp.irreducible)
        have core_arithmetic_exists_lem_828 : derivative p ≠ 0 := fun h0 =>
          IsPolyCoeffNatDegLePred6.ne' (derivative_eq_zero.mp h0)
        exact absurd (natDegree_le_of_dvd h core_arithmetic_exists_lem_828) (not_le.mpr (natDegree_derivative_lt IsPolyCoeffNatDegLePred6.ne'))
  | @hcp x y hpxy hx hy =>
    intro r q hrq
    have hc : IsCoprime x y := isRelPrime_iff_isCoprime.mp hpxy
    rw [derivative_mul] at hrq
    rw [radical_mul hpxy]
    have hrx : radical x ∣ r := by
      have := hx (r * y) (q * y - r * derivative y) (by linear_combination hrq)
      exact (hc.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    have h_step_hyp_59334 : radical y ∣ r := by
      have := hy (r * x) (q * x - r * derivative x) (by linear_combination hrq)
      exact (hc.symm.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    exact ((hc.of_isCoprime_of_dvd_left radical_dvd_self).of_isCoprime_of_dvd_right
      radical_dvd_self).mul_dvd hrx h_step_hyp_59334

end Radical

section Heights
variable {F : Type} [Field F] [NumberField F]

theorem matrix_linear_le_lem_1888 {n : ℕ} (x : Fin n → F) (i : Fin n) :
    ht (x i) ≤ AbelianHeightsNs338.logHeightDef_6 x := by
  unfold AbelianHeightsNs338.logHeightDef_6 ht
  gcongr
  rw [Height.logHeight₁_eq_logHeight]
  have h : ![x i, 1] = (Fin.cons (α := fun _ => F) 1 x) ∘ ![i.succ, 0] := by
    ext j; fin_cases j <;> simp
  rw [h]
  exact Height.logHeight_comp_le _ _

theorem sum_le_of_mvpoly_poly_lem_42 {κ : Type} [Fintype κ] {b : ℕ} {Q : MvPolynomial κ ℤ}
    (hQ : Bounded2 b Q) (z : κ → F) :
    ht (MvPolynomial.aeval z Q) ≤ AbelianHeightsNs166.abelianHeightsDef_28 1 b * (∑ c, ht (z c) + 1) := by
  have hpos : 0 ≤ (AbelianHeightsNs166.abelianHeightsDef_28 1 b : ℝ) * (∑ c, ht (z c) + 1) := by
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => log_height_le_lem_88 (z c)
    positivity
  by_cases h0 : MvPolynomial.aeval z Q = 0
  · rw [h0, mvpoly_poly_sum_ne_zero_lem_2]; exact hpos
  have key := AbelianHeightsNs166.matrix_eq_lem_2076 F 1 b κ (fun _ _ => Q) (fun _ _ => hQ) z
    (fun _ => (MvPolynomial.aeval z Q)⁻¹) (by simp [Matrix.det_unique, h0])
    (fun l => by fin_cases l; simp [h0])
  calc ht (MvPolynomial.aeval z Q) = ht ((MvPolynomial.aeval z Q)⁻¹) := (log_height_eq_lem_14 _).symm
    _ ≤ AbelianHeightsNs338.logHeightDef_6 (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) :=
        matrix_linear_le_lem_1888 (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) 0
    _ ≤ _ := by simpa only [ht] using key

end Heights


section MatrixLinearNs724
variable {F : Type} [Field F] [NumberField F]

theorem mvpoly_poly_prop_lem_202 {κ : Type} (b : ℕ) :
    Bounded2 b (0 : MvPolynomial κ ℤ) ∧ Bounded2 b (1 : MvPolynomial κ ℤ) := by
  obtain ⟨-, h0, -, hC, -⟩ := combinatorics_graph_eq_lem_6106 κ κ b b 0 0
  refine ⟨h0, ?_⟩
  have := hC 1 (by simp [Nat.one_le_two_pow])
  simpa using this

theorem card_sum_le_of_mvpoly_poly_lem {κ ι ρ : Type} [Fintype κ] [Fintype ι] [Finite ρ]
    {b : ℕ} (A : ρ → ι → MvPolynomial κ ℤ) (hA : ∀ l i, Bounded2 b (A l i)) (z : κ → F)
    (v : ι → F) (i₀ : ι) (hv₀ : v i₀ = 1)
    (core_arithmetic_eq_lem_15176 : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0)
    (huniq : ∀ x : ι → F, (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0)
    (i : ι) :
    ht (v i) ≤ AbelianHeightsNs166.abelianHeightsDef_28 (Fintype.card ι) b * (∑ c, ht (z c) + 1) := by
  classical
  set N := Fintype.card ι with h_step_hyp_57466
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let A' : Option ρ → ι → MvPolynomial κ ℤ := fun l i =>
    l.elim (if i = i₀ then 1 else 0) (fun l => A l i)
  have hA' : ∀ l i, Bounded2 b (A' l i) := by
    intro l i
    cases l with
    | none =>
      simp only [A', Option.elim_none]
      split_ifs
      exacts [(mvpoly_poly_prop_lem_202 b).2, (mvpoly_poly_prop_lem_202 b).1]
    | some l => exact hA l i
  let M : Matrix (Option ρ) ι F := fun l i => MvPolynomial.aeval z (A' l i)
  have h_eq_hyp_3526 : ∀ x : ι → F, (Matrix.mulVec M x) none = x i₀ := by
    intro x; simp [M, A', Matrix.mulVec, dotProduct]
  have h_step_hyp_34452 : ∀ (x : ι → F) l,
      (Matrix.mulVec M x) (some l) = ∑ i, MvPolynomial.aeval z (A l i) * x i := by
    intro x l; simp [M, A', Matrix.mulVec, dotProduct]
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∀ l, (Matrix.mulVec M x) l = 0 := fun l => congrFun hx l
    exact huniq x (fun l => (h_step_hyp_34452 x l).symm.trans (hx' (some l)))
      ((h_eq_hyp_3526 x).symm.trans (hx' none))
  have h_mem_hyp_2074 : Submodule.span F (Set.range M) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Matrix.rank_eq_finrank_span_row M
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj] at h1
    exact h1.symm
  obtain ⟨s, h_step_hyp_40234, hsspan, h_eq_hyp_9202⟩ := exists_linearIndependent F (Set.range M)
  let B := Basis.mk h_eq_hyp_9202 (by rw [Subtype.range_coe, hsspan, h_mem_hyp_2074])
  have : Fintype s := ((Set.finite_range M).subset h_step_hyp_40234).fintype
  have hcard : Fintype.card s = N := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let artin_galois_le_lem_2990 : Fin N ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let IsCoreArithmeticExistsPred526 : Fin N → Option ρ := fun j => (h_step_hyp_40234 (artin_galois_le_lem_2990 j).2).choose
  have prop_fld_1984 : ∀ j, M (IsCoreArithmeticExistsPred526 j) = artin_galois_le_lem_2990 j := fun j => (h_step_hyp_40234 (artin_galois_le_lem_2990 j).2).choose_spec
  have hrows : LinearIndependent F (fun j => M (IsCoreArithmeticExistsPred526 j)) := by
    have := h_eq_hyp_9202.comp artin_galois_le_lem_2990 artin_galois_le_lem_2990.injective
    convert this using 1
    ext j : 1
    simp [prop_fld_1984]
  have h_inj_hyp_236 : Function.Injective IsCoreArithmeticExistsPred526 := fun j j' h =>
    artin_galois_le_lem_2990.injective (Subtype.ext (by rw [← prop_fld_1984, ← prop_fld_1984, h]))
  let M' : Matrix (Fin N) (Fin N) F := fun j i => M (IsCoreArithmeticExistsPred526 j) (e.symm i)
  have h_lin_indep_hyp_60 : LinearIndependent F (fun j => M' j) := by
    have := hrows.map' (LinearEquiv.funCongrLeft F F e.symm).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    ext j i
    rfl
  have hdet' : M'.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp h_lin_indep_hyp_60)).ne_zero
  have hsum : ∀ q, ∑ i : Fin N, MvPolynomial.aeval z (A' q (e.symm i)) * v (e.symm i) =
      ∑ i, MvPolynomial.aeval z (A' q i) * v i := fun q =>
    Equiv.sum_comp e.symm (fun i => MvPolynomial.aeval z (A' q i) * v i)
  obtain ⟨p, hp⟩ : ∃ p, IsCoreArithmeticExistsPred526 p = none := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    apply hdet'
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun i => v (e.symm i), fun h0 => ?_, ?_⟩
    · have := congrFun h0 (e i₀)
      simp [hv₀] at this
    · ext j
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (coeff_ne_zero_of_val_lem j)
      simp only [Matrix.mulVec, dotProduct, M', M, Pi.zero_apply]
      rw [hsum, hl]
      exact core_arithmetic_eq_lem_15176 l
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let o : Fin N := ⟨0, hN⟩
  let σ := Equiv.swap o p
  let Pm : Fin N → Fin N → MvPolynomial κ ℤ := fun l i => A' (IsCoreArithmeticExistsPred526 (σ l)) (e.symm i)
  let t : Fin N → F := fun i => v (e.symm i)
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)).det ≠ 0 := by
    have : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)) = M'.submatrix σ id := by
      ext l i; rfl
    rw [this, Matrix.det_permute]
    refine mul_ne_zero ?_ hdet'
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have heq : ∀ l, ∑ i, MvPolynomial.aeval z (Pm l i) * t i = if (l : ℕ) = 0 then 1 else 0 := by
    intro l
    simp only [Pm, t]
    rw [hsum]
    by_cases hl : (l : ℕ) = 0
    · have hlo : l = o := Fin.ext hl
      simp only [hl, ite_true]
      rw [hlo, show σ o = p from Equiv.swap_apply_left o p, hp]
      simp [A', hv₀]
    · simp only [hl, ite_false]
      have hσ : σ l ≠ p := by
        intro h
        apply hl
        have : l = o := σ.injective (h.trans (Equiv.swap_apply_left o p).symm)
        rw [this]
      obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp fun h => hσ (h_inj_hyp_236 (h.trans hp.symm))
      rw [hl']
      exact core_arithmetic_eq_lem_15176 l'
  have key := AbelianHeightsNs166.matrix_eq_lem_2076 F N b κ Pm (fun _ _ => hA' _ _) z t diff_det_eq_of_matrix_lem_6 heq
  calc ht (v i) = ht (t (e i)) := by simp [t]
    _ ≤ AbelianHeightsNs338.logHeightDef_6 t := matrix_linear_le_lem_1888  t (e i)
    _ ≤ _ := by simpa only [ht] using key

end MatrixLinearNs724

section ConvexMeasureNs2232
variable {σ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.1

theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

theorem mvpoly_poly_tot_deg_le_lem_60 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) :
    Bounded2 g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 m h

theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.1 hP

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem card_sum_mem_of_mvpoly_poly_lem_10 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem det_card_prop_of_mvpoly_poly_lem_8 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem mvpoly_poly_coeff_prop_lem_2 {g : ℕ} (R : MvPolynomial (Option σ) ℤ) (h : Bounded2 g R)
    (k : ℕ) :
    Bounded2 g ((MvPolynomial.optionEquivLeft ℤ σ R).coeff k) :=
  ((combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 k

end ConvexMeasureNs2232

section h_step_hyp_58872
variable {F : Type} [Field F]

def mvpolyPolyDef_886 {m : ℕ} (c : Fin m → F) : F[X] := ∑ a : Fin m, C (c a) * X ^ (a : ℕ)

theorem coeff_eq_of_mvpoly_poly_lem_348 {m : ℕ} (c : Fin m → F) (j : ℕ) :
    (mvpolyPolyDef_886 c).coeff j = if h : j < m then c ⟨j, h⟩ else 0 := by
  simp only [mvpolyPolyDef_886, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩ (fun b _ hb => by
      simp only [ite_eq_right_iff]; intro hj; exact absurd (Fin.ext hj.symm) hb) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun b _ => by
      have := b.isLt; simp only [ite_eq_right_iff]; intro hj; omega

theorem nat_deg_le_lem_102 {m : ℕ} (c : Fin m → F) : (mvpolyPolyDef_886 c).natDegree ≤ m - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := a.isLt; omega)

theorem coeff_eq_of_nat_deg_lem_48 (p : F[X]) {m : ℕ} (h : p = 0 ∨ p.natDegree < m) :
    mvpolyPolyDef_886 (fun a : Fin m => p.coeff a) = p := by
  ext j
  rw [coeff_eq_of_mvpoly_poly_lem_348]
  split_ifs with hj
  · rfl
  · rcases h with rfl | h
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem coeff_le_of_deriv_lem {k m : ℕ} (Δ : F[X]) (x : Fin k → F) (y : Fin m → F) (l : ℕ) :
    (mvpolyPolyDef_886 x * derivative Δ - mvpolyPolyDef_886 y * Δ).coeff l =
      ∑ a : Fin k, x a *
        (if (a : ℕ) ≤ l then Δ.coeff (l - a + 1) * (((l - a : ℕ) : F) + 1) else 0) -
      ∑ b : Fin m, y b * (if (b : ℕ) ≤ l then Δ.coeff (l - b) else 0) := by
  simp only [mvpolyPolyDef_886, coeff_sub, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative]

variable [NumberField F] [DecidableEq F] [CharZero F]

theorem matrix_linear_le_lem_942 {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    AbelianHeightsNs166.abelianHeightsDef_28 n b ≤ AbelianHeightsNs166.abelianHeightsDef_28 n' b' := by
  unfold AbelianHeightsNs166.abelianHeightsDef_28
  have := Nat.mul_le_mul hn hb
  exact Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem coeff_le_of_nat_deg_lem_10 (Δ : F[X]) (hΔ : Δ ≠ 0) {D : ℕ} (hD : Δ.natDegree ≤ D) {B : ℝ}
    (hB : ∀ j, ht (Δ.coeff j) ≤ B) (j : ℕ) :
    ht ((radical Δ).coeff j) ≤
      AbelianHeightsNs166.abelianHeightsDef_28 (2 * D + 1) (2 * D + 1) * ((D + 1) * B + 1) := by
  set CoreArithmeticNs646 := Δ.natDegree with hD0
  set r := radical Δ with hr
  set k := r.natDegree with hk
  have h_le_hyp_5516 : k ≤ CoreArithmeticNs646 := natDegree_radical_le
  have hB0 : 0 ≤ B := (log_height_le_lem_88 _).trans (hB 0)
  obtain ⟨w, hw⟩ := divRadical_dvd_derivative Δ
  have hrs : r * derivative Δ = w * Δ := by
    rw [hw]
    conv_rhs => rw [← EuclideanDomain.radical_mul_divRadical (a := Δ)]
    ring
  have h_nat_deg_hyp_52 : w = 0 ∨ w.natDegree < k := by
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    right
    have core_arithmetic_exists_lem_828 : derivative Δ ≠ 0 := fun h => hw0 (by
      rw [h, mul_zero] at hrs
      exact (mul_eq_zero.mp hrs.symm).resolve_right hΔ)
    have hD1 : CoreArithmeticNs646 ≠ 0 := fun h => core_arithmetic_exists_lem_828 (derivative_of_natDegree_zero h)
    have h1 : k + (derivative Δ).natDegree = w.natDegree + CoreArithmeticNs646 := by
      have := congrArg natDegree hrs
      rwa [natDegree_mul radical_ne_zero core_arithmetic_exists_lem_828, natDegree_mul hw0 hΔ] at this
    have h2 : (derivative Δ).natDegree ≤ CoreArithmeticNs646 - 1 := natDegree_derivative_le Δ
    omega
  let z : Fin (CoreArithmeticNs646 + 1) → F := fun c => Δ.coeff c
  let mvpoly_poly_eq_lem_1628 : ℕ → MvPolynomial (Fin (CoreArithmeticNs646 + 1)) ℤ := fun j =>
    if h : j ≤ CoreArithmeticNs646 then MvPolynomial.X ⟨j, by omega⟩ else 0
  have h_step_hyp_54798 : ∀ j, MvPolynomial.aeval z (mvpoly_poly_eq_lem_1628 j) = Δ.coeff j := by
    intro j
    by_cases h : j ≤ CoreArithmeticNs646
    · simp [mvpoly_poly_eq_lem_1628, h, z]
    · simp only [mvpoly_poly_eq_lem_1628, h, dite_false, map_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have h_step_hyp_54842 : ∀ j, Bounded2 1 (mvpoly_poly_eq_lem_1628 j) := by
    intro j
    by_cases h : j ≤ CoreArithmeticNs646
    · simp only [mvpoly_poly_eq_lem_1628, h, dite_true]; exact mvpoly_poly_inj_le_lem_8 _
    · simp only [mvpoly_poly_eq_lem_1628, h, dite_false]; exact mvpoly_poly_le_lem_90 _
  let A : Fin (k + CoreArithmeticNs646) → Fin (k + 1) ⊕ Fin k → MvPolynomial (Fin (CoreArithmeticNs646 + 1)) ℤ := fun l i =>
    Sum.elim (fun a : Fin (k + 1) => if (a : ℕ) ≤ l then
        mvpoly_poly_eq_lem_1628 (l - a + 1) * MvPolynomial.C (((l - a : ℕ) : ℤ) + 1) else 0)
      (fun b : Fin k => if (b : ℕ) ≤ l then -mvpoly_poly_eq_lem_1628 (l - b) else 0) i
  have h_log_hyp_526 : ∀ l i, Bounded2 (k + CoreArithmeticNs646 + 1) (A l i) := by
    intro l i
    cases i with
    | inl a =>
      simp only [A, Sum.elim_inl]
      split_ifs with h
      · have habs : (((l - a : ℕ) : ℤ) + 1).natAbs ≤ 2 ^ (k + CoreArithmeticNs646) := by
          have : (((l - a : ℕ) : ℤ) + 1).natAbs = l - a + 1 := by omega
          rw [this]
          exact (show (l : ℕ) - a + 1 ≤ k + CoreArithmeticNs646 by omega).trans Nat.lt_two_pow_self.le
        exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (h_step_hyp_54842 _) (mvpoly_poly_tot_deg_le_lem_60 _ habs))
      · exact mvpoly_poly_le_lem_90 _
    | inr b =>
      simp only [A, Sum.elim_inr]
      split_ifs
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_tot_deg_eq_lem_20 (h_step_hyp_54842 _))
      · exact mvpoly_poly_le_lem_90 _
  have h_step_hyp_20072 : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : Fin (k + CoreArithmeticNs646)),
      ∑ i, MvPolynomial.aeval z (A l i) * x i =
        (mvpolyPolyDef_886 (fun a => x (Sum.inl a)) * derivative Δ -
          mvpolyPolyDef_886 (fun b => x (Sum.inr b)) * Δ).coeff l := by
    intro x l
    rw [coeff_le_of_deriv_lem, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
    · simp only [A, Sum.elim_inl]
      split_ifs
      · simp [h_step_hyp_54798, mul_comm]
      · simp
    · simp only [A, Sum.elim_inr]
      split_ifs
      · simp [h_step_hyp_54798, mul_comm]
      · simp
  have h_mem_hyp_1406 : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : ℕ), k + CoreArithmeticNs646 ≤ l →
      (mvpolyPolyDef_886 (fun a => x (Sum.inl a)) * derivative Δ -
          mvpolyPolyDef_886 (fun b => x (Sum.inr b)) * Δ).coeff l = 0 := by
    intro x l hl
    rw [coeff_le_of_deriv_lem]
    rw [Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun b _ => ?_, sub_zero]
    · have := b.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · have := a.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  let i₀ : Fin (k + 1) ⊕ Fin k := Sum.inl (Fin.last k)
  let v : Fin (k + 1) ⊕ Fin k → F := Sum.elim (fun a => r.coeff a) (fun b => w.coeff b)
  have hv₀ : v i₀ = 1 := (nat_deg_ne_zero_lem_24 Δ).coeff_natDegree
  have core_arithmetic_eq_lem_15176 : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0 := by
    intro l
    rw [h_step_hyp_20072]
    have e1 : mvpolyPolyDef_886 (fun a : Fin (k + 1) => v (Sum.inl a)) = r :=
      coeff_eq_of_nat_deg_lem_48 r (Or.inr (by omega))
    have e2 : mvpolyPolyDef_886 (fun b : Fin k => v (Sum.inr b)) = w := coeff_eq_of_nat_deg_lem_48 w h_nat_deg_hyp_52
    rw [e1, e2, hrs, sub_self, coeff_zero]
  have huniq : ∀ x : Fin (k + 1) ⊕ Fin k → F,
      (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0 := by
    intro x hx hx0
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : mvpolyPolyDef_886 (fun a => x (Sum.inl a)) * derivative Δ =
        mvpolyPolyDef_886 (fun b => x (Sum.inr b)) * Δ := by
      rw [← sub_eq_zero]
      ext l
      rw [coeff_zero]
      by_cases hl : l < k + CoreArithmeticNs646
      · rw [show l = ((⟨l, hl⟩ : Fin (k + CoreArithmeticNs646)) : ℕ) from rfl, ← h_step_hyp_20072 x ⟨l, hl⟩]
        exact hx ⟨l, hl⟩
      · exact h_mem_hyp_1406 x l (by omega)
    have hdvd := deriv_dvd_lem_8 Δ _ _ matrix_linear_eq_of_mvpoly_poly_lem_444
    have hr0 : mvpolyPolyDef_886 (fun a => x (Sum.inl a)) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have h1 : k ≤ (mvpolyPolyDef_886 (fun a => x (Sum.inl a))).natDegree := natDegree_le_of_dvd hdvd coeff_ne_zero_of_val_lem
      have h2 : (mvpolyPolyDef_886 (fun a => x (Sum.inl a))).natDegree ≤ k + 1 - 1 :=
        nat_deg_le_lem_102 (fun a => x (Sum.inl a))
      have h3 : (mvpolyPolyDef_886 (fun a => x (Sum.inl a))).coeff k = 0 := by
        rw [coeff_eq_of_mvpoly_poly_lem_348]
        simp only [show k < k + 1 by omega, ↓reduceDIte]
        exact hx0
      have h4 : (mvpolyPolyDef_886 (fun a => x (Sum.inl a))).natDegree = k := by omega
      exact coeff_ne_zero_of_val_lem (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h4, h3]))
    have polynomial_rings_eq_lem_1442 : mvpolyPolyDef_886 (fun b => x (Sum.inr b)) = 0 := by
      rw [hr0, zero_mul] at matrix_linear_eq_of_mvpoly_poly_lem_444
      exact (mul_eq_zero.mp matrix_linear_eq_of_mvpoly_poly_lem_444.symm).resolve_right hΔ
    funext i
    cases i with
    | inl a =>
      have := congrArg (fun p => p.coeff a) hr0
      simpa [coeff_eq_of_mvpoly_poly_lem_348, a.isLt] using this
    | inr b =>
      have := congrArg (fun p => p.coeff b) polynomial_rings_eq_lem_1442
      simpa [coeff_eq_of_mvpoly_poly_lem_348, b.isLt] using this
  have hsum : ∑ c, ht (z c) ≤ (D + 1) * B := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin (CoreArithmeticNs646 + 1), B := Finset.sum_le_sum fun c _ => hB _
      _ = (CoreArithmeticNs646 + 1 : ℕ) * B := by simp
      _ ≤ (D + 1) * B := by gcongr; push_cast; exact_mod_cast (by omega : CoreArithmeticNs646 + 1 ≤ D + 1)
  have hC : AbelianHeightsNs166.abelianHeightsDef_28 (Fintype.card (Fin (k + 1) ⊕ Fin k)) (k + CoreArithmeticNs646 + 1) ≤
      AbelianHeightsNs166.abelianHeightsDef_28 (2 * D + 1) (2 * D + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact matrix_linear_le_lem_942 (by omega) (by omega)
  have hpos : 0 ≤ (AbelianHeightsNs166.abelianHeightsDef_28 (2 * D + 1) (2 * D + 1) : ℝ) * ((D + 1) * B + 1) := by
    positivity
  by_cases hj : j ≤ k
  · have key := card_sum_le_of_mvpoly_poly_lem A h_log_hyp_526 z v i₀ hv₀ core_arithmetic_eq_lem_15176 huniq (Sum.inl ⟨j, by omega⟩)
    calc ht (r.coeff j) = ht (v (Sum.inl ⟨j, by omega⟩)) := rfl
      _ ≤ _ := key
      _ ≤ _ := mul_le_mul (by exact_mod_cast hC) (by linarith [hsum])
          (by have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => log_height_le_lem_88 (z c); linarith)
          (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mvpoly_poly_sum_ne_zero_lem_2]
    exact hpos

end h_step_hyp_58872

end Corollaries.Curves.MatrixLinearRadicalNs
