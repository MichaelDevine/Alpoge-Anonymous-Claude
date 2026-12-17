module
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open MvPolynomial
open Fintype (card)
open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18)

namespace IntermediateFieldMvpolyNs69


theorem of_mvpoly_lem_93 {σ : Type} {c f : MvPolynomial σ ℚ} {m n : ℕ}
    (hf : f.IsHomogeneous m) (hmn : m ≤ n) :
    homogeneousComponent n (c * f) = homogeneousComponent (n - m) c * f := by
  conv_lhs => rw [← sum_homogeneousComponent c, Finset.sum_mul, map_sum]
  have key : ∀ e, homogeneousComponent n (homogeneousComponent e c * f) =
      if e = n - m then homogeneousComponent e c * f else 0 := by
    intro e
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous e c).mul hf)]
    by_cases he : e = n - m
    · simp [he, Nat.sub_add_cancel hmn]
    · have aux_sym_8036 : n ≠ e + m := by omega
      simp [he, aux_sym_8036]
  simp_rw [key]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

theorem aux_lem_31713 {ι κ : Type} [Fintype ι] (f : κ → MvPolynomial ι ℚ)
    (h : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) (i : ι) :
    ∃ N, (X i : MvPolynomial ι ℚ) ^ N ∈ Ideal.span (Set.range f) := by
  have hmem : (X i : MvPolynomial ι ℚ) ∈
      vanishingIdeal ℚ (zeroLocus (AlgebraicClosure ℚ) (Ideal.span (Set.range f))) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have : x = 0 := h x fun k => hx (f k) (Ideal.subset_span ⟨k, rfl⟩)
    simp [this]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  exact hmem

theorem mvpoly_sum_eq_of_ideal_lem_2 {ι κ : Type} [Fintype κ] {m N : ℕ} (f : κ → MvPolynomial ι ℚ)
    (hf : ∀ k, (f k).IsHomogeneous m) (hmN : m ≤ N) (p : MvPolynomial ι ℚ) (hp : p.IsHomogeneous N)
    (h : p ∈ Ideal.span (Set.range f)) :
    ∃ b : κ → MvPolynomial ι ℚ, (∀ k, (b k).IsHomogeneous (N - m)) ∧ p = ∑ k, b k * f k := by
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp h
  refine ⟨fun k => homogeneousComponent (N - m) (c k), fun k => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hN : homogeneousComponent N p = p := by
    simpa using homogeneousComponent_of_mem (m := N) ((mem_homogeneousSubmodule N p).mpr hp)
  rw [← hN, ← hc, map_sum]
  exact Finset.sum_congr rfl fun k _ => of_mvpoly_lem_93 (hf k) hmN

theorem mem_of_intermediate_field_mvpoly_lem_4 {ι K : Type} [Field K] [Algebra ℚ K] {L : IntermediateField ℚ K}
    {S : Subalgebra L K} (φ : MvPolynomial ι ℚ →ₐ[ℚ] K) (N : Submodule S K) (p : MvPolynomial ι ℚ)
    (hp : ∀ μ ∈ p.support, φ (monomial μ 1) ∈ N) : φ p ∈ N := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hq : algebraMap ℚ K (p.coeff μ) ∈ S := S.algebraMap_mem (⟨_, L.algebraMap_mem (p.coeff μ)⟩ : L)
  have : φ (monomial μ (p.coeff μ)) = (⟨_, hq⟩ : S) • φ (monomial μ 1) := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    show _ = algebraMap ℚ K (p.coeff μ) * _
    rw [← AlgHom.commutes φ, ← map_mul, algebraMap_eq, C_mul_monomial, mul_one]
  rw [this]
  exact N.smul_mem _ (hp μ hμ)

theorem of_intermediate_field_mvpoly_lem_4 {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ} (hm : 1 ≤ m)
    (f : κ → MvPolynomial ι ℚ) (hf : ∀ k, (f k).IsHomogeneous m)
    (hz : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0)
    {K : Type} [Field K] [Algebra ℚ K] (φ : MvPolynomial ι ℚ →ₐ[ℚ] K) (L : IntermediateField ℚ K) (i : ι) :
    IsIntegral (Algebra.adjoin L (Set.range fun k => φ (f k))) (φ (X i)) := by
  set S := Algebra.adjoin L (Set.range fun k => φ (f k))
  choose h_step_24899 h_step_19525 using aux_lem_31713 f hz
  set aux_sym_3759 := m + ∑ j, h_step_24899 j
  have aux_sym_5406 : ∀ j, (X j : MvPolynomial ι ℚ) ^ aux_sym_3759 ∈ Ideal.span (Set.range f) := fun j => by
    have hle : h_step_24899 j ≤ aux_sym_3759 := le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    rw [← Nat.sub_add_cancel hle, pow_add]
    exact Ideal.mul_mem_left _ _ (h_step_19525 j)
  choose b hb h_step_46079 using fun j => mvpoly_sum_eq_of_ideal_lem_2 f hf (Nat.le_add_right m _) _
    (isHomogeneous_X_pow j aux_sym_3759) (aux_sym_5406 j)
  let gen : (ι → Fin aux_sym_3759) → K := fun e => φ (monomial (Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ)) 1)
  set N : Submodule S K := Submodule.span S (Set.range gen)
  have aux_sym_3593 : ∀ k, φ (f k) ∈ S := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  have hmono : ∀ d (μ : ι →₀ ℕ), μ.degree = d → φ (monomial μ 1) ∈ N := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro μ hμ
      by_cases h_step_41736 : ∀ j, μ j < aux_sym_3759
      · refine Submodule.subset_span ⟨fun j => ⟨μ j, h_step_41736 j⟩, ?_⟩
        simp only [gen]
        congr 3
        ext j
        simp
      push Not at h_step_41736
      obtain ⟨j, hj⟩ := h_step_41736
      set μ' := μ - Finsupp.single j aux_sym_3759
      have hμ' : μ' + Finsupp.single j aux_sym_3759 = μ := by
        ext l
        by_cases hl : l = j
        · subst hl; simp [μ', hj]
        · simp [μ', Ne.symm hl]
      have aux_sym_8921 : μ'.degree + aux_sym_3759 = d := by
        have := congrArg Finsupp.degree hμ'
        rw [map_add, Finsupp.degree_single] at this
        omega
      have heq : φ (monomial μ 1) = ∑ k, φ (f k) * φ (b j k * monomial μ' 1) := by
        rw [← hμ', monomial_add_single, mul_comm, h_step_46079 j, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← map_mul]
        ring_nf
      rw [heq]
      refine Submodule.sum_mem _ fun k _ => ?_
      have aux_sym_7472 : φ (b j k * monomial μ' 1) ∈ N := by
        have hhom : (b j k * monomial μ' 1).IsHomogeneous (aux_sym_3759 - m + μ'.degree) :=
          (hb j k).mul (isHomogeneous_monomial _ rfl)
        refine mem_of_intermediate_field_mvpoly_lem_4 φ N _ fun ν hν => ih (aux_sym_3759 - m + μ'.degree) ?_ ν ?_
        · omega
        · have := hhom (mem_support_iff.mp hν)
          have e : ν.degree = Finsupp.weight 1 ν := by rw [Finsupp.degree_eq_weight_one]; rfl
          rw [e]
          exact this
      have : φ (f k) * φ (b j k * monomial μ' 1) = (⟨_, aux_sym_3593 k⟩ : S) • φ (b j k * monomial μ' 1) := by
        rw [Subalgebra.smul_def, smul_eq_mul]
      rw [this]
      exact N.smul_mem _ aux_sym_7472
  have aux_sym_3246 : ∀ p : MvPolynomial ι ℚ, φ p ∈ N := fun p =>
    mem_of_intermediate_field_mvpoly_lem_4 φ N p fun μ _ => hmono _ μ rfl
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range _)) _ ?_
  · intro hbot
    have h1 := aux_sym_3246 1
    rw [hbot, map_one, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · intro n hn
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      rw [smul_eq_mul, ← map_mul]
      exact aux_sym_3246 _
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact N.smul_mem r hx


theorem le_of_poly_coeff_lem_14 {e : ℕ} (u : Polynomial ℤ) (hu : u ≠ 0)
    (hs : ∑ n ∈ u.support, (u.coeff n).natAbs ≤ 2 ^ e) (q : ℚ) (hq : Polynomial.aeval q u = 0) :
    q.den ≤ 2 ^ e ∧ |q| ≤ 2 ^ e := by
  have hl : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu
  set d := u.natDegree with hd
  have hsum : ∑ n ∈ Finset.range (d + 1), (u.coeff n).natAbs ≤ 2 ^ e := by
    rwa [← Finset.sum_subset (Polynomial.supp_subset_range_natDegree_succ (p := u))
      fun n _ hn => by simp [Polynomial.notMem_support_iff.mp hn]]
  rw [Finset.sum_range_succ] at hsum
  have hL : 1 ≤ (u.coeff d).natAbs := Int.natAbs_pos.mpr hl
  refine ⟨?_, ?_⟩
  · have h1 := Int.natAbs_dvd_natAbs.mpr (den_dvd_of_is_root (A := ℤ) (K := ℚ) hq)
    rw [Rat.isFractionRingDen] at h1
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hl) h1).trans (by rw [Polynomial.leadingCoeff, ← hd]; omega)
  by_cases aux_sym_1386 : |q| ≤ 1
  · exact aux_sym_1386.trans (one_le_pow₀ (by norm_num))
  replace aux_sym_1386 := not_le.mp aux_sym_1386
  have aux_sym_6653 : 0 < d := by
    by_contra h0
    have h_step_51736 : u.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h_step_51736, Polynomial.aeval_C] at hq
    apply hl
    simp only [Polynomial.leadingCoeff, h_step_51736]
    simpa using hq
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, ← hd] at hq
  set S : ℕ := ∑ n ∈ Finset.range d, (u.coeff n).natAbs
  have aux_sym_2439 : (0 : ℚ) < |q| := by linarith
  have key : |q| ^ d ≤ (S : ℚ) * |q| ^ (d - 1) := by
    calc |q| ^ d ≤ ((u.coeff d).natAbs : ℚ) * |q| ^ d := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hL)
      _ = |u.coeff d • q ^ d| := by rw [zsmul_eq_mul, abs_mul, abs_pow]; simp
      _ = |∑ n ∈ Finset.range d, u.coeff n • q ^ n| := by rw [eq_neg_of_add_eq_zero_right hq, abs_neg]
      _ ≤ ∑ n ∈ Finset.range d, |u.coeff n • q ^ n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range d, ((u.coeff n).natAbs : ℚ) * |q| ^ (d - 1) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [zsmul_eq_mul, abs_mul, abs_pow]
          refine mul_le_mul (by simp) (pow_le_pow_right₀ aux_sym_1386.le (by simp at hn; omega)) (by positivity) (by positivity)
      _ = (S : ℚ) * |q| ^ (d - 1) := by rw [← Finset.sum_mul]; push_cast [S]; rfl
  have h_step_32101 : |q| ≤ S := by
    have : |q| ^ d = |q| * |q| ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this] at key
    exact le_of_mul_le_mul_right key (by positivity)
  exact h_step_32101.trans (by exact_mod_cast (show S ≤ 2 ^ e by omega))

theorem option_aeval_eq_of_mvpoly_lem_10 {τ K : Type} [CommRing K] (x : K) (y : τ → K) (H : MvPolynomial (Option τ) ℤ) :
    aeval (fun o : Option τ => o.elim x y) H = (optionEquivLeft ℤ τ H).eval₂ (aeval y).toRingHom x := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact (map_intCast (Polynomial.eval₂RingHom (aeval (R := ℤ) y).toRingHom x) a).symm
  | add p r hp hr => simp [hp, hr]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aux_lem_9603 {τ K : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {e : ℕ}
    (q : ℚ) (h : aux_sym_9536 e y (algebraMap ℚ K q)) : q.den ≤ 2 ^ e ∧ q.num.natAbs ≤ 2 ^ (2 * e) := by
  classical
  obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := h
  obtain ⟨P, h_step_45036⟩ : ∃ P, P = optionEquivLeft ℤ τ H := ⟨_, rfl⟩
  have hPc : ∀ n b, (P.coeff n).coeff b = H.coeff (Finsupp.optionElim n b) := by
    intro n b; rw [h_step_45036, optionEquivLeft_coeff_coeff]
  have hP : P ≠ 0 := h_step_45036 ▸ (map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).mpr h_step_8519
  obtain ⟨n0, aux_sym_1930⟩ : ∃ n, P.coeff n ≠ 0 := by
    by_contra hc
    exact hP (Polynomial.ext fun n => by simpa using not_exists.mp hc n)
  obtain ⟨β, hβ⟩ : ∃ β, (P.coeff n0).coeff β ≠ 0 := by
    by_contra hc
    exact aux_sym_1930 (MvPolynomial.ext _ _ fun b => by simpa using not_exists.mp hc b)
  obtain ⟨u, hu⟩ : ∃ u : Polynomial ℤ, u = ∑ n ∈ P.support, Polynomial.monomial n ((P.coeff n).coeff β) :=
    ⟨_, rfl⟩
  have hcu : ∀ n, u.coeff n = H.coeff (Finsupp.optionElim n β) := by
    intro n
    rw [← hPc, hu, Polynomial.finsetSum_coeff]
    by_cases hn : P.coeff n = 0
    · simp [Polynomial.coeff_monomial, hn]
    · simp [Polynomial.coeff_monomial, hn]
  have hu0 : u ≠ 0 := fun h0 => hβ (by rw [hPc, ← hcu, h0, Polynomial.coeff_zero])
  have hs : ∑ n ∈ u.support, (u.coeff n).natAbs ≤ 2 ^ e := by
    calc ∑ n ∈ u.support, (u.coeff n).natAbs
        = ∑ s ∈ u.support.image (fun n => Finsupp.optionElim n β), (H.coeff s).natAbs := by
          rw [Finset.sum_image]
          · simp [hcu]
          · intro a _ b _ hab
            simpa using congrArg (· none) hab
      _ ≤ ∑ s ∈ H.support, (H.coeff s).natAbs := Finset.sum_le_sum_of_subset (by
          intro s hs
          simp only [Finset.mem_image, Polynomial.mem_support_iff] at hs
          obtain ⟨n, hn, rfl⟩ := hs
          rw [hcu] at hn
          exact mem_support_iff.mpr hn)
      _ ≤ 2 ^ e := h_step_53716.2
  have aux_sym_5102 : Polynomial.aeval q u = 0 := by
    have hQ : aeval y (∑ n ∈ P.support, C (q ^ n) * map (algebraMap ℤ ℚ) (P.coeff n)) = 0 := by
      rw [← h_step_42719, option_aeval_eq_of_mvpoly_lem_10, ← h_step_45036, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, aeval_C, aeval_map_algebraMap, map_pow, mul_comm]
      rfl
    have h0 := congrArg (fun p : MvPolynomial τ ℚ => p.coeff β) (hy.eq_zero_of_aeval_eq_zero _ hQ)
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at h0
    rw [hu, map_sum]
    simpa [Polynomial.aeval_monomial, mul_comm] using h0
  obtain ⟨hden, habs⟩ := le_of_poly_coeff_lem_14 u hu0 hs q aux_sym_5102
  refine ⟨hden, ?_⟩
  have h1 : (q.num.natAbs : ℚ) = |q| * q.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have h2 : (q.num.natAbs : ℚ) ≤ 2 ^ (2 * e) := by
    rw [h1, two_mul, pow_add]
    exact mul_le_mul habs (by exact_mod_cast hden) (by positivity) (by positivity)
  exact_mod_cast h2

theorem aeval_of_mvpoly_lem_77 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ} (P : MvPolynomial τ ℤ)
    (hP : aux_sym_388 g P) (hP0 : constantCoeff P = 0) : aux_sym_9536 (g + 1) y (aeval y P) := by
  classical
  refine ⟨X none - rename some P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (aeval fun o : Option τ => o.elim (1 : K) fun _ => 0) h0
    simp only [map_sub, aeval_X, aeval_rename, map_zero] at this
    have h1 : aeval ((fun o : Option τ => o.elim (1 : K) fun _ => 0) ∘ some) P = 0 := by
      have : ((fun o : Option τ => o.elim (1 : K) fun _ => 0) ∘ some) = fun _ => 0 := rfl
      rw [this, aeval_zero', hP0, map_zero]
    simp [h1] at this
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; omega
    · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · have h := aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.le_of_mvpoly_lem_32 (X none : MvPolynomial (Option τ) ℤ) (-(rename some P))
    rw [← sub_eq_add_neg, aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.eq_of_mvpoly_lem_133] at h
    have hX : mvpolyCoeffSumDef_18 (X none : MvPolynomial (Option τ) ℤ) = 1 := by
      rw [X, aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_lem_10125]; rfl
    have hr : mvpolyCoeffSumDef_18 (rename some P) = mvpolyCoeffSumDef_18 P := by
      unfold mvpolyCoeffSumDef_18
      rw [support_rename_of_injective (Option.some_injective _), Finset.sum_image]
      · exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain _ (Option.some_injective _)]
      · intro a _ b _ hab; exact Finsupp.mapDomain_injective (Option.some_injective _) hab
    have hP2 : mvpolyCoeffSumDef_18 P ≤ 2 ^ g := hP.2
    change mvpolyCoeffSumDef_18 _ ≤ _
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    rw [pow_succ]; omega
  · simp [aeval_rename, Function.comp_def]

theorem mvpoly_poly_eq_zero_of_card_lem_3 (G : ℕ → ℕ) (hI : AuxNs32.Integral G) {g m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {K : Type} [Field K] [CharZero K] (φ : MvPolynomial ι ℚ →ₐ[ℚ] K) (hφ : Function.Injective φ)
    (f : κ → MvPolynomial ι ℤ) (hcard : card ι + card κ ≤ g) (hm : 1 ≤ m)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ aux_sym_388 g (f k))
    (hz : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) (i : ι) :
    ∃ W : Polynomial (MvPolynomial κ ℚ), W.Monic ∧ W.natDegree ≤ G (g + 1) ∧
      (∀ j, (W.coeff j).totalDegree ≤ G (g + 1) ∧ ∀ a, ((W.coeff j).coeff a).den ≤ 2 ^ G (g + 1) ∧
        ((W.coeff j).coeff a).num.natAbs ≤ 2 ^ (2 * G (g + 1))) ∧
      Polynomial.eval₂ (aeval fun k => map (algebraMap ℤ ℚ) (f k)).toRingHom (X i) W = 0 := by
  classical
  set aux_sym_3294 : κ → MvPolynomial ι ℚ := fun k => map (algebraMap ℤ ℚ) (f k) with h_step_34161
  have hind : AlgebraicIndependent ℚ fun j => φ (X j) :=
    (MvPolynomial.algebraicIndependent_X ι ℚ).map' hφ
  let E : AuxNs1828 := { K := K, τ := ι, y := fun j => φ (X j), indep := hind }
  let c : Empty → K := Empty.elim
  let z : κ → K := fun k => φ (aux_sym_3294 k)
  have hφa : ∀ P : MvPolynomial ι ℤ, aeval E.y P = φ (map (algebraMap ℤ ℚ) P) := by
    intro P
    have h : (aeval E.y).toRingHom = φ.toRingHom.comp (map (algebraMap ℤ ℚ)) :=
      MvPolynomial.ringHom_ext (fun n => by simp) (fun j => by simp [E])
    exact congrArg (fun F : MvPolynomial ι ℤ →+* K => F P) h
  have hg1 : 1 ≤ g := by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega
  have hFc : E.AuxStruct302 (g + 1) c := ⟨by change card ι ≤ g + 1; omega, by simp, fun l => l.elim⟩
  have h_step_9177 : E.AuxStruct302 (g + 1) z := by
    refine ⟨by change card ι ≤ g + 1; omega, by omega, fun k => ?_⟩
    have h := aeval_of_mvpoly_lem_77 E.y (f k) (hf k).2 ?_
    · rwa [hφa] at h
    · have := (hf k).1.coeff_eq_zero (d := 0) (by simp; omega)
      simpa [constantCoeff] using this
  have hx : aux_sym_9536 (g + 1) E.y (E.y i) := by
    have h := aeval_of_mvpoly_lem_77 (g := g) E.y (X i : MvPolynomial ι ℤ) ⟨by rw [totalDegree_X]; omega, ?_⟩ (by simp)
    · rwa [aeval_X] at h
    · have : mvpolyCoeffSumDef_18 (X i : MvPolynomial ι ℤ) = 1 := by rw [X, aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_lem_10125]; rfl
      change mvpolyCoeffSumDef_18 _ ≤ _
      rw [this]; exact Nat.one_le_two_pow
  have h_step_28206 : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (aux_sym_3294 k) = 0) → x = 0 := fun x hx =>
    hz x fun k => by have := hx k; rwa [MvPolynomial.aeval_map_algebraMap] at this
  have hint := of_intermediate_field_mvpoly_lem_4 hm aux_sym_3294 (fun k => (hf k).1.map _) h_step_28206 φ (gen c) i
  obtain ⟨W, h_step_16576, aux_sym_8921, aux_sym_8282, aux_sym_398⟩ := hI E (g + 1) Empty κ c z (E.y i) hFc h_step_9177 hx hint
  have hbot : gen c = ⊥ := by
    simp [gen, c, Set.range_eq_empty]
  let ψ : gen c →+* ℚ :=
    (IntermediateField.botEquiv ℚ K).toRingHom.comp (IntermediateField.equivOfEq hbot).toRingHom
  have hψ : ∀ t : gen c, algebraMap ℚ K (ψ t) = t := by
    intro t
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (IntermediateField.equivOfEq hbot t).2
    have hu : IntermediateField.equivOfEq hbot t = algebraMap ℚ (⊥ : IntermediateField ℚ K) q :=
      Subtype.ext hq.symm
    change algebraMap ℚ K (IntermediateField.botEquiv ℚ K (IntermediateField.equivOfEq hbot t)) = t
    rw [hu, IntermediateField.botEquiv_def]
    exact hq.trans rfl
  have hcomp : ((φ : MvPolynomial ι ℚ →+* K).comp (aeval aux_sym_3294).toRingHom).comp (MvPolynomial.map ψ) =
      (aeval z).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun t => ?_) (fun k => ?_)
    · simp [hψ]
    · simp [z]
  refine ⟨W.map (MvPolynomial.map ψ), h_step_16576.map _, Polynomial.natDegree_map_le.trans aux_sym_8921, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    refine ⟨(Finset.sup_mono (support_map_subset ψ _)).trans (aux_sym_8282 j).1, fun a => ?_⟩
    rw [coeff_map]
    exact aux_lem_9603 hind _ (by rw [hψ]; exact (aux_sym_8282 j).2 a)
  · apply hφ
    rw [map_zero, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcomp]
    exact aux_sym_398

theorem aux_lem_4896 (G : ℕ → ℕ) (hI : AuxNs32.Integral G) {g m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι ℤ) (hcard : card ι + card κ ≤ g) (hm : 1 ≤ m)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ aux_sym_388 g (f k))
    (hz : ∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) (i : ι) :
    ∃ W : Polynomial (MvPolynomial κ ℚ), W.Monic ∧ W.natDegree ≤ G (g + 1) ∧
      (∀ j, (W.coeff j).totalDegree ≤ G (g + 1) ∧ ∀ a, ((W.coeff j).coeff a).den ≤ 2 ^ G (g + 1) ∧
        ((W.coeff j).coeff a).num.natAbs ≤ 2 ^ (2 * G (g + 1))) ∧
      Polynomial.eval₂ (aeval fun k => map (algebraMap ℤ ℚ) (f k)).toRingHom (X i) W = 0 := by
  let K := FractionRing (MvPolynomial ι ℚ)
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  exact mvpoly_poly_eq_zero_of_card_lem_3 G hI (algebraMap (MvPolynomial ι ℚ) K).toRatAlgHom
    (IsFractionRing.injective (MvPolynomial ι ℚ) K) f hcard hm hf hz i

end IntermediateFieldMvpolyNs69
end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
