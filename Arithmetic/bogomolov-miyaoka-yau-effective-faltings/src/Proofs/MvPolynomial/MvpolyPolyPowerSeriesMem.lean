import Proofs.MvPolynomial.MvpolyPolyLaurent3
import Proofs.MvPolynomial.MvpolyLaurentMatrixEq6
import Proofs.MvPolynomial.MvpolyLaurentAlgHomEq

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPolyNs14

open aux_sym_5167.aux_sym_7962.AuxNs1513 aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPowerSeriesNs
  aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPolyNs83

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

variable {δ : ℕ} {G : AuxNs781 K} {X : Fin 3 → K⸨X⸩} {E : ℕ → AuxNs781 K}

private lemma laurent_submodule_mem_lem (hP : laurentCoeffFinsuppDef δ G X) (N a k : ℕ) (hk : k < δ) (c : K) :
    HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) ∈
      Subalgebra.toSubmodule (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range ⊔
        Subalgebra.toSubmodule (mvpolyLaurentSubalgebraDef X) ⊔ Submodule.span K (Set.range (laurentDef_16 δ X)) := by
  have hs : ∀ i : ℕ, HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ i = HahnSeries.single ((i : ℤ) - N) 1 := by
    intro i
    rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
    congr 1
    · ring_nf
    · simp
  rcases le_or_gt N a with h | h
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    refine ⟨C c * MvPolynomial.X 0 ^ (a - N) * MvPolynomial.X 2 ^ k, ?_⟩
    have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
    rw [e1, hs, show ((a : ℤ) - N) = ((a - N : ℕ) : ℤ) by omega]
    have : HahnSeries.single (((a - N : ℕ) : ℤ)) (1 : K) = X 0 ^ (a - N) := by
      rw [hP.2.2.2.1, HahnSeries.single_pow]; simp
    rw [this]
    simp
  rcases le_or_gt (a + k) N with h' | h'
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
    refine ⟨N - a, C c * MvPolynomial.X 2 ^ k * MvPolynomial.X 1 ^ (N - a - k), ?_, ?_⟩
    · have h1 := (isHomogeneous_C (Fin 3) c).mul ((isHomogeneous_X_pow (R := K) 2 k).mul
        (isHomogeneous_X_pow (R := K) 1 (N - a - k)))
      rw [mul_assoc]
      convert h1 using 1
      omega
    · have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) *
          X 0 ^ (N - a) = algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ (a + (N - a))) *
            X 2 ^ k := by ring
      rw [e1, hs, show ((a + (N - a) : ℕ) : ℤ) - N = 0 by omega]
      simp [hP.2.2.2.2.1]
  ·
    refine Submodule.mem_sup_right ?_
    have hmem : (⟨k, N - a⟩ : (_ : ℕ) × ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (aux_sym_1882 δ).symm ⟨_, hmem⟩
    have hι : (aux_sym_1882 δ ι : (_ : ℕ) × ℕ) = ⟨k, N - a⟩ := by simp [ι]
    have : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * laurentDef_16 δ X ι := by
      rw [laurentDef_16, hι]
      dsimp only
      have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
          algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
      rw [e1, hs, show ((a : ℤ) - N) = -(((N - a : ℕ) : ℤ)) by omega]
      ring
    rw [this, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self ι))

lemma laurent_submodule_le_lem (hP : laurentCoeffFinsuppDef δ G X) :
    Subalgebra.toSubmodule (mvpolyLaurentAlgHomDef X) ≤ Subalgebra.toSubmodule (aeval X : AuxNs781 K →ₐ[K] K⸨X⸩).range ⊔
      Subalgebra.toSubmodule (mvpolyLaurentSubalgebraDef X) ⊔
      Submodule.span K (Set.range (laurentDef_16 δ X)) := by
  rintro q ⟨N, F, hF⟩
  have hδ : 0 < δ := MvpolyLaurentNs17.lt_of_laurent_lem_2 hP
  obtain ⟨aux_sym_849, aux_sym_8921, hF0⟩ := MvpolyLaurentNs17.aux_lem_15611 hP hδ F
  have hF' : aeval X F = q * X 0 ^ N := hF
  have hq : q = HahnSeries.single (-(N : ℤ)) (1 : K) * aeval X aux_sym_849 := by
    rw [hF0, hF', mul_left_comm, laurent_eq_lem_6 hP, mul_one]
  have hsum : aeval X aux_sym_849 = ∑ m ∈ aux_sym_849.support, algebraMap K K⸨X⸩ (aux_sym_849.coeff m) * X 0 ^ m 0 * X 2 ^ m 2 := by
    conv_lhs => rw [aux_sym_849.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three, hP.2.2.2.2.1, one_pow, mul_one, mul_assoc]
  rw [hq, hsum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  exact laurent_submodule_mem_lem hP N (m 0) (m 2) ((degreeOf_lt_iff hδ).mp aux_sym_8921 m hm) _

private lemma eq_of_laurent_lem_5 (y : K⸨X⸩) (n : ℕ) : (y ^ n).leadingCoeff = y.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]

private lemma coeff_eq_of_laurent_lem_8 (y : K⸨X⸩) (n : ℕ) : (y ^ n).coeff (n • y.order) = y.leadingCoeff ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := HahnSeries.coeff_mul_order_add_order (y ^ n) y
    rw [HahnSeries.order_pow] at h
    rw [pow_succ, succ_nsmul, h, eq_of_laurent_lem_5, pow_succ]

private lemma alg_hom_coeff_eq_lem_8 (c : K) (x : K⸨X⸩) (a : ℤ) :
    (algebraMap K K⸨X⸩ c * x).coeff a = c * x.coeff a := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  simp

private lemma of_laurent_lem_40 {y : K⸨X⸩} (hy : y ≠ 0) (ho : y.order < 0) : ¬ IsIntegral K y := by
  rintro ⟨p, aux_sym_6094, hpy⟩
  set n := p.natDegree
  have hsum : (Polynomial.aeval y p).coeff (n • y.order) = y.leadingCoeff ^ n := by
    rw [Polynomial.aeval_eq_sum_range,
      Finset.sum_congr rfl (fun i _ => Algebra.smul_def (p.coeff i) (y ^ i)),
      HahnSeries.coeff_sum, Finset.sum_eq_single n]
    · rw [alg_hom_coeff_eq_lem_8, aux_sym_6094.coeff_natDegree, one_mul, coeff_eq_of_laurent_lem_8]
    · intro i hi aux_sym_7472
      have hlt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) aux_sym_7472
      rw [alg_hom_coeff_eq_lem_8, HahnSeries.coeff_eq_zero_of_lt_order, mul_zero]
      rw [HahnSeries.order_pow, nsmul_eq_mul, nsmul_eq_mul]
      have : (i : ℤ) < n := by exact_mod_cast hlt
      nlinarith
    · intro h
      exact absurd (Finset.self_mem_range_succ n) h
  have h0 : (Polynomial.aeval y p) = 0 := hpy
  rw [h0, HahnSeries.coeff_zero] at hsum
  exact pow_ne_zero n (HahnSeries.leadingCoeff_ne_zero.mpr hy) hsum.symm

lemma of_coeff_sum_lem_2
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • auxDef_10865 δ E n) = 0 →
      ∃ y ∈ aux_decl_46 X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    ¬ Module.Finite K (aux_decl_46 X) := by
  intro hfin
  have h_step_32633 : ¬ LinearIndependent K (fun i : Fin (aux_sym_2928 δ + 1) => auxDef_10865 δ E i) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨w, hw, i0, aux_sym_8999⟩ := Fintype.not_linearIndependent_iff.mp h_step_32633
  let f : ℕ → K := fun n => if h : n < aux_sym_2928 δ + 1 then w ⟨n, h⟩ else 0
  have hf : ∀ n, f n ≠ 0 → n ∈ Finset.range (aux_sym_2928 δ + 1) := by
    intro n hn
    by_contra h
    exact hn (dif_neg (fun h' => h (Finset.mem_range.mpr h')))
  let c : ℕ →₀ K := Finsupp.onFinset (Finset.range (aux_sym_2928 δ + 1)) f hf
  have hc : (c.sum fun n a => a • auxDef_10865 δ E n) = 0 := by
    rw [show c = Finsupp.onFinset _ f hf from rfl, Finsupp.onFinset_sum (g := fun n (a : K) => a • auxDef_10865 δ E n) hf (fun _ => zero_smul K _), ← hw,
      ← Fin.sum_univ_eq_sum_range (fun n => f n • auxDef_10865 δ E n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, dif_pos i.2, Fin.eta]
  obtain ⟨y, hy, hyc⟩ := h1 c hc
  have hy0 : y.coeff (-((i0 : ℕ) + 1 : ℕ) : ℤ) ≠ 0 := by
    rw [hyc]
    show f i0 ≠ 0
    simpa only [f, dif_pos i0.2] using aux_sym_8999
  have h_step_48803 : y ≠ 0 := fun h => hy0 (by simp [h])
  have ho : y.order < 0 :=
    (HahnSeries.order_le_of_coeff_ne_zero hy0).trans_lt (by omega)
  have hint : IsIntegral K (⟨y, hy⟩ : aux_decl_46 X) := IsIntegral.of_finite K _
  obtain ⟨p, aux_sym_6094, hp⟩ := hint
  refine of_laurent_lem_40 h_step_48803 ho ⟨p, aux_sym_6094, ?_⟩
  have h2 : ((Polynomial.aeval (⟨y, hy⟩ : aux_decl_46 X) p : aux_decl_46 X) : K⸨X⸩) = 0 := by
    rw [Polynomial.aeval_def, hp]
    rfl
  rw [Polynomial.aeval_subalgebra_coe] at h2
  exact h2


lemma submodule_mem_lem_24 (hK : auxDef_277) (hP : laurentCoeffFinsuppDef δ G X) (hE : laurentAlgHomAevalDef δ X E) (ι : Fin (aux_sym_2928 δ))
    (h : laurentDef_16 δ X ι ∈ laurentSubmoduleAlgHomDef_3 X E) :
    Pi.single ι 1 ∈ Submodule.span K (Set.range (auxDef_10865 δ E)) := by
  have hδ := MvpolyLaurentNs17.lt_of_laurent_lem_2 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  obtain ⟨a, ha, p, hp, hap⟩ := Submodule.mem_sup.mp h
  obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  rw [Subalgebra.mem_toSubmodule] at hr hx
  obtain ⟨n₀, H, hH, hxH⟩ := hx
  have hmem := (aux_sym_1882 δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  set aux_sym_4775 := (aux_sym_1882 δ ι).1.2 with h_step_34372
  set aux_sym_2730 := (aux_sym_1882 δ ι).1.1 with h_step_3248
  set L := c.support.sup id + δ + 1 with hL
  have h_step_25519 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  have hsL : ∀ m : ℕ, m ≤ L → HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ L = X 0 ^ (L - m) := by
    intro m hm
    conv_lhs => rw [show L = m + (L - m) by omega]
    rw [pow_add, ← mul_assoc, laurent_eq_lem_6 hP, one_mul]
  set F : AuxNs781 K := MvPolynomial.X 0 ^ (L - aux_sym_4775) * MvPolynomial.X 2 ^ aux_sym_2730 -
    ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have hsum : (r + x) * X 0 ^ L = aeval X F := by
    rw [hrx, eq_sub_of_add_eq hap]
    rw [hF, map_sub, map_mul, map_pow, map_pow, aeval_X, aeval_X, map_sum, sub_mul, Finsupp.sum,
      Finset.sum_mul, laurentDef_16, mul_comm (HahnSeries.single _ _) _, mul_assoc, hsL aux_sym_4775 (by omega),
      mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hA : algebraMap K K⸨X⸩ (c n) * laurentAevalDef_3 X E n * X 0 ^ L =
        aeval X (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n)) := by
      rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, laurentAevalDef_3, ← hsL (n + 1) (h_step_25519 n hn)]
      ring
    refine Eq.trans ?_ hA
    congr 1
  have h_step_33338 : degreeOf 2 F < δ := by
    rw [hF]
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 3) ≠ 0), zero_add]
      refine lt_of_le_of_lt (degreeOf_pow_le _ _ _) ?_
      rw [degreeOf_X, if_pos rfl, mul_one]
      exact hmem.1
    · refine Finset.sum_induction _ (fun P : AuxNs781 K => degreeOf 2 P < δ) (fun a b ha hb =>
        lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
      intro n _
      exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _)
        (MvpolyLaurentNs17.mvpoly_lt_lem_8 (hE n).1 _)
  have h_step_17180 := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (h_step_316 : j ≤ L) =>
    MvpolyLaurentNs17.eq_zero_of_laurent_alg_hom_lem hK hP h_step_33338 hr hH hxH hsum hj hjk h_step_316
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨c, ?_⟩
  funext ι'
  have h_step_25680 := (aux_sym_1882 δ ι').2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at h_step_25680
  have h0 := h_step_17180 h_step_25680.2.1 h_step_25680.2.2 (by omega : (aux_sym_1882 δ ι').1.2 ≤ L)
  rw [hF, MvpolyLaurentNs17.aux_eq_lem_16086, MvpolyLaurentNs17.sum_eq_of_finset_lem_53,
    MvpolyLaurentNs17.mvpoly_le_lem_258, X_pow_eq_monomial, MvpolyLaurentNs2.aux_eq_lem_4854,
    sub_eq_zero] at h0
  rw [Finsupp.sum, Finset.sum_apply]
  have key : ∑ n ∈ c.support, coeffSumDef_6 (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n))
      (L - (aux_sym_1882 δ ι').1.2) (aux_sym_1882 δ ι').1.1 = ∑ n ∈ c.support, (c n • auxDef_10865 δ E n) ι' := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have := h_step_25519 n hn
    rw [MvpolyLaurentNs17.aux_eq_lem_11516, MvpolyLaurentNs17.mvpoly_le_lem_258, Pi.smul_apply,
      smul_eq_mul, auxDef_10865]
    congr 1
    by_cases hjn : (aux_sym_1882 δ ι').1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key, ← h0, Pi.single_apply]
  have hiff : ι' = ι ↔ (aux_sym_1882 δ ι').1.2 = aux_sym_4775 ∧ (aux_sym_1882 δ ι').1.1 = aux_sym_2730 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h2, h1⟩
      apply (aux_sym_1882 δ).injective
      apply Subtype.ext
      exact Sigma.ext h1 (heq_of_eq (by simpa [h1] using h2))
  by_cases hι : ι' = ι
  · rw [if_pos hι, if_pos (by omega), if_pos (by simp; have := hiff.mp hι; omega)]
  · rw [if_neg hι]
    split_ifs with h3 h4
    · exfalso; apply hι; apply hiff.mpr
      simp at h4
      omega
    · rfl
    · rfl

theorem submodule_eq_of_coeff_sum_lem (hB : AuxNs1996) (hK : auxDef_277) (hP : laurentCoeffFinsuppDef δ G X) (hE : laurentAlgHomAevalDef δ X E)
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • auxDef_10865 δ E n) = 0 →
      ∃ y ∈ aux_decl_46 X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    Submodule.span K (Set.range (auxDef_10865 δ E)) = ⊤ := by
  have hle := SubmoduleLinearMapNs4.le_of_submodule_subalgebra_lem (Subalgebra.toSubmodule (mvpolyLaurentAlgHomDef X)) (laurentSubmoduleAlgHomDef_3 X E) (aux_decl_46 X)
    (Set.range (laurentDef_16 δ X)) (Set.finite_range _)
    (by rintro _ ⟨ι, rfl⟩; exact aux_sym_2372 hP ι)
    (by
      refine (laurent_submodule_le_lem hP).trans (sup_le_sup_right ?_ _)
      exact sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left))
    (subalgebra_le_lem_3 hP)
    (fun f hf q hq => mem_of_laurent_lem_7 hB hP hf hq)
    (fun f hf q hq => mem_of_laurent_lem_2 hB hP hE hf hq)
    (fun f hf aux_sym_706 q hq => mem_of_laurent_lem hB hP hf aux_sym_706 hq)
    (of_coeff_sum_lem_2 h1)
  rw [eq_top_iff]
  intro v _
  rw [show v = ∑ ι, v ι • Pi.single ι (1 : K) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _
    (submodule_mem_lem_24 hK hP hE ι (hle (aux_sym_2372 hP ι)))

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPolyNs14
