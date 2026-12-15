module

public import Proofs.PolynomialRings.SharpFormPolyProdPoly

@[expose] public section

namespace Arithmetic2.V.SharpForm

open Fintype (card)

private def sumProdDef_22 {μ S : Type} [DecidableEq μ] [Zero S] [One S] (T : Finset μ) : μ → S :=
  fun m => if m ∈ T then 1 else 0

private theorem sum_prod_mem_lem_16 {G ι : Type} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

private theorem det_eq_of_matrix_prod_lem {G μ : Type} [CommGroup G] [Fintype μ] [DecidableEq μ]
    (r : μ → G) (A : Matrix μ μ ℤ) (artin_galois_le_lem_3434 : ∀ j, ∏ k, r k ^ A j k = 1) (m : μ) :
    r m ^ A.det = 1 := by
  have matrix_linear_le_lem_796 : r m ^ A.det = ∏ k, r k ^ ((A.adjugate * A) m k) := by
    rw [Matrix.adjugate_mul, Finset.prod_eq_single m]
    · simp
    · intro k _ hk
      simp [Matrix.one_apply_ne' hk]
    · simp
  calc r m ^ A.det = ∏ k, r k ^ ((A.adjugate * A) m k) := matrix_linear_le_lem_796
    _ = ∏ k, ∏ j, (r k ^ A j k) ^ A.adjugate m j := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply, sum_prod_mem_lem_16]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_mul, mul_comm]
    _ = ∏ j, ∏ k, (r k ^ A j k) ^ A.adjugate m j := Finset.prod_comm
    _ = ∏ j, (∏ k, r k ^ A j k) ^ A.adjugate m j :=
        Finset.prod_congr rfl fun j _ => Finset.prod_zpow _ _ _
    _ = 1 := by simp [artin_galois_le_lem_3434]

private theorem prod_eq_lem_480 {G μ : Type} [CommGroup G] [Fintype μ] [DecidableEq μ]
    (r : μ → G) (T : Finset μ) (hT : ∏ m ∈ T, r m = 1) :
    ∏ k, r k ^ (sumProdDef_22 T k : ℤ) = 1 := by
  calc ∏ k, r k ^ (sumProdDef_22 T k : ℤ) = ∏ k, if k ∈ T then r k else 1 :=
        Finset.prod_congr rfl fun k _ => by
          simp only [sumProdDef_22]
          split_ifs <;> simp
    _ = 1 := by rw [Fintype.prod_ite_mem, hT]

private theorem lin_indep_zmod_mem_of_submodule_lem {μ : Type} [Finite μ] (s : Set (μ → ZMod 2))
    (hs : Submodule.span (ZMod 2) s = ⊤) :
    ∃ v : μ → μ → ZMod 2, (∀ i, v i ∈ s) ∧ LinearIndependent (ZMod 2) v := by
  classical
  have := Fintype.ofFinite μ
  obtain ⟨b, hbs, h_mem_hyp_2074, hli⟩ := exists_linearIndependent (ZMod 2) s
  have hcard : Fintype.card b = card μ := by
    have h := finrank_span_set_eq_card (R := ZMod 2) (s := b) hli
    rw [h_mem_hyp_2074, hs, finrank_top, Module.finrank_fintype_fun_eq_card, Set.toFinset_card] at h
    exact h.symm
  let e : μ ≃ b := Fintype.equivOfCardEq hcard.symm
  exact ⟨fun i => (e i : μ → ZMod 2), fun i => hbs (e i).2, hli.comp e e.injective⟩

private theorem matrix_linear_le_of_sum_prod_lem {G μ : Type} [CommGroup G] [Fintype μ]
    (r : μ → G) : (∃ c : μ → ZMod 2, c ≠ 0 ∧ ∀ T : Finset μ, ∏ m ∈ T, r m = 1 →
      ∑ m ∈ T, c m = 0) ∨ ∃ d : ℕ, 0 < d ∧ d ≤ (card μ).factorial ∧ ∀ m, r m ^ d = 1 := by
  classical
  set s : Set (μ → ZMod 2) := {w | ∃ T : Finset μ, ∏ m ∈ T, r m = 1 ∧ w = sumProdDef_22 T}
  by_cases hs : Submodule.span (ZMod 2) s = ⊤
  · right
    obtain ⟨v, hvs, hli⟩ := lin_indep_zmod_mem_of_submodule_lem s hs
    choose T hT h_step_hyp_43026 using hvs
    let A : Matrix μ μ ℤ := Matrix.of fun i j => sumProdDef_22 (T i) j
    have mvpoly_poly_coeff_eq_lem_106 : (Int.castRingHom (ZMod 2)).mapMatrix A = Matrix.of v := by
      ext i j
      simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h_step_hyp_43026 i,
        sumProdDef_22]
      split_ifs <;> simp
    have h_matrix_det_eq_hyp_2 : ((A.det : ℤ) : ZMod 2) ≠ 0 := by
      have hu : IsUnit (Matrix.of v) := Matrix.linearIndependent_rows_iff_isUnit.1 hli
      rw [← eq_intCast (Int.castRingHom (ZMod 2)), RingHom.map_det, mvpoly_poly_coeff_eq_lem_106]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    have diff_det_eq_of_matrix_lem_6 : A.det ≠ 0 := fun h => h_matrix_det_eq_hyp_2 (by rw [h, Int.cast_zero])
    refine ⟨A.det.natAbs, Int.natAbs_pos.2 diff_det_eq_of_matrix_lem_6, ?_, fun m => ?_⟩
    · have hle := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := (1 : ℤ))
        fun i j => by
          simp only [A, Matrix.of_apply, sumProdDef_22, AbsoluteValue.abs_apply]
          split_ifs <;> simp
      simp only [AbsoluteValue.abs_apply, one_pow, nsmul_eq_mul, mul_one] at hle
      rw [← Int.natCast_natAbs] at hle
      exact_mod_cast hle
    · have h := det_eq_of_matrix_prod_lem r A (fun j => prod_eq_lem_480 r (T j) (hT j)) m
      rcases Int.natAbs_eq A.det with he | he
      · rwa [he, zpow_natCast] at h
      · rwa [he, zpow_neg, inv_eq_one, zpow_natCast] at h
  · left
    obtain ⟨f, core_arithmetic_eq_zero_lem_46, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
    refine ⟨fun i => f fun j => if i = j then 1 else 0, fun hc => core_arithmetic_eq_zero_lem_46 ?_, fun T hT => ?_⟩
    · refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      simp [fun i => congrFun hc i]
    · have hmem : (sumProdDef_22 T : μ → ZMod 2) ∈ LinearMap.ker f :=
        hle (Submodule.subset_span ⟨T, hT, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at hmem
      simpa [sumProdDef_22] using hmem

theorem matrix_linear_eq_lem_11442 : SumProdStruct10 := by
  intro R μ _ _ _ x y hx hy hxy
  classical
  have hinj := IsFractionRing.injective R (FractionRing R)
  have coeff_ne_zero_of_val_lem : ∀ {a : R}, a ≠ 0 → algebraMap R (FractionRing R) a ≠ 0 := fun ha =>
    (map_ne_zero_iff _ hinj).2 ha
  let r : μ → (FractionRing R)ˣ := fun m =>
    Units.mk0 (algebraMap R (FractionRing R) (x m) / algebraMap R (FractionRing R) (y m))
    (div_ne_zero (coeff_ne_zero_of_val_lem (hx m)) (coeff_ne_zero_of_val_lem (hy m)))
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ T : Finset μ, ∏ m ∈ T, x m = ∏ m ∈ T, y m → ∏ m ∈ T, r m = 1 := by
    intro T hT
    ext
    simp only [r, Units.coe_prod, Units.val_mk0, Finset.prod_div_distrib, ← map_prod, hT,
      Units.val_one]
    exact div_self (coeff_ne_zero_of_val_lem (Finset.prod_ne_zero_iff.2 fun m _ => hy m))
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hxy
  have hr₀ : r m₀ ≠ 1 := by
    intro h
    have h' := congrArg Units.val h
    simp only [r, Units.val_mk0, Units.val_one] at h'
    exact hm₀ (hinj ((div_eq_one_iff_eq (coeff_ne_zero_of_val_lem (hy m₀))).1 h'))
  have h_le_hyp_9768 : 1 ≤ (card μ).factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  rcases matrix_linear_le_of_sum_prod_lem r with ⟨c, hc0, hc⟩ | ⟨d, core_arithmetic_exists_lem_828, h_le_hyp_7622, hd⟩
  · refine ⟨2, fun m => (c m).val, by omega, fun m => ZMod.val_lt _, fun hu => hc0 ?_, ?_⟩
    · ext m
      exact (ZMod.val_eq_zero _).1 (congrFun hu m)
    · intro T hT
      rw [← CharP.cast_eq_zero_iff (ZMod 2) 2, Nat.cast_sum]
      simpa only [ZMod.natCast_zmod_val] using hc T (mvpoly_poly_tot_deg_le_lem_206 T hT)
  · have hmem : ∀ m, r m ∈ rootsOfUnity d (FractionRing R) := fun m =>
      (mem_rootsOfUnity d (r m)).2 (hd m)
    have : NeZero d := ⟨core_arithmetic_exists_lem_828.ne'⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity d (FractionRing R))
    have deriv_coeff_nat_deg_le_lem_6 : ∀ m, ∃ k, k < orderOf g ∧ g ^ k = ⟨r m, hmem m⟩ := by
      intro m
      obtain ⟨k, hk, hk'⟩ :=
        Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 (hg ⟨r m, hmem m⟩))
      exact ⟨k, Finset.mem_range.1 hk, hk'⟩
    choose u hul h_step_hyp_2964 using deriv_coeff_nat_deg_le_lem_6
    have hcoe : ∀ m, (g : (FractionRing R)ˣ) ^ u m = r m := fun m => by
      rw [← Subgroup.coe_pow, h_step_hyp_2964 m]
    refine ⟨orderOf g, u, ?_, hul, fun hu => hr₀ ?_, fun T hT => ?_⟩
    · have h1 := orderOf_le_card (x := g)
      have h2 := card_rootsOfUnity (FractionRing R) d
      omega
    · rw [← hcoe m₀, congrFun hu m₀]
      simp
    · rw [← Subgroup.orderOf_coe]
      apply orderOf_dvd_of_pow_eq_one
      rw [← Finset.prod_pow_eq_pow_sum]
      simpa only [hcoe] using mvpoly_poly_tot_deg_le_lem_206 T hT

end Arithmetic2.V.SharpForm
