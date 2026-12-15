import Proofs.WittSubspace.WittSubspaceNs2MvpolyPolyNe

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

namespace PolynomialRingsNs1240

variable {v : AbsoluteValue ArtinGaloisStruct462 ℝ}

theorem log_card_sum_le_lem_2 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → ArtinGaloisStruct462) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem sum_lt_of_fin_place_lem (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → ArtinGaloisStruct462)
    (h : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (core_arithmetic_eq_lem_15176 _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def CoreArithmeticNs3170 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (f : Polynomial ArtinGaloisStruct462) : Prop := ∀ n, v (f.coeff n) ≤ 1

theorem artin_galois_eventually_lem_132 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {f g : Polynomial ArtinGaloisStruct462} (hf : CoreArithmeticNs3170 v f)
    (hg : CoreArithmeticNs3170 v g) : CoreArithmeticNs3170 v (f * g) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact log_card_sum_le_lem_2 core_arithmetic_eq_lem_15176 _ _ zero_le_one fun x _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (hg _)).trans (hf _)

theorem poly_coeff_lt_lem : CoreArithmeticNs3170 v 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

theorem polynomial_rings_prop_lem_306 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {x y : ArtinGaloisStruct462} (hy : v y = 1)
    (hxy : v (x - y) = 1) : CoreArithmeticNs3170 v (Lagrange.basisDivisor x y) := by
  intro n
  rw [Lagrange.basisDivisor, Polynomial.coeff_C_mul, map_mul, map_inv₀, hxy, inv_one, one_mul,
    Polynomial.coeff_sub, sub_eq_add_neg]
  refine (core_arithmetic_eq_lem_15176 _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.coeff_X]
    split_ifs <;> simp
  · rw [map_neg_eq_map, Polynomial.coeff_C]
    split_ifs <;> simp [hy]

theorem coeff_lt_lem_50 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {s : ℕ} {b : Fin s → ArtinGaloisStruct462} (hb : IsMvpolyPolyNePred2 v b)
    (w : Fin s → ArtinGaloisStruct462) (hw : ∀ i, v (w i) < 1) (n : ℕ) :
    v ((Lagrange.interpolate Finset.univ b w).coeff n) < 1 := by
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine sum_lt_of_fin_place_lem core_arithmetic_eq_lem_15176 _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  have h_step_hyp_58940 : CoreArithmeticNs3170 v (Lagrange.basis Finset.univ b i) := by
    unfold Lagrange.basis
    refine Finset.prod_induction _ (CoreArithmeticNs3170 v) (fun _ _ => artin_galois_eventually_lem_132 core_arithmetic_eq_lem_15176) poly_coeff_lt_lem fun j hj => ?_
    exact polynomial_rings_prop_lem_306 core_arithmetic_eq_lem_15176 (hb.1 j) (hb.2 i j (Finset.ne_of_mem_erase hj).symm)
  exact (mul_le_of_le_one_right (v.nonneg _) (h_step_hyp_58940 n)).trans_lt (hw i)

end PolynomialRingsNs1240

open PolynomialRingsNs1240 in
theorem PolynomialRingsNs1240 : IsWittSubspaceEqPred572 := by
  intro L F _ _ _ P s r b u η v l hb hu hab hunit a i
  obtain ⟨core_arithmetic_eq_lem_15176, t, ht, h_step_hyp_914⟩ := hab
  have h_ne_zero_hyp_608 : ∀ x : F, 0 ≤ l x := fun x => by
    exact l.1.nonneg x
  have hp0 : ((P.p l : ℕ) : ArtinGaloisStruct462) ≠ 0 := Nat.cast_ne_zero.mpr (P.prime l).ne_zero
  have hvp : v ((P.p l : ℕ) : ArtinGaloisStruct462) < 1 := by
    have h := h_step_hyp_914 ((P.p l : ℕ) : F)
    rw [up, map_natCast] at h
    rw [h]
    exact Real.rpow_lt_one (h_ne_zero_hyp_608 _) (P.lt l) ht
  have hS := hu.fin v core_arithmetic_eq_lem_15176 (P.p l) (P.prime l) hvp
  have hinj : Set.InjOn b (Finset.univ : Finset (Fin s)) := hb.inj.injOn
  have hw : ∀ k, v (((P.p l : ℕ) : ArtinGaloisStruct462) * u a k) < 1 := fun k => hS.unit a k (hunit.1 k)
  have hinv : ∀ (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) (n : ℕ),
      γ ((Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : ArtinGaloisStruct462) * u a k).coeff n) =
        (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : ArtinGaloisStruct462) * u a k).coeff n := by
    intro γ n
    have mvpoly_poly_coeff_eq_lem_106 : (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : ArtinGaloisStruct462) * u a k).map
        (γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) =
        Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : ArtinGaloisStruct462) * u a k := by
      refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ ?_
      · rw [Polynomial.degree_map]
        exact Lagrange.degree_interpolate_lt _ hinj
      · intro j _
        obtain ⟨k, hk⟩ := hb.schemes_curves_eq_lem_248 γ.symm j
        have hk' : γ (b k) = b j := by rw [← hk]; simp
        have hk'' : (γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) (b k) = b j := hk'
        rw [← hk'', Polynomial.eval_map, Polynomial.eval₂_at_apply,
          Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k)]
        simp [hu.zmod_eq_lem_226 γ k j hk' a]
    have h := congrArg (fun f => f.coeff n) mvpoly_poly_coeff_eq_lem_106
    simpa [Polynomial.coeff_map] using h
  have hcoeff : ∀ n, v ((Lagrange.interpolate Finset.univ b
      fun k => ((P.p l : ℕ) : ArtinGaloisStruct462) * u a k).coeff n) ≤ v (up (P.π l)) := by
    intro n
    obtain ⟨c, hc⟩ := (L.plain F).2.2.1 _ fun γ => hinv γ n
    have hlt := coeff_lt_lem_50 core_arithmetic_eq_lem_15176 hunit _ hw n
    rw [← hc, h_step_hyp_914] at hlt ⊢
    have hc1 : l c < 1 := lt_of_not_ge fun h1 => (Real.one_le_rpow h1 ht.le).not_gt hlt
    rw [h_step_hyp_914]
    exact Real.rpow_le_rpow (h_ne_zero_hyp_608 _) (P.top l c hc1) ht.le
  have zmodDef_48 : v (((P.p l : ℕ) : ArtinGaloisStruct462) * u a i) ≤ v (up (P.π l)) := by
    rw [← Lagrange.eval_interpolate_at_node (fun k => ((P.p l : ℕ) : ArtinGaloisStruct462) * u a k) hinj
      (Finset.mem_univ i), Polynomial.eval_eq_sum_range]
    refine log_card_sum_le_lem_2 core_arithmetic_eq_lem_15176 _ _ (v.nonneg _) fun n _ => ?_
    rw [map_mul, map_pow, hunit.1 i, one_pow, mul_one]
    exact hcoeff n
  have hpos : 0 < v ((P.p l : ℕ) : ArtinGaloisStruct462) := v.pos hp0
  rw [up, map_div₀, map_natCast, map_div₀, le_div_iff₀ hpos, mul_comm, ← map_mul]
  exact zmodDef_48

end Arithmetic2.Parshin.WittSubspaceNs2
