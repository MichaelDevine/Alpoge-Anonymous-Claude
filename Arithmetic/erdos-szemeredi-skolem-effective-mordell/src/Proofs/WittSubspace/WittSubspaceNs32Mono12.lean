module

public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

@[expose] public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Polynomial

private def monoDef_12 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : CoreArithmeticNs1146 k A) (h : Monotone (submoduleDef_124 F) ∧ (1 : A[X]) ∈ submoduleDef_124 F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ submoduleDef_124 F m → H ∈ submoduleDef_124 F n →
        G * H ∈ submoduleDef_124 F (m + n)) : CoreArithmeticNs1146 k A[X] where
  level := submoduleDef_124 F
  mono := h.1
  one_mem := h.2.1
  mul_mem := h.2.2 _ _ _ _

private theorem witt_subspace_eq_lem_858 {A α : Type} [CommRing A] (f : α → List A) (l : List α) :
    wittSubspaceDef_916 (l.flatMap f) = (l.map fun x => wittSubspaceDef_916 (f x)).prod := by
  induction l with
  | nil => simp [wittSubspaceDef_916]
  | cons x l ih => simp_all [wittSubspaceDef_916]

private theorem witt_subspace_eq_lem_648 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (L : List A) :
    (wittSubspaceDef_916 L).map f = wittSubspaceDef_916 (L.map f) := by
  simp [wittSubspaceDef_916, Polynomial.map_list_prod, Function.comp_def]

private theorem coeff_eq_of_witt_prime_lem_12 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := by
  rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]

private theorem witt_subspace_ne_zero_lem_130 {ι k : Type} [DecidableEq ι] [Field k]
    (r : ι × ι × ι × ι → k) (T : Finset ι) (i j l : ι) : wittSubspaceDef_452 r T i j l ≠ 0 := by
  unfold wittSubspaceDef_452
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    simpa using congrArg (coeff · 0) h

theorem prime_eq_lem_272 : IsWittSubspaceEqPred244 := by
  intro h_step_hyp_55576 _ h_step_hyp_43844 h_eq_hyp_1016 h_step_hyp_51462 h_scheme_hyp_30 mvpoly_poly_tot_deg_le_lem_206 deriv_coeff_nat_deg_le_lem_6 h_step_hyp_20770 hsplit h_step_hyp_16298 h_step_hyp_260 p _ k _ _ ι _ _ Ω F
    a K _ _ t H res ub Q n hinj hres hQ combinatoricsGraphDef_132 hL hG
  have hp : p.Prime := Fact.out
  set r := Fintype.card ι
  set N := n + (20 * r ^ 2 + 3) * p
  obtain ⟨hmono, -, hmul⟩ := h_step_hyp_51462 k (Ω → k) F
  have hC := (h_scheme_hyp_30 k (Ω → k) F).2.1
  let MatrixLinearNs1980 := monoDef_12 F (h_step_hyp_51462 k (Ω → k) F)
  have h_step_hyp_51726 : sumDef_32 p (X - 1 : (Ω → k)[X]) 1 ∈ submoduleDef_124 F p := by
    have h := (h_scheme_hyp_30 k (Ω → k) F).2.2.1 p _ ((h_step_hyp_55576 p hp ℤ).2.2.2.2 1 1)
    rwa [← coe_mapRingHom, (h_step_hyp_55576 p hp ℤ[X]).1, coe_mapRingHom, Polynomial.map_sub, map_X,
      map_C, map_one, C_1] at h
  have cross : ∀ (T A' : Finset ι) (i j : ι), A' ⊆ T → ComplexAnalyticNs64 Q T i j → CoreArithmeticNs1634 Q T A' i j →
      (fun ω => ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0)
        (H ω * aeval (t ω) (coeffWittDef p (a j ω) - coeffWittDef p (a i ω)))) ∈ F.level N := by
    intro T A' i j hA hch hap
    obtain ⟨G, h_step_hyp_55716, h_deriv_eq_hyp_16⟩ := hG T i j hch
    obtain ⟨hij, h_mem_hyp_4128, -, core_arithmetic_prop_lem_2620, hout⟩ := hch
    let submoduleDef_132 : ι × ι × ι × ι → Ω → k := fun q ω => wittSubspaceDef_328 (fun l => (a l ω).coeff 0) q
    let β : ι → Ω → k := fun l => submoduleDef_132 (l, i, j, i)
    let P : (Ω → k)[X] := ∏ l ∈ A', (X - C (β l))
    let MatrixLinearNs1438 : (Ω → k)[X] := ∏ l ∈ A'ᶜ, wittSubspaceDef_452 submoduleDef_132 T i j l
    let ν : ι → Ω → k := fun l =>
      ∏ l' ∈ A'ᶜ, if l' ∈ T then submoduleDef_132 (j, i, l, l') else submoduleDef_132 (l', i, l', l)
    let ev : Ω → (Ω → k) →+* k := fun ω => Pi.evalRingHom (fun _ => k) ω
    have h_step_hyp_37588 : ∀ ω l, (wittSubspaceDef_452 submoduleDef_132 T i j l).map (ev ω) =
        wittSubspaceDef_452 (wittSubspaceDef_328 fun l => (a l ω).coeff 0) T i j l :=
      fun ω l => (h_step_hyp_260 ι).1 _ _ (ev ω) submoduleDef_132 T i j l
    have hβ : ∀ l ∈ A', β l ∈ F.level 1 := fun l hl => hQ _ (core_arithmetic_prop_lem_2620 l (hA hl))
    have hQp : MatrixLinearNs1438 ∈ submoduleDef_124 F (2 * r) := by
      have h := (h_eq_hyp_1016 k (Ω → k)[X] MatrixLinearNs1980).2.2 ι A'ᶜ _ (fun _ => 2)
        (fun l _ => (h_step_hyp_260 ι).2.2.2 k (Ω → k) F submoduleDef_132 T i j l (fun h => hQ _ (core_arithmetic_prop_lem_2620 l h))
          (fun h => hQ _ (hout l h)))
      refine hmono ?_ h
      simpa [mul_comm] using Finset.card_le_univ A'ᶜ
    have hν : ∀ l ∈ A', ν l ∈ F.level r := by
      intro l hl
      have h := (h_eq_hyp_1016 k (Ω → k) F).2.2 ι A'ᶜ
        (fun l' => if l' ∈ T then submoduleDef_132 (j, i, l, l') else submoduleDef_132 (l', i, l', l)) (fun _ => 1)
        (fun l' hl' => by
          rw [Finset.mem_compl] at hl'
          split_ifs with hT
          · exact hQ _ ((hap l hl).1 l' (Finset.mem_sdiff.2 ⟨hT, hl'⟩))
          · exact hQ _ ((hap l hl).2 l' hT))
      refine F.mono ?_ h
      simpa using Finset.card_le_univ A'ᶜ
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ l ∈ A', ν l * MatrixLinearNs1438.eval (β l) = 1 := by
      intro l hl
      funext ω
      change ν l ω * ev ω (MatrixLinearNs1438.eval (β l)) = 1
      rw [← eval_map_apply, Polynomial.map_prod, eval_prod]
      simp only [ν, Finset.prod_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun l' hl' => ?_
      rw [Finset.mem_compl] at hl'
      rw [h_step_hyp_37588, mul_comm, apply_ite (fun f : Ω → k => f ω)]
      exact (h_step_hyp_260 ι).2.1 k _ T i j l l' (hinj ω) hij h_mem_hyp_4128 (by rintro rfl; exact hl' hl)
    obtain ⟨V, hV, hdvd⟩ := mvpoly_poly_tot_deg_le_lem_206 k (Ω → k) F ι A' β ν MatrixLinearNs1438 r (2 * r) r (Finset.card_le_univ _)
      hQp hν witt_subspace_prop_of_mvpoly_poly_lem_138
    obtain ⟨V', hV', h_prod_dvd_hyp_2⟩ := deriv_coeff_nat_deg_le_lem_6 p k (Ω → k) F P MatrixLinearNs1438 V _ _ hV hQp hdvd
    let W : (Ω → k)[X] :=
      C (fun ω => ub ω * coeffDef_40 p (a j ω - a i ω)) + C ub * sumDef_32 p (X - 1) 1
    have hW : W ∈ submoduleDef_124 F (2 * p) :=
      add_mem (hC _ _ (hL i j hij)) (two_mul p ▸ hmul _ _ _ _ (hC _ _ combinatoricsGraphDef_132) h_step_hyp_51726)
    let ArtinGaloisNs144 : List (Ω → k) := A'.toList.flatMap fun l => List.replicate (p + 1) (β l)
    have h_mem_hyp_1538 : ∀ b ∈ ArtinGaloisNs144, b ∈ F.level 1 := by
      intro b hb
      obtain ⟨l, hl, hb⟩ := List.mem_flatMap.1 hb
      rw [List.eq_of_mem_replicate hb]
      exact hβ l (Finset.mem_toList.1 hl)
    have h_step_hyp_42158 : wittSubspaceDef_916 ArtinGaloisNs144 = P ^ (p + 1) := by
      rw [witt_subspace_eq_lem_858, ← Finset.prod_pow, ← Finset.prod_map_toList]
      simp [wittSubspaceDef_916, List.map_replicate, List.prod_replicate]
    have hPQ : mvpolyPolyCoeffDef_46 submoduleDef_132 T i j = P * MatrixLinearNs1438 := by
      rw [mvpolyPolyCoeffDef_46, ← Finset.prod_mul_prod_compl A']
      congr 1
      exact Finset.prod_congr rfl fun l hl => ite_eq_left (hA hl)
    have h_le_hyp_7034 := h_step_hyp_20770.1 k (Ω → k) F ArtinGaloisNs144 (G * W * V') _ h_mem_hyp_1538
      (hmul _ _ _ _ (hmul _ _ _ _ h_step_hyp_55716 hW) hV')
    have hle : n + 2 * p + 4 * p * (r * (2 * r + r) + 2 * r) ≤ N := by
      have h := Nat.mul_le_mul_right p (Nat.le_mul_self r)
      simp only [N]
      nlinarith [h]
    convert F.mono hle h_le_hyp_7034 using 1
    funext ω
    have hρ : (a j ω).coeff 0 - (a i ω).coeff 0 ≠ 0 := sub_ne_zero.2 fun h => hij (hinj ω h).symm
    have hR' := h_step_hyp_16298 k (K ω) ι (res ω) (t ω) (hres ω) (fun l => (a l ω).coeff 0) A'
      ((a i ω).coeff 0) _ (hinj ω).injOn hρ
    have h_eq_hyp_4558 := h_deriv_eq_hyp_16 ω
    set ρ := (a j ω).coeff 0 - (a i ω).coeff 0 with h_step_hyp_49854
    set x := (t ω - algebraMap k (K ω) ((a i ω).coeff 0)) / algebraMap k (K ω) ρ with hx
    set R' := ρ⁻¹ • ∑ l ∈ A', res ω ((a l ω).coeff 0) with h_step_hyp_42748
    have h_step_hyp_44684 : aeval (t ω) (coeffWittDef p (a j ω) - coeffWittDef p (a i ω)) =
        algebraMap k (K ω) ρ ^ p * (algebraMap k (K ω) (coeffDef_40 p (a j ω - a i ω)) +
          aeval x (sumDef_32 p (X - 1 : k[X]) 1)) := by
      have h := h_step_hyp_43844 p k (a i ω) (a j ω - a i ω) (by rwa [coeff_eq_of_witt_prime_lem_12])
      rw [add_sub_cancel, coeff_eq_of_witt_prime_lem_12, ← h_step_hyp_49854] at h
      have hxt : aeval (t ω) (C ρ⁻¹ * (X - C ((a i ω).coeff 0))) = x := by
        simp [hx, div_eq_inv_mul, map_inv₀]
      rw [h, map_mul, aeval_C, map_add, aeval_C, aeval_comp, hxt, map_pow]
    have hΛ : mvpolyPolyCoeffDef_46 (wittSubspaceDef_328 fun l => (a l ω).coeff 0) T i j =
        P.map (ev ω) * MatrixLinearNs1438.map (ev ω) := by
      rw [← Polynomial.map_mul, ← hPQ, mvpolyPolyCoeffDef_46, mvpolyPolyCoeffDef_46, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun l _ => (h_step_hyp_37588 ω l).symm
    have h_step_hyp_19968 : aeval x (P.map (ev ω)) * aeval x (MatrixLinearNs1438.map (ev ω)) ≠ 0 := by
      rw [← map_mul, ← hΛ]
      refine fun h => hR'.transcendental ⟨_, ?_, h⟩
      rw [mvpolyPolyCoeffDef_46]
      exact Finset.prod_ne_zero_iff.2 fun l _ => witt_subspace_ne_zero_lem_130 _ T i j l
    obtain ⟨h_ne_hyp_196, h_step_hyp_48448⟩ := mul_ne_zero_iff.1 h_step_hyp_19968
    have h_log_hyp_276 : ∀ c ∈ ArtinGaloisNs144.map (ev ω),
        c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι) := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨l, hl, hd⟩ := List.mem_flatMap.1 hd
      rw [List.eq_of_mem_replicate hd]
      exact ⟨l, Finset.mem_toList.1 hl, rfl⟩
    have h_step_hyp_18422 : ∀ c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι),
        ((MatrixLinearNs1438 ^ (p + 1)).map (ev ω)).eval c ≠ 0 := by
      rintro _ ⟨l, hl, rfl⟩
      have h : ν l ω * ev ω (MatrixLinearNs1438.eval (β l)) = 1 := congrFun (witt_subspace_prop_of_mvpoly_poly_lem_138 l hl) ω
      change ((MatrixLinearNs1438 ^ (p + 1)).map (ev ω)).eval (ev ω (β l)) ≠ 0
      rw [eval_map_apply, eval_pow, map_pow]
      exact pow_ne_zero _ (right_ne_zero_of_mul_eq_one h)
    have h_step_hyp_61340 : wittSubspaceDef_916 (ArtinGaloisNs144.map (ev ω)) ∣ 1 - V'.map (ev ω) * (MatrixLinearNs1438 ^ (p + 1)).map (ev ω) := by
      rw [← witt_subspace_eq_lem_648, h_step_hyp_42158, ← Polynomial.map_mul, ← Polynomial.map_one (ev ω),
        ← Polynomial.map_sub]
      exact Polynomial.map_dvd _ h_prod_dvd_hyp_2
    have h_eq_hyp_7070 := hsplit k (K ω) R' x _ hR' (ArtinGaloisNs144.map (ev ω)) ((G * W).map (ev ω))
      (V'.map (ev ω)) ((MatrixLinearNs1438 ^ (p + 1)).map (ev ω)) h_log_hyp_276 h_step_hyp_18422 h_step_hyp_61340
    have h_step_hyp_13146 : absDef_324 ArtinGaloisNs144 (G * W * V') ω =
        absDef_324 (ArtinGaloisNs144.map (ev ω)) ((G * W * V').map (ev ω)) :=
      h_step_hyp_20770.2 _ _ (ev ω) ArtinGaloisNs144 _
    have h_poly_hyp_82 : (sumDef_32 p (X - 1 : (Ω → k)[X]) 1).map (ev ω) = sumDef_32 p (X - 1) 1 := by
      rw [← coe_mapRingHom, (h_step_hyp_55576 p hp _).1, map_sub, map_one, coe_mapRingHom, map_X]
    have hWx : aeval x (W.map (ev ω)) = algebraMap k (K ω) (ub ω * coeffDef_40 p (a j ω - a i ω)) +
        algebraMap k (K ω) (ub ω) * aeval x (sumDef_32 p (X - 1 : k[X]) 1) := by
      simp only [W, Polynomial.map_add, Polynomial.map_mul, map_C, h_poly_hyp_82, map_add, map_mul,
        aeval_C, ev, Pi.evalRingHom_apply]
    have h_step_hyp_36390 : ∀ Z, R' (algebraMap k (K ω) (ub ω * ρ) * Z) =
        ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0) Z := by
      intro Z
      rw [← Algebra.smul_def, map_smul]
      simp only [h_step_hyp_42748, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
      field_simp
    rw [h_step_hyp_13146, Polynomial.map_mul, ← h_eq_hyp_7070, ← h_step_hyp_36390]
    congr 1
    rw [h_step_hyp_44684, Polynomial.map_mul, map_mul (aeval x), hWx, ← witt_subspace_eq_lem_648, h_step_hyp_42158,
      Polynomial.map_pow, Polynomial.map_pow, map_pow (aeval x), map_pow (aeval x), ← h_eq_hyp_4558, hΛ,
      map_mul (aeval x)]
    simp only [map_mul, mul_pow]
    field_simp
    ring
  intro T i hT
  induction hT with
  | leaf i =>
    convert (F.level N).zero_mem using 1
    funext ω
    simp
  | @node T A' i j hA _ _ hch hap _ _ ih₁ ih₂ =>
    convert add_mem (add_mem ih₁ ih₂) (cross T A' i j hA hch hap) using 1
    funext ω
    simp only [Pi.add_apply, ← mul_add]
    rw [← Finset.sum_sdiff hA, add_assoc, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← map_add, ← mul_add, ← map_add, sub_add_sub_cancel]

end Arithmetic2.CurveReduction.WittSubspaceNs32
