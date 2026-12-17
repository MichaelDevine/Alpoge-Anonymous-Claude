module

public import Proofs.WittVector.WittNumberFieldPlace9

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial

private def polyDef_148 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AuxNs2057 k A) (h : Monotone (polySubmoduleCoeffDef F) ∧ (1 : A[X]) ∈ polySubmoduleCoeffDef F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ polySubmoduleCoeffDef F m → H ∈ polySubmoduleCoeffDef F n →
        G * H ∈ polySubmoduleCoeffDef F (m + n)) : AuxNs2057 k A[X] where
  level := polySubmoduleCoeffDef F
  mono := h.1
  one_mem := h.2.1
  mul_mem := h.2.2 _ _ _ _

private theorem prod_eq_of_list_lem_4 {A α : Type} [CommRing A] (f : α → List A) (l : List α) :
    polyListProdDef (l.flatMap f) = (l.map fun x => polyListProdDef (f x)).prod := by
  induction l with
  | nil => simp [polyListProdDef]
  | cons x l ih => simp_all [polyListProdDef]

private theorem eq_of_ring_hom_list_lem {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (L : List A) :
    (polyListProdDef L).map f = polyListProdDef (L.map f) := by
  simp [polyListProdDef, Polynomial.map_list_prod, Function.comp_def]

private theorem coeff_eq_of_witt_lem_21 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := by
  rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]

private theorem ne_zero_of_finset_lem_10 {ι k : Type} [DecidableEq ι] [Field k]
    (r : ι × ι × ι × ι → k) (T : Finset ι) (i j l : ι) : polyFinsetDef_3 r T i j l ≠ 0 := by
  unfold polyFinsetDef_3
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    simpa using congrArg (coeff · 0) h

theorem aux_lem_32498 : auxDef_2193 := by
  intro h_step_49203 _ h_step_38735 h_step_5932 h_step_45580 h_step_32330 aux_sym_8200 aux_sym_5406 h_step_18376 hsplit h_step_14354 h_step_206 p _ k _ _ ι _ _ Ω F
    a K _ _ t H res ub Q n hinj hres hQ aux_sym_1520 hL hG
  have hp : p.Prime := Fact.out
  set r := Fintype.card ι
  set N := n + (20 * r ^ 2 + 3) * p
  obtain ⟨hmono, -, hmul⟩ := h_step_45580 k (Ω → k) F
  have hC := (h_step_32330 k (Ω → k) F).2.1
  let aux_sym_7729 := polyDef_148 F (h_step_45580 k (Ω → k) F)
  have h_step_45797 : aux_decl_454 p (X - 1 : (Ω → k)[X]) 1 ∈ polySubmoduleCoeffDef F p := by
    have h := (h_step_32330 k (Ω → k) F).2.2.1 p _ ((h_step_49203 p hp ℤ).2.2.2.2 1 1)
    rwa [← coe_mapRingHom, (h_step_49203 p hp ℤ[X]).1, coe_mapRingHom, Polynomial.map_sub, map_X,
      map_C, map_one, C_1] at h
  have cross : ∀ (T A' : Finset ι) (i j : ι), A' ⊆ T → AuxStruct121 Q T i j → AuxNs2807 Q T A' i j →
      (fun ω => ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0)
        (H ω * aeval (t ω) (wittPolyCoeffDef p (a j ω) - wittPolyCoeffDef p (a i ω)))) ∈ F.level N := by
    intro T A' i j hA hch hap
    obtain ⟨G, h_step_49339, h_step_25590⟩ := hG T i j hch
    obtain ⟨hij, h_step_53039, -, aux_sym_7472, hout⟩ := hch
    let aux_sym_4330 : ι × ι × ι × ι → Ω → k := fun q ω => auxDef_3910 (fun l => (a l ω).coeff 0) q
    let β : ι → Ω → k := fun l => aux_sym_4330 (l, i, j, i)
    let P : (Ω → k)[X] := ∏ l ∈ A', (X - C (β l))
    let aux_sym_5514 : (Ω → k)[X] := ∏ l ∈ A'ᶜ, polyFinsetDef_3 aux_sym_4330 T i j l
    let ν : ι → Ω → k := fun l =>
      ∏ l' ∈ A'ᶜ, if l' ∈ T then aux_sym_4330 (j, i, l, l') else aux_sym_4330 (l', i, l', l)
    let ev : Ω → (Ω → k) →+* k := fun ω => Pi.evalRingHom (fun _ => k) ω
    have h_step_33175 : ∀ ω l, (polyFinsetDef_3 aux_sym_4330 T i j l).map (ev ω) =
        polyFinsetDef_3 (auxDef_3910 fun l => (a l ω).coeff 0) T i j l :=
      fun ω l => (h_step_206 ι).1 _ _ (ev ω) aux_sym_4330 T i j l
    have hβ : ∀ l ∈ A', β l ∈ F.level 1 := fun l hl => hQ _ (aux_sym_7472 l (hA hl))
    have hQp : aux_sym_5514 ∈ polySubmoduleCoeffDef F (2 * r) := by
      have h := (h_step_5932 k (Ω → k)[X] aux_sym_7729).2.2 ι A'ᶜ _ (fun _ => 2)
        (fun l _ => (h_step_206 ι).2.2.2 k (Ω → k) F aux_sym_4330 T i j l (fun h => hQ _ (aux_sym_7472 l h))
          (fun h => hQ _ (hout l h)))
      refine hmono ?_ h
      simpa [mul_comm] using Finset.card_le_univ A'ᶜ
    have hν : ∀ l ∈ A', ν l ∈ F.level r := by
      intro l hl
      have h := (h_step_5932 k (Ω → k) F).2.2 ι A'ᶜ
        (fun l' => if l' ∈ T then aux_sym_4330 (j, i, l, l') else aux_sym_4330 (l', i, l', l)) (fun _ => 1)
        (fun l' hl' => by
          rw [Finset.mem_compl] at hl'
          split_ifs with hT
          · exact hQ _ ((hap l hl).1 l' (Finset.mem_sdiff.2 ⟨hT, hl'⟩))
          · exact hQ _ ((hap l hl).2 l' hT))
      refine F.mono ?_ h
      simpa using Finset.card_le_univ A'ᶜ
    have aux_sym_5102 : ∀ l ∈ A', ν l * aux_sym_5514.eval (β l) = 1 := by
      intro l hl
      funext ω
      change ν l ω * ev ω (aux_sym_5514.eval (β l)) = 1
      rw [← eval_map_apply, Polynomial.map_prod, eval_prod]
      simp only [ν, Finset.prod_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun l' hl' => ?_
      rw [Finset.mem_compl] at hl'
      rw [h_step_33175, mul_comm, apply_ite (fun f : Ω → k => f ω)]
      exact (h_step_206 ι).2.1 k _ T i j l l' (hinj ω) hij h_step_53039 (by rintro rfl; exact hl' hl)
    obtain ⟨V, hV, hdvd⟩ := aux_sym_8200 k (Ω → k) F ι A' β ν aux_sym_5514 r (2 * r) r (Finset.card_le_univ _)
      hQp hν aux_sym_5102
    obtain ⟨V', hV', h_step_53786⟩ := aux_sym_5406 p k (Ω → k) F P aux_sym_5514 V _ _ hV hQp hdvd
    let W : (Ω → k)[X] :=
      C (fun ω => ub ω * coeffDef_21 p (a j ω - a i ω)) + C ub * aux_decl_454 p (X - 1) 1
    have hW : W ∈ polySubmoduleCoeffDef F (2 * p) :=
      add_mem (hC _ _ (hL i j hij)) (two_mul p ▸ hmul _ _ _ _ (hC _ _ aux_sym_1520) h_step_45797)
    let aux_sym_567 : List (Ω → k) := A'.toList.flatMap fun l => List.replicate (p + 1) (β l)
    have h_step_19099 : ∀ b ∈ aux_sym_567, b ∈ F.level 1 := by
      intro b hb
      obtain ⟨l, hl, hb⟩ := List.mem_flatMap.1 hb
      rw [List.eq_of_mem_replicate hb]
      exact hβ l (Finset.mem_toList.1 hl)
    have h_step_37185 : polyListProdDef aux_sym_567 = P ^ (p + 1) := by
      rw [prod_eq_of_list_lem_4, ← Finset.prod_pow, ← Finset.prod_map_toList]
      simp [polyListProdDef, List.map_replicate, List.prod_replicate]
    have hPQ : auxDef_8968 aux_sym_4330 T i j = P * aux_sym_5514 := by
      rw [auxDef_8968, ← Finset.prod_mul_prod_compl A']
      congr 1
      exact Finset.prod_congr rfl fun l hl => ite_eq_left (hA hl)
    have h_step_25190 := h_step_18376.1 k (Ω → k) F aux_sym_567 (G * W * V') _ h_step_19099
      (hmul _ _ _ _ (hmul _ _ _ _ h_step_49339 hW) hV')
    have hle : n + 2 * p + 4 * p * (r * (2 * r + r) + 2 * r) ≤ N := by
      have h := Nat.mul_le_mul_right p (Nat.le_mul_self r)
      simp only [N]
      nlinarith [h]
    convert F.mono hle h_step_25190 using 1
    funext ω
    have hρ : (a j ω).coeff 0 - (a i ω).coeff 0 ≠ 0 := sub_ne_zero.2 fun h => hij (hinj ω h).symm
    have hR' := h_step_14354 k (K ω) ι (res ω) (t ω) (hres ω) (fun l => (a l ω).coeff 0) A'
      ((a i ω).coeff 0) _ (hinj ω).injOn hρ
    have h_step_26439 := h_step_25590 ω
    set ρ := (a j ω).coeff 0 - (a i ω).coeff 0 with h_step_44124
    set x := (t ω - algebraMap k (K ω) ((a i ω).coeff 0)) / algebraMap k (K ω) ρ with hx
    set R' := ρ⁻¹ • ∑ l ∈ A', res ω ((a l ω).coeff 0) with h_step_37750
    have h_step_39458 : aeval (t ω) (wittPolyCoeffDef p (a j ω) - wittPolyCoeffDef p (a i ω)) =
        algebraMap k (K ω) ρ ^ p * (algebraMap k (K ω) (coeffDef_21 p (a j ω - a i ω)) +
          aeval x (aux_decl_454 p (X - 1 : k[X]) 1)) := by
      have h := h_step_38735 p k (a i ω) (a j ω - a i ω) (by rwa [coeff_eq_of_witt_lem_21])
      rw [add_sub_cancel, coeff_eq_of_witt_lem_21, ← h_step_44124] at h
      have hxt : aeval (t ω) (C ρ⁻¹ * (X - C ((a i ω).coeff 0))) = x := by
        simp [hx, div_eq_inv_mul, map_inv₀]
      rw [h, map_mul, aeval_C, map_add, aeval_C, aeval_comp, hxt, map_pow]
    have hΛ : auxDef_8968 (auxDef_3910 fun l => (a l ω).coeff 0) T i j =
        P.map (ev ω) * aux_sym_5514.map (ev ω) := by
      rw [← Polynomial.map_mul, ← hPQ, auxDef_8968, auxDef_8968, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun l _ => (h_step_33175 ω l).symm
    have h_step_17666 : aeval x (P.map (ev ω)) * aeval x (aux_sym_5514.map (ev ω)) ≠ 0 := by
      rw [← map_mul, ← hΛ]
      refine fun h => hR'.transcendental ⟨_, ?_, h⟩
      rw [auxDef_8968]
      exact Finset.prod_ne_zero_iff.2 fun l _ => ne_zero_of_finset_lem_10 _ T i j l
    obtain ⟨h_step_22978, h_step_42869⟩ := mul_ne_zero_iff.1 h_step_17666
    have h_step_27821 : ∀ c ∈ aux_sym_567.map (ev ω),
        c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι) := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨l, hl, hd⟩ := List.mem_flatMap.1 hd
      rw [List.eq_of_mem_replicate hd]
      exact ⟨l, Finset.mem_toList.1 hl, rfl⟩
    have h_step_16276 : ∀ c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι),
        ((aux_sym_5514 ^ (p + 1)).map (ev ω)).eval c ≠ 0 := by
      rintro _ ⟨l, hl, rfl⟩
      have h : ν l ω * ev ω (aux_sym_5514.eval (β l)) = 1 := congrFun (aux_sym_5102 l hl) ω
      change ((aux_sym_5514 ^ (p + 1)).map (ev ω)).eval (ev ω (β l)) ≠ 0
      rw [eval_map_apply, eval_pow, map_pow]
      exact pow_ne_zero _ (right_ne_zero_of_mul_eq_one h)
    have h_step_54276 : polyListProdDef (aux_sym_567.map (ev ω)) ∣ 1 - V'.map (ev ω) * (aux_sym_5514 ^ (p + 1)).map (ev ω) := by
      rw [← eq_of_ring_hom_list_lem, h_step_37185, ← Polynomial.map_mul, ← Polynomial.map_one (ev ω),
        ← Polynomial.map_sub]
      exact Polynomial.map_dvd _ h_step_53786
    have h_step_40637 := hsplit k (K ω) R' x _ hR' (aux_sym_567.map (ev ω)) ((G * W).map (ev ω))
      (V'.map (ev ω)) ((aux_sym_5514 ^ (p + 1)).map (ev ω)) h_step_27821 h_step_16276 h_step_54276
    have h_step_11594 : polyListEvalDef aux_sym_567 (G * W * V') ω =
        polyListEvalDef (aux_sym_567.map (ev ω)) ((G * W * V').map (ev ω)) :=
      h_step_18376.2 _ _ (ev ω) aux_sym_567 _
    have h_step_46563 : (aux_decl_454 p (X - 1 : (Ω → k)[X]) 1).map (ev ω) = aux_decl_454 p (X - 1) 1 := by
      rw [← coe_mapRingHom, (h_step_49203 p hp _).1, map_sub, map_one, coe_mapRingHom, map_X]
    have hWx : aeval x (W.map (ev ω)) = algebraMap k (K ω) (ub ω * coeffDef_21 p (a j ω - a i ω)) +
        algebraMap k (K ω) (ub ω) * aeval x (aux_decl_454 p (X - 1 : k[X]) 1) := by
      simp only [W, Polynomial.map_add, Polynomial.map_mul, map_C, h_step_46563, map_add, map_mul,
        aeval_C, ev, Pi.evalRingHom_apply]
    have h_step_32109 : ∀ Z, R' (algebraMap k (K ω) (ub ω * ρ) * Z) =
        ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0) Z := by
      intro Z
      rw [← Algebra.smul_def, map_smul]
      simp only [h_step_37750, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
      field_simp
    rw [h_step_11594, Polynomial.map_mul, ← h_step_40637, ← h_step_32109]
    congr 1
    rw [h_step_39458, Polynomial.map_mul, map_mul (aeval x), hWx, ← eq_of_ring_hom_list_lem, h_step_37185,
      Polynomial.map_pow, Polynomial.map_pow, map_pow (aeval x), map_pow (aeval x), ← h_step_26439, hΛ,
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

end aux_sym_5167.aux_sym_3096.AuxNs150
