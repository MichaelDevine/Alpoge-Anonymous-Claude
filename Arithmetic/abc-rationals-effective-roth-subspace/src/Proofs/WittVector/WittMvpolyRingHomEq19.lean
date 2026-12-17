import Proofs.WittVector.WittMvpolySubmodule93

open scoped BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs1107
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]
  {n : ℕ} (k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)

private theorem aeval_of_mvpoly_lem_11 {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (x : σ → A) (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P :=
  comp_aeval_apply x g.toIntAlgHom P

private theorem aux_lem_15482 (m i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((m + 1 + (i + 1) - 1).choose (i + 1) : ℤ) +
        (-1) ^ i * ((m + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((m + (i + 1) - 1).choose (i + 1) : ℤ) := by
  rw [show m + 1 + (i + 1) - 1 = m + i + 1 by omega, show m + 1 + i - 1 = m + i by omega,
    show m + (i + 1) - 1 = m + i by omega, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

private theorem finset_sum_mem_lem_46 {R : Type*} [CommRing R] (x : R) (d : ℕ)
    (hx : x ^ (d + 1) = 0) (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (d + 1), (b i : R) * x ^ i := by
  have e : (∑ i ∈ Finset.range (d + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range d, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem coeff_eq_zero_lem_64 {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    have e : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, WittVector.eq_iterate_verschiebung ih, e, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

omit [Fact p.Prime] in
private theorem coeff_eq_zero_lem_5 (K : Type) [CommRing K] :
    (wittDef_9 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [wittDef_9]

private theorem witt_lem_38 (hn : 0 < n) (m : ℕ) :
    WittVector.truncate n (wittFinsetSumDef (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n m) *
      WittVector.truncate n (1 + wittDef_9 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n) ^ m =
        1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (d + 1)
    (wittDef_9 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) (d + 1)) with hN
  have aux_sym_6804 : N ^ (d + 1) = 0 := by
    rw [hN, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeff_eq_zero_lem_64 _ (coeff_eq_zero_lem_5 _) (d + 1) i i.isLt]
    simp
  have hB : ∀ m, WittVector.truncate (d + 1)
      (wittFinsetSumDef (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) (d + 1) m) =
      ∑ i ∈ Finset.range (d + 1),
        (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : TruncatedWittVector p (d + 1) _) *
          N ^ i := by
    intro m
    rw [wittFinsetSumDef, map_sum]
    simp only [map_mul, map_intCast, map_pow, hN]
  rw [map_add, map_one, ← hN]
  induction m with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ m ih =>
    rw [hB] at ih ⊢
    have step := finset_sum_mem_lem_46 N d aux_sym_6804
      (fun i => (-1 : ℤ) ^ i * ((m + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ)) (by simp) (aux_lem_15482 m)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ m), ← mul_assoc, step, ih]

private theorem aeval_of_mvpoly_lem_20 {R : Type*} [CommRing R] (w : ι → ℕ)
    (U : MvPolynomial ι ℤ) (x : auxDef_6520 ι φ s → R) (b : ℕ → R)
    (hb : ∀ m, b m * x auxDef_3010 ^ m = 1) :
    aeval (fun l => x (Sum.inl l) * b (w l)) U =
      b (aux_sym_10427 w U) * aeval x (aux_sym_45 (s := s) w (aux_sym_10427 w U) U) := by
  classical
  have h1 : x auxDef_3010 * b 1 = 1 := by rw [mul_comm, ← pow_one (x auxDef_3010), hb]
  have hu : IsUnit (x auxDef_3010) := IsUnit.of_mul_eq_one _ h1
  conv_lhs => rw [U.as_sum]
  rw [aux_sym_45, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ aux_sym_10427 w U :=
    Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hL : (a.prod fun i e => b (w i) ^ e) * x auxDef_3010 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hR : b (aux_sym_10427 w U) * x auxDef_3010 ^ (aux_sym_10427 w U - Finsupp.weight w a) *
      x auxDef_3010 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i e => b (w i) ^ e) =
      b (aux_sym_10427 w U) * x auxDef_3010 ^ (aux_sym_10427 w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X,
    aeval_monomial, aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

private theorem aux_eq_lem_16083 (K : Type) [Field K] (hn : 0 < n) :
    aux_sym_3584 (ι := ι) (φ := φ) (s := s) K n hn (X (auxDef_10509 n hn)) = 1 := by
  rw [aux_sym_3584, aeval_X, ite_eq_left rfl]

private theorem aux_eq_lem_5938 (K : Type) [Field K] (hn : 0 < n)
    {v : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n)} (aux_sym_6589 : v ≠ auxDef_10509 n hn) :
    aux_sym_3584 K n hn (X v) = X v := by
  rw [aux_sym_3584, aeval_X, ite_eq_right aux_sym_6589]

private theorem witt_lem_69 (hn : 0 < n) (l : auxDef_6520 ι φ s) :
    WittVector.map (aux_sym_3584 (aux_sym_1256.aux_sym_7932 p) n hn).toRingHom
      (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) l) =
        auxDef_11982 p (aux_sym_1256.aux_sym_7932 p) n l := by
  have aux_sym_8036 : ∀ {l : auxDef_6520 ι φ s} {m : ℕ} (h : m < n), l ≠ auxDef_3010 ∨ m ≠ 0 →
      (⟨(l, m), h⟩ : aux_sym_384 (fun _ : auxDef_6520 ι φ s => n)) ≠ auxDef_10509 n hn := by
    rintro l m h hl he
    simp only [auxDef_10509, Subtype.mk.injEq, Prod.mk.injEq] at he
    tauto
  have huni : ∀ l, l ≠ auxDef_3010 → WittVector.map (aux_sym_3584 (aux_sym_1256.aux_sym_7932 p) n hn).toRingHom
      (aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) l) =
        aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) l := by
    intro l hl
    refine WittVector.ext fun m => ?_
    rw [WittVector.map_coeff]
    dsimp only [aux_sym_3790, WittVector.coeff_mk]
    by_cases hm : m < n
    · rw [dite_eq_left hm]
      exact aux_eq_lem_5938 _ hn (aux_sym_8036 hm (Or.inl hl))
    · rw [dite_eq_right hm]
      exact map_zero _
  rcases l with l | (_ | q)
  · exact huni _ Sum.inl_ne_inr
  · refine WittVector.ext fun m => ?_
    have hd : ∀ m,
        (1 : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_6520 ι φ s => n))).coeff m = 0 ∨
        (wittDef_9 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n).coeff m = 0 := by
      rintro (_ | m)
      · exact Or.inr (coeff_eq_zero_lem_5 _)
      · exact Or.inl (by simp)
    rw [WittVector.map_coeff, show auxDef_11982 p (aux_sym_1256.aux_sym_7932 p) n (Sum.inr (Sum.inl ())) =
      1 + wittDef_9 p _ n from rfl, WittVector.coeff_add_of_disjoint (h := hd)]
    dsimp only [aux_sym_3790, wittDef_9, WittVector.coeff_mk]
    rcases m with _ | m
    · rw [dite_eq_left hn, WittVector.one_coeff_zero, dite_eq_right (by omega), add_zero]
      exact aux_eq_lem_16083 _ hn
    · rw [WittVector.one_coeff_eq_of_pos p _ _ m.succ_pos, zero_add]
      by_cases hm : m + 1 < n
      · rw [dite_eq_left hm, dite_eq_left ⟨m.succ_pos, hm⟩]
        exact aux_eq_lem_5938 _ hn (aux_sym_8036 hm (Or.inr m.succ_ne_zero))
      · rw [dite_eq_right hm, dite_eq_right fun h => hm h.2]
        exact map_zero _
  · exact huni _ (by simp [auxDef_3010])

theorem witt_coeff_lem_7 (i : κ) {j : ℕ} (hj : j < n) :
    (WittVector.map (aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom
        (mvpolyAevalDef_69 p n ρ i)).coeff j =
      (wittFinsetSumDef p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_10427 (aux_sym_5226 n k τ) (ρ i)) *
        aeval (auxDef_11982 p (aux_sym_1256.aux_sym_7932 p) n)
          (aux_sym_45 (s := s) (aux_sym_5226 n k τ) (aux_sym_10427 (aux_sym_5226 n k τ) (ρ i))
            (ρ i))).coeff j := by
  have hn : 0 < n := by omega
  suffices h : WittVector.truncate n (WittVector.map
      (aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom
        (mvpolyAevalDef_69 p n ρ i)) =
      WittVector.truncate n
        (wittFinsetSumDef p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_10427 (aux_sym_5226 n k τ) (ρ i)) *
          aeval (auxDef_11982 p (aux_sym_1256.aux_sym_7932 p) n)
            (aux_sym_45 (s := s) (aux_sym_5226 n k τ) (aux_sym_10427 (aux_sym_5226 n k τ) (ρ i))
              (ρ i))) by
    have hc := congrArg (·.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at hc
  have hx : ∀ l : ι, WittVector.truncate n (WittVector.map
      (aux_sym_9237 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom
        (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l)) =
      WittVector.truncate n (auxDef_11982 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n (Sum.inl l)) *
        WittVector.truncate n (wittFinsetSumDef p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_5226 n k τ l)) := by
    intro l
    rw [← map_mul]
    refine TruncatedWittVector.ext fun m => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    have hm : (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
      simp [aux_sym_3790, m.isLt]
    rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aux_sym_9237, ev]
    exact aeval_X _ _
  calc _ = aeval (fun l => WittVector.truncate n
          (auxDef_11982 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n (Sum.inl l)) *
          WittVector.truncate n (wittFinsetSumDef p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_5226 n k τ l)))
          (ρ i) := by
        rw [mvpolyAevalDef_69, aeval_of_mvpoly_lem_11, aeval_of_mvpoly_lem_11]
        exact congrArg (fun x => aeval x (ρ i)) (funext hx)
    _ = _ := by
        refine (aeval_of_mvpoly_lem_20 (aux_sym_5226 n k τ) (ρ i)
          (⇑(WittVector.truncate n) ∘ auxDef_11982 p (aux_sym_1256.aux_sym_7932 p) n)
          (fun m => WittVector.truncate n (wittFinsetSumDef p (aux_sym_1256.aux_sym_7932 p) n m))
          (fun m => witt_lem_38 hn m)).trans ?_
        rw [map_mul, aeval_of_mvpoly_lem_11]

theorem coeff_aeval_of_mvpoly_lem_8 (hn : 0 < n) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ)
    {j : ℕ} (hj : j < n) :
    aux_sym_3584 (aux_sym_1256.aux_sym_7932 p) n hn ((mvpolyAevalDef_36 (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
      (aeval (auxDef_11982 p (aux_sym_1256.aux_sym_7932 p) n)
        (aux_sym_45 (s := s) (aux_sym_5226 n k τ) (aux_sym_10427 (aux_sym_5226 n k τ) (ρ i))
          (ρ i))).coeff j := by
  rw [mvpolyAevalDef_36, mvpolyDef_103]
  refine (WittVector.map_coeff (aux_sym_3584 (aux_sym_1256.aux_sym_7932 p) n hn).toRingHom _ j).symm.trans ?_
  have h : ⇑(WittVector.map (aux_sym_3584 (aux_sym_1256.aux_sym_7932 p) n hn).toRingHom) ∘
      aux_sym_3790 p (fun _ : auxDef_6520 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) = auxDef_11982 p (aux_sym_1256.aux_sym_7932 p) n :=
    funext (witt_lem_69 hn)
  rw [aeval_of_mvpoly_lem_11, h]

end aux_sym_4781.AuxNs1107
