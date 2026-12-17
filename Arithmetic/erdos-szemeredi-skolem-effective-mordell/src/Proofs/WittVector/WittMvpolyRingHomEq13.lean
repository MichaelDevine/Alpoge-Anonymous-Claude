import Proofs.WittVector.WittMvpolySubmodule26

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aeval_of_mvpoly_lem_11 {A B σ : Type*} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, hP, Function.comp_apply]

theorem aux_lem_14675 (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i * ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem finset_sum_mem_lem_46 {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem coeff_eq_zero_lem_64 {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem of_prime_lem_65 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    auxDef_11057 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) = aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inl l) := rfl

theorem eq_of_prime_lem_51 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    auxDef_11057 (ι := ι) (φ := φ) (s := s) p K n aux_sym_6521 = 1 + wittDef_24 p K n := rfl

theorem of_prime_lem_158 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    auxDef_11057 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem aeval_eq_of_mvpoly_lem_91 {R : Type*} [CommRing R] (w : ι → ℕ) (U : MvPolynomial ι ℤ) (pt : auxDef_1121 ι φ s → R)
    (b : ℕ → R) (hb : ∀ k, b k * pt aux_sym_6521 ^ k = 1) :
    aeval (fun l => pt (Sum.inl l) * b (w l)) U = b (aux_sym_1547 w U) * aeval pt (hom (s := s) w (aux_sym_1547 w U) U) := by
  classical
  have h1 : pt aux_sym_6521 * b 1 = 1 := by rw [mul_comm, ← pow_one (pt aux_sym_6521), hb]
  have hu : IsUnit (pt aux_sym_6521) := ⟨⟨pt aux_sym_6521, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ aux_sym_1547 w U := Finset.le_sup (f := fun a => Finsupp.weight w a) ha
  have hm : ∀ i, b (w i) ^ (a i) * pt aux_sym_6521 ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt aux_sym_6521 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b (aux_sym_1547 w U) * pt aux_sym_6521 ^ (aux_sym_1547 w U - Finsupp.weight w a) * pt aux_sym_6521 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b (aux_sym_1547 w U) * pt aux_sym_6521 ^ (aux_sym_1547 w U - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, map_mul, aeval_rename, map_pow, aeval_X, aeval_monomial,
    aeval_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem aux_eq_lem_3724 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    aux_sym_8476 (ι := ι) (φ := φ) (s := s) K n hn (X (aux_decl_148 n hn)) = 1 := by
  rw [aux_sym_8476]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem aux_eq_lem_16380 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n))
    (aux_sym_6589 : v ≠ aux_decl_148 n hn) : aux_sym_8476 K n hn (X v) = X v := by
  rw [aux_sym_8476]
  refine (aeval_X _ _).trans ?_
  exact if_neg aux_sym_6589

theorem coeff_eq_zero_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (wittDef_24 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [wittDef_24]

theorem witt_eq_of_prime_lem_5 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (aux_sym_2730 : ℕ) :
    WittVector.truncate n (aux_sym_9925 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n aux_sym_2730) *
      WittVector.truncate n (1 + wittDef_24 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n) ^ aux_sym_2730 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (wittDef_24 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) (m + 1)) with h_step_50861
  have hN : N ^ (m + 1) = 0 := by
    rw [h_step_50861, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeff_eq_zero_lem_64 _ (coeff_eq_zero_of_prime_lem p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ aux_sym_2730, WittVector.truncate (m + 1) (aux_sym_9925 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) (m + 1) aux_sym_2730) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((aux_sym_2730 + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro aux_sym_2730
    simp only [aux_sym_9925, map_sum, map_mul, map_intCast, map_pow, h_step_50861]
  rw [map_add, map_one, ← h_step_50861]
  induction aux_sym_2730 with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ aux_sym_2730 ih =>
    rw [hB] at ih ⊢
    have step := finset_sum_mem_lem_46 N m hN (fun i => (-1 : ℤ) ^ i * ((aux_sym_2730 + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((aux_sym_2730 + i - 1).choose i : ℤ)) (by simp) (fun i => aux_lem_14675 aux_sym_2730 i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ aux_sym_2730), ← mul_assoc, step, ih]

end

theorem aux_lem_12287 : wittMvpolyPrimeDef_20 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ i j hj
  constructor
  · have aux_sym_6778 : ∀ x y : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι φ s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply aux_sym_6778
    have h_step_55675 : ∀ l : ι, WittVector.truncate n (WittVector.map (algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom
        (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l)) =
        WittVector.truncate n (auxDef_11057 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n (Sum.inl l)) *
          WittVector.truncate n (aux_sym_9925 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_10288 n k τ l)) := by
      intro l
      rw [← map_mul, of_prime_lem_65]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [aux_sym_3790, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algHomDef_25, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (algHomDef_25 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom
          (mvpolyAevalDef_55 p n ρ i))
        = aeval (fun l => WittVector.truncate n (auxDef_11057 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n (Sum.inl l)) *
            WittVector.truncate n (aux_sym_9925 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_10288 n k τ l))) (ρ i) := by
          rw [show mvpolyAevalDef_55 p n ρ i = aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i) from rfl,
            aeval_of_mvpoly_lem_11, aeval_of_mvpoly_lem_11]
          simp only [Function.comp_def, h_step_55675]
      _ = WittVector.truncate n (aux_sym_9925 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i))) *
            aeval (⇑(WittVector.truncate n) ∘ auxDef_11057 (s := s) (φ := φ) p (aux_sym_1256.aux_sym_7932 p) n)
              (hom (s := s) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i)) (ρ i)) :=
          aeval_eq_of_mvpoly_lem_91 (aux_sym_10288 n k τ) (ρ i) (⇑(WittVector.truncate n) ∘ auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) n)
            (fun aux_sym_2730 => WittVector.truncate n (aux_sym_9925 p (aux_sym_1256.aux_sym_7932 p) n aux_sym_2730))
            (fun aux_sym_2730 => by
              simp only [Function.comp_apply, eq_of_prime_lem_51]
              exact witt_eq_of_prime_lem_5 p n hn aux_sym_2730)
      _ = _ := by rw [map_mul, aeval_of_mvpoly_lem_11]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι φ s => n))).coeff m = 0 := by
      intro m h
      first
        | exact WittVector.one_coeff_eq_of_pos m h
        | exact WittVector.one_coeff_eq_of_pos p _ m h
        | exact WittVector.one_coeff_eq_of_pos _ _ m h
    have hd : ∀ m, (1 : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι φ s => n))).coeff m = 0 ∨
        (wittDef_24 (ι := ι) (φ := φ) (s := s) p (aux_sym_1256.aux_sym_7932 p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (coeff_eq_zero_of_prime_lem p _ n)
      · exact Or.inl (h1 m h)
    have aux_sym_5060 : ∀ l : auxDef_1121 ι φ s, WittVector.map (aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn).toRingHom
        (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p) l) = auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [of_prime_lem_65]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aux_sym_3790, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aux_eq_lem_16380 _ n hn _ (fun h => by
            have := congrArg (fun v : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) => v.1.1) h
            simp [aux_sym_6521, aux_decl_148] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + wittDef_24 p (aux_sym_1256.aux_sym_7932 p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aux_sym_3790, wittDef_24, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact aux_eq_lem_3724 _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact aux_eq_lem_16380 _ n hn _ (fun h => by
              have := congrArg (fun v : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) => v.1.2) h
              simp [aux_decl_148] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [of_prime_lem_158]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aux_sym_3790, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aux_eq_lem_16380 _ n hn _ (fun h => by
            have := congrArg (fun v : aux_sym_384 (fun _ : auxDef_1121 ι φ s => n) => v.1.1) h
            simp [aux_sym_6521, aux_decl_148] at this)
        · rw [dif_neg hm, map_zero]
    have hr : mvpolyAevalDef_29 (s := s) p n k τ ρ u (Sum.inl i) = aeval (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p))
        (hom (s := s) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i)) (ρ i)) := rfl
    have hc : aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn ((aeval (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p))
        (hom (s := s) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i)) (ρ i))).coeff j) =
        (WittVector.map (aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn).toRingHom (aeval (aux_sym_3790 p (fun _ : auxDef_1121 ι φ s => n) (aux_sym_1256.aux_sym_7932 p))
          (hom (s := s) (aux_sym_10288 n k τ) (aux_sym_1547 (aux_sym_10288 n k τ) (ρ i)) (ρ i)))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hr, hc, aeval_of_mvpoly_lem_11]
    simp only [Function.comp_def, aux_sym_5060]

end aux_sym_5167.E.AuxNs5223
