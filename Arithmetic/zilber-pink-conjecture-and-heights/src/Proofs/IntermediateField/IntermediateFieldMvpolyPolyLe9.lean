import Proofs.MvPolynomial.MvpolyPolyRingHomLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_3096
open Polynomial

variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem aux_sym_6212 (Y : ℕ) : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
theorem aux_sym_5701.add {x y : ℝ} {a : ℕ} (h : aux_sym_5701 x a) (h' : aux_sym_5701 y a) : aux_sym_5701 (x + y) (a + 1) :=
  ⟨add_nonneg h.1 h'.1, by rw [pow_succ]; linarith [h.2, h'.2]⟩
theorem aux_sym_5701.mono {x : ℝ} {a b : ℕ} (h : aux_sym_5701 x a) (l : a ≤ b) : aux_sym_5701 x b := ⟨h.1, h.le l⟩
theorem aux_sym_5701.aux_decl_157 {m Y : ℕ} (h : m ≤ 2 ^ Y) : aux_sym_5701 m Y := ⟨by positivity, by exact_mod_cast h⟩

theorem aux_mem_lem_694 {N : ℤ} (hN : N ≠ 0) {a : L} (h : N * a ∈ aux_sym_4464 T) : a ∈ aux_sym_4464 T := by
  have := mul_mem (aux_mem_lem_207 T (N : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hN)] at this
theorem aux_mem_lem_2309 {N : ℕ} (hN : 0 < N) {a : L} (h : N * a ∈ aux_sym_4464 T) : a ∈ aux_sym_4464 T :=
  aux_mem_lem_694 (N := N) (by omega) (by simpa using h)

theorem aux_lem_351 {A : Subring L} (φ : A →+* ℂ) {N : ℕ} (hN : 0 < N) {a : L} (ha : a ∈ A) :
    ‖val φ a‖ ≤ ‖val φ (N * a)‖ := by
  rw [aux_lem_585 φ (natCast_mem _ N) ha, aux_eq_lem_4, norm_mul, Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hN)

theorem aux_sym_226 {b : τ → L} {N D E : ℕ} {B W : ℝ} (hN : 0 < N) (hW : 1 ≤ W) (hb : ∀ i, aux_sym_4240 T (N * b i) E W) {a : L}
    (h1 : ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (b i) ≤ γ) → O.valuation a ≤ γ ^ D)
    (h2 : AuxStruct114 (aux_sym_4464 T) b a D B) : aux_sym_4240 T ((N ^ D : ℕ) * a) (E * D) (N ^ D * (B * W ^ D)) := by
  have ha : ((N ^ D : ℕ) : L) * a ∈ aux_decl_700 T := aux_iff_lem_131.2 fun O hO => by
    have vp : 0 < O.valuation N := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hN.ne'))
    have := h1 O _ ((one_le_inv₀ vp).2 (le_of_valuation_lem_427 _ N)) fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ vp, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (aux_iff_lem_131.1 (hb i).1 O hO)
    rw [← O.valuation_le_one_iff, Nat.cast_pow, map_mul, map_pow]
    exact (mul_le_mul' le_rfl this).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ vp.ne', one_pow])
  refine ⟨ha, fun φ ρ r1 r2 => ?_⟩
  have := h2 φ (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ r1)) fun i =>
    (aux_lem_351 φ hN (aux_mem_lem_2309 hN (hb i).aux_sym_6480)).trans ((hb i).2 φ ρ r1 r2)
  rw [aux_lem_585 φ (natCast_mem _ _) (aux_mem_lem_2309 (pow_pos hN D) (aux_mem_lem_2043 ha)), aux_eq_lem_4, norm_mul, Complex.norm_natCast,
    Nat.cast_pow, mul_assoc, mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem of_finset_sum_lem_2 {ν : ℤ} (hν : ν ≠ 0) {V : L} {c : ℕ → L} {d D : ℕ} {B : ℝ} (hB : 1 ≤ B) (hc : ∀ k, aux_sym_4240 T (c k) D B)
    (h : ∑ k ∈ Finset.range d, c k * V ^ k + ν * V ^ d = 0) : aux_sym_4240 T (ν.natAbs * V) D (ν.natAbs * (d * B)) := by
  have n0 : (ν : L) ≠ 0 := Int.cast_ne_zero.2 hν
  have h1 : ν * V ∈ aux_decl_700 T := aux_iff_lem_131.2 fun O hO => by
    rcases O.mem_or_inv_mem V with l | l
    · exact mul_mem (intCast_mem _ _) l
    by_cases aux_sym_1489 : V = 0
    · simp [aux_sym_1489]
    obtain rfl | ⟨m, rfl⟩ := d.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, d = m + 1)
    · simp [hν] at h
    have e : ν * V = -∑ k ∈ Finset.range (m + 1), c k * V⁻¹ ^ (m - k) := by
      apply mul_right_cancel₀ (pow_ne_zero m aux_sym_1489)
      rw [mul_assoc, ← pow_succ', ← neg_eq_of_add_eq_zero_right h, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [Nat.add_sub_cancel_left, inv_pow]; field_simp; ring
    rw [e]; exact neg_mem (sum_mem fun k _ => mul_mem (aux_iff_lem_131.1 (hc k).1 O hO) (pow_mem l _))
  have hV := aux_mem_lem_694 hν (aux_mem_lem_2043 h1)
  refine ⟨?_, fun φ ρ r1 r2 => ?_⟩
  · rw [Nat.cast_natAbs]
    rcases abs_choice ν with e | e <;> rw [e]
    exacts [h1, by simpa using neg_mem h1]
  have n1 : (ν : ℂ) ≠ 0 := Int.cast_ne_zero.2 hν
  have := congrArg (val φ) h
  rw [aux_sym_290, aux_lem_530 φ (sum_mem fun k _ => mul_mem (hc k).aux_sym_6480 (pow_mem hV k)) (mul_mem (intCast_mem _ _) (pow_mem hV d)),
    sum_lem_4 φ _ fun k _ => mul_mem (hc k).aux_sym_6480 (pow_mem hV k), aux_lem_585 φ (intCast_mem _ _) (pow_mem hV d)] at this
  simp only [aux_lem_585 φ (hc _).aux_sym_6480 (pow_mem hV _), aux_lem_531 φ hV, aux_eq_lem_60] at this
  have hb := norm_le_of_complex_lem_187 (x := val φ V) (c := fun k => (ν : ℂ)⁻¹ * val φ (c k)) (n := d) hB (one_le_pow₀ r1 (n := D)) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left this]; field_simp; ring) fun k hk => by
      have : (1 : ℝ) ≤ ‖(ν : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hν
      rw [norm_mul, norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ this)).trans (((hc k).2 φ ρ r1 r2).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ r1) (by omega)) (by linarith)))
  rw [aux_lem_585 φ (natCast_mem _ _) hV, aux_eq_lem_4, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem eval_eq_lem_119 {F : Type} [Field F] (c : τ → ℕ) (P : MvPolynomial τ ℤ) (b : τ → F) (V : F) :
    (MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (c i : ℤ)) * X) P :
      (MvPolynomial τ ℤ)[X]).eval₂ (aux_sym_1037 b) V = MvPolynomial.aeval (fun i => b i + c i * V) P := by
  refine (MvPolynomial.map_aeval _ (eval₂RingHom (aux_sym_1037 b) V) P).trans ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp

theorem aux_sym_302 (p1 : aux_sym_918) [Fintype τ] {b : τ → L} {c : τ → ℕ} {N X d : ℕ} {ν : ℤ} {Q : (MvPolynomial τ ℤ)[X]} {V z : L}
    (hX : 2 ≤ X) (hN : 0 < N) (hN' : N ≤ 2 ^ X) (hb : ∀ i, aux_sym_4240 T (N * b i) X (2 ^ X)) (hc : ∀ i, c i ≤ X) (hν : ν ≠ 0)
    (d0 : 0 < d) (dX : d ≤ X) (hd : Q.natDegree = d) (hl : Q.coeff d = MvPolynomial.C ν)
    (hQ : ∀ k, aux_sym_4958 (Q.coeff k) X (2 ^ X)) (hz : aux_sym_4240 T z X (2 ^ X)) (e : Q.eval₂ (aux_sym_1037 b) V = z) :
    ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (8 * (X * X)) ∧ ∀ i, aux_sym_4240 T (N' * (b i + c i * V)) (8 * (X * X)) (2 ^ (8 * (X * X))) := by
  have aux_sym_4166 : 2 * X ≤ X * X := Nat.mul_le_mul_right X hX
  have bN := aux_sym_5701.aux_decl_157 hN'
  have aux_sym_5482 : aux_sym_5701 ν.natAbs X := ⟨by positivity, by
    have := (hl ▸ hQ d) 0 1 le_rfl (by simp)
    simpa [Nat.cast_natAbs] using this⟩
  have s1 : ∀ k, aux_sym_4240 T ((N ^ X : ℕ) * aux_sym_1037 b (Q.coeff k)) (X * X) (2 ^ (3 * (X * X))) := fun k =>
    (aux_sym_226 hN (aux_sym_6212 X) hb (fun O γ g1 g2 => le_of_mvpoly_lem_130 g1 g2 (p1 _ _ _ _ (hQ k)).1) fun φ ρ r1 r2 => by
      rw [aeval_eq_of_mvpoly_lem_140, aux_sym_10227 φ fun i => aux_mem_lem_2309 hN (hb i).aux_sym_6480]; exact hQ k _ ρ r1 r2).mono le_rfl
      (((bN.pow le_rfl).mul ((aux_sym_5701.aux_sym_5862 X).mul ((aux_sym_5701.aux_sym_5862 X).pow le_rfl))).le (by omega))
  have s2 : aux_sym_4240 T ((N ^ X : ℕ) * z) (X * X) (2 ^ (3 * (X * X))) := ((aux_sym_4240.natCast _).mul hz).mono (by omega) (by
    rw [Nat.cast_pow]; exact ((bN.pow le_rfl).mul (aux_sym_5701.aux_sym_5862 X)).le (by omega))
  have aux_sym_7098 := of_finset_sum_lem_2 (T := T) (ν := ν * (N ^ X : ℕ)) (mul_ne_zero hν (by positivity)) (V := V) (d := d) (D := X * X)
    (c := fun k => (N ^ X : ℕ) * aux_sym_1037 b (Q.coeff k) - if k = 0 then (N ^ X : ℕ) * z else 0) (aux_sym_6212 (3 * (X * X) + 1))
    (fun k => ((s1 k).aux_sym_60 (B' := 2 ^ (3 * (X * X))) (by split_ifs; exacts [s2, aux_sym_4240.aux_sym_256 (by positivity)])).mono le_rfl
      ((aux_sym_5701.aux_sym_5862 _).add (aux_sym_5701.aux_sym_5862 _)).2) (by
      rw [eval₂_eq_sum_range, hd, Finset.sum_range_succ, hl] at e
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, d0, if_true,
        mul_assoc, ← Finset.mul_sum]
      rw [← e]; simp; ring)
  set n := (ν * (N ^ X : ℕ)).natAbs
  have aux_sym_8874 : aux_sym_5701 n (X + X * X) := by
    rw [show n = ν.natAbs * N ^ X by simp [n, Int.natAbs_mul, Int.natAbs_pow], Nat.cast_mul, Nat.cast_pow]
    exact aux_sym_5482.mul (bN.pow le_rfl)
  refine ⟨n * N, Nat.mul_pos (Int.natAbs_pos.2 (mul_ne_zero hν (by positivity))) hN, by
    exact_mod_cast (aux_sym_8874.mul bN).le (b := 8 * (X * X)) (by omega), fun i => ?_⟩
  have := ((((aux_sym_4240.natCast n).mul (hb i)).mono (D' := 0 + 0 + X * X) (by omega) le_rfl).add
    (((aux_sym_4240.natCast N).mul (aux_sym_4240.natCast (c i))).mul aux_sym_7098)).mono (D' := 8 * (X * X)) (by omega)
    ((((aux_sym_8874.mul (aux_sym_5701.aux_sym_5862 X)).mono (b := 7 * (X * X)) (by omega)).add (((bN.mul (aux_sym_5701.aux_sym_121 (hc i))).mul
      (aux_sym_8874.mul ((aux_sym_5701.aux_sym_121 dX).mul (aux_sym_5701.aux_sym_5862 _)))).mono (by omega))).le (b := 8 * (X * X)) (by omega))
  convert this using 1
  push_cast; ring

theorem aux_eq_lem_9286 {ξ : τ → L} {A : IntermediateField ℚ L} (h : A ≤ AuxNs187 ξ) :
    Module.finrank A (IntermediateField.adjoin A (Set.range ξ)) = A.relfinrank (AuxNs187 ξ) := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, IntermediateField.extendScalars_adjoin]

theorem aux_sym_8621 {ξ b : τ → L} {c : τ → ℕ} {A : IntermediateField ℚ L} (h : A ≤ AuxNs187 ξ) {V : L} (hV : V ∈ AuxNs187 ξ)
    (hb : ∀ i, b i ∈ A) (e : ∀ i, ξ i = b i + c i * V) {p : L[X]} (p0 : p ≠ 0) (hp : ∀ k, p.coeff k ∈ A)
    (hr : p.eval V = 0) : A.relfinrank (AuxNs187 ξ) ≤ p.natDegree := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap A L) p).1 ((lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hp k⟩, rfl⟩)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [eval_map_algebraMap] at hr
  have e' : IntermediateField.extendScalars h = IntermediateField.adjoin A {V} := by
    refine le_antisymm ?_ (IntermediateField.adjoin_simple_le_iff.2 hV)
    rw [IntermediateField.extendScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [e]
    exact add_mem (IntermediateField.algebraMap_mem _ (⟨_, hb i⟩ : A))
      (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ V))
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, e', natDegree_map,
    IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral ⟨q, q0, hr⟩)]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ hr) q0

theorem aux_lem_2681 {A : IntermediateField ℚ L} (h : ∀ i, T i ∈ A) : AuxNs187 T ≤ A :=
  IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h)

theorem aux_lem_11204 {A B : IntermediateField ℚ L} [Algebra.IsAlgebraic A L]
    (h : A ≤ (algebraicClosure B L).restrictScalars ℚ) : Algebra.IsAlgebraic B L :=
  ⟨fun a => IsIntegral.isAlgebraic ((aux_sym_10118 (algebraMap B L)).2 fun O hO =>
    (aux_sym_10118 (algebraMap A L)).1 (Algebra.IsIntegral.isIntegral (R := A) a) O fun x =>
      (aux_sym_10118 (algebraMap B L)).1 (mem_algebraicClosure_iff'.1 (h x.2)) O hO)⟩

theorem aux_sym_4025 [Finite σ] {T' : σ → L} (hT : IsTranscendenceBasis ℚ T) (h : ∀ i, T i ∈ aux_sym_4464 T') :
    IsTranscendenceBasis ℚ T' := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (AuxNs187 T') L := aux_lem_11204 (A := AuxNs187 T) (aux_lem_2681 fun i => mem_algebraicClosure_iff'.2
    ((aux_sym_10118 (algebraMap (AuxNs187 T') L)).2 fun O hO => aux_iff_lem_386.1 (h i) O (fun i => hO ⟨_, aux_sym_2301 T' i⟩)
      fun q => hO ⟨_, SubfieldClass.ratCast_mem _ q⟩))
  have := (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ T' hT.cardinalMk_eq_trdeg.le

theorem aux_lem_19903 (p1 : aux_sym_918) (sh : mvpolyPolyCoeffDef_3) (h3 : aux_sym_5587) (aux_sym_10106 : aux_sym_515) (aux_sym_4688 : ringHomDef_124) : mvpolyRingHomAevalDef := by
  intro m C
  let aux_sym_5055 : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let aux_sym_10569 : ℕ → ℕ := fun X => 8 * (aux_sym_5055 X * aux_sym_5055 X)
  obtain ⟨c, hc⟩ : aux_sym_5800 fun X => 4 * (aux_sym_10569 X * X) + 4 * (X * aux_sym_5055 X) + 4 * aux_sym_5055 X := by
    have aux_sym_4166 := aux_sym_5800.aux_decl_6.mul aux_sym_5800.aux_decl_6
    have aux_sym_5053 : aux_sym_5800 aux_sym_5055 := (((((aux_sym_4166.add (aux_sym_5800.const 2)).mul aux_sym_4166).add ((aux_sym_5800.aux_decl_6.add (aux_sym_5800.const 1)).mul aux_sym_5800.aux_decl_6)).add aux_sym_4166).add
      aux_sym_5800.aux_decl_6).add (aux_sym_5800.const 3)
    exact (((aux_sym_5800.const 4).mul (((aux_sym_5800.const 8).mul (aux_sym_5053.mul aux_sym_5053)).mul aux_sym_5800.aux_decl_6)).add ((aux_sym_5800.const 4).mul (aux_sym_5800.aux_decl_6.mul aux_sym_5053))).add
      ((aux_sym_5800.const 4).mul aux_sym_5053)
  obtain ⟨C', aux_sym_4688⟩ := aux_sym_4688 m (c * (C + 1))
  refine ⟨C' * c, ?_⟩
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, aux_sym_5985, aux_sym_4627, aux_sym_8566, M⟩ := aux_sym_4688 F S P hP
  have hc : 4 * (aux_sym_10569 X * X) + 4 * (X * aux_sym_5055 X) + 4 * aux_sym_5055 X ≤ X ^ c := hc X (by omega)
  have aux_sym_7821 : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left aux_sym_8566 c
  have hA : aux_sym_5055 X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : aux_sym_10569 X = 8 * (aux_sym_5055 X * aux_sym_5055 X) := rfl
  generalize aux_sym_5055 X = A at *
  have := M.basis.isAlgebraic_field
  choose aux_sym_4881 aux_sym_6872 h_step_37178 using M.poly
  have h_step_40291 : ∀ i, ξ i ∈ aux_sym_4464 T := fun i => aux_mem_lem_2309 M.pos (M.hs i).aux_sym_6480
  have : FiniteDimensional (AuxNs187 T) (IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : aux_sym_377 T (N * ξ i₀) ≤ X := (poly_finrank_le_of_intermediate_field_lem_7 (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (AuxNs187 T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, aux_sym_9551, aux_sym_6886⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have aux_sym_6886 : ∀ k, aux_sym_4958 (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (aux_sym_6886 X _ (aux_sym_6212 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((aux_sym_5701.aux_sym_105 X).pow dg).2
  have aux_sym_4746 : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) aux_sym_9551
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.aux_sym_4299, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), aux_sym_290])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval aux_sym_4881 f) = aux_sym_1037 T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [h_step_37178]; rfl
  have bN := aux_sym_5701.aux_decl_157 M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, aux_sym_1855⟩ : ∃ Q, aux_sym_4958 Q (X ^ c) (2 ^ X ^ c) ∧ aux_sym_1037 T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have aux_sym_1581 : ∀ n : ℤ, n.natAbs = N → aux_sym_4958 (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (aux_sym_4958.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval aux_sym_4881 (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((aux_sym_1581 _ (by simp)).mul (aux_sym_4958.aux_sym_39 _ fun k hk =>
        ((aux_sym_6886 (k + 1)).comp (aux_sym_6212 X) aux_sym_6872).mul ((((aux_sym_1581 _ (by simp)).mul (aux_sym_4958.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((aux_sym_5701.aux_sym_5862 X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((aux_sym_5701.aux_sym_5862 X).mul ((aux_sym_5701.aux_sym_121 (Finset.card_range X).le).mul (((aux_sym_5701.aux_sym_5862 _).mul ((aux_sym_5701.aux_sym_5862 X).pow le_rfl)).mul
        (aux_sym_5701.aux_sym_5862 _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (aux_sym_1037 T) (N * ξ i₀) = 0 := by rw [← eval_map, aux_sym_9551, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have aux_sym_1498 := aux_sym_6886 0
  generalize p.coeff 0 = G at aux_sym_4746 aux_sym_1855 aux_sym_1498
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => aux_sym_4746 (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ aux_sym_1498 : aux_sym_4958 (MvPolynomial.C g) _ _).mono le_rfl ((aux_sym_5701.aux_sym_5862 _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) aux_sym_1855
      rw [hg, aux_lem_585 ev (h_step_40291 _) (aux_sym_8037 _ h_step_40291 Q), aux_sym_10227 ev h_step_40291] at this
      simpa [M.aux_sym_4299] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, h_step_5294, he, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := sh _ G aux_sym_4746
  have aux_sym_3888 := (p1 _ _ _ _ aux_sym_1498).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have aux_sym_4181 : ∀ j, aux_sym_4958 (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), aux_sym_4958 (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((aux_sym_4958.C _).mul (aux_sym_4958.X k)).mono (by omega) (by simpa using (aux_sym_5701.aux_sym_121 ((he i).2.trans (Nat.succ_le_succ aux_sym_3888))).2)
    exact Fin.cases (aux_sym_1498.mono (by omega) ((aux_sym_5701.aux_sym_5862 _).le (by omega))) fun j =>
      ((this _ _).aux_sym_60 (this _ _)).mono le_rfl (((aux_sym_5701.aux_sym_5862 _).add (aux_sym_5701.aux_sym_5862 _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => aux_sym_1037 T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have aux_sym_10544 := eval_eq_lem_119 e G b (T 0 / e 0)
  simp only [← eT] at aux_sym_10544
  change _ = T' 0 at aux_sym_10544
  obtain ⟨N', n0, n1, aux_sym_6544⟩ := aux_sym_302 (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using aux_sym_4240.aux_sym_256 (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (aux_sym_4240.aux_sym_353 (T := T') j.succ).mono (by omega) (aux_sym_6212 A))
    (fun i => (he i).2.trans (by omega)) h_step_5294 (Nat.pos_of_ne_zero d0) (by omega) aux_sym_1323 aux_sym_1492 (fun k => (aux_sym_4257 _ _ aux_sym_1498 k).mono
      (by omega) (by
        have := (((aux_sym_5701.aux_sym_121 (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (aux_sym_5701.aux_sym_5862 ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((aux_sym_4240.aux_sym_353 0).mono (by omega) (aux_sym_6212 A)) aux_sym_10544
  simp only [← eT, ← hB] at n1 aux_sym_6544
  have aux_sym_9778 : ∀ i, T i ∈ aux_sym_4464 T' := fun i => aux_mem_lem_2309 n0 (aux_sym_6544 i).aux_sym_6480
  have eA : aux_sym_4464 T' = aux_sym_4464 T := le_antisymm
    (fun a ha => aux_iff_lem_386.2 fun O h1 h2 => aux_iff_lem_386.1 ha O (fun j => aux_sym_8037 O h1 _) h2)
    fun a ha => aux_iff_lem_386.2 fun O h1 h2 => aux_iff_lem_386.1 ha O (fun j => aux_iff_lem_386.1 (aux_sym_9778 j) O h1 h2) h2
  have bs := aux_sym_4025 M.basis aux_sym_9778
  obtain ⟨aux_sym_6025, aux_sym_398⟩ : ∃ aux_sym_6025 : aux_sym_4464 T' →+* F, ∀ a, val aux_sym_6025 a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have aux_sym_5336 : AuxNs187 T' ≤ AuxNs187 T := aux_lem_2681 fun j => aux_sym_8037 _ (aux_sym_2301 T) _
  have aux_sym_5555 : AuxNs187 T ≤ AuxNs187 ξ := aux_lem_2681 fun j => h_step_37178 j ▸ aux_sym_8037 _ (aux_sym_2301 ξ) _
  have aux_sym_9925 : ∀ i, b i ∈ AuxNs187 T' := Fin.cases (zero_mem _) fun j => div_mem (aux_sym_2301 T' _) (natCast_mem _ _)
  have bN' := aux_sym_5701.aux_decl_157 n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, aux_sym_6025, N' ^ X * N, aux_sym_5985, by omega, aux_sym_7821, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (aux_sym_398 _).trans (M.aux_sym_4299 i), fun j => ⟨_, ((aux_sym_4181 j).comp (aux_sym_6212 X) aux_sym_6872).mono (by omega)
      (((aux_sym_5701.aux_sym_5862 A).mul ((aux_sym_5701.aux_sym_5862 X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, aux_sym_1855⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (aux_sym_226 n0 (aux_sym_6212 _) aux_sym_6544 ((aux_sym_10106 _ L T M.basis _ X _ (aux_sym_6212 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((aux_sym_5701.aux_sym_5862 X).mul ((aux_sym_5701.aux_sym_5862 _).pow le_rfl))).le (by omega))
  · have r1 := aux_sym_8621 aux_sym_5336 (div_mem (aux_sym_2301 T 0) (natCast_mem _ (e 0))) aux_sym_9925 eT (p := map (aux_sym_1037 b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, aux_sym_1492, coeff_C_of_ne_zero d0] at this
        simp [h_step_5294] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aux_sym_8037 _ aux_sym_9925 _) (by split_ifs; exacts [aux_sym_2301 T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans aux_sym_10544).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [aux_eq_lem_9286 aux_sym_5555] at r2
    rw [aux_eq_lem_9286 (aux_sym_5336.trans aux_sym_5555), ← IntermediateField.relfinrank_mul_relfinrank aux_sym_5336 aux_sym_5555, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (aux_sym_1323.trans_le aux_sym_3888)))).trans (by omega)
  · have aux_sym_7014 : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at aux_sym_7014
    have := M.indep _ ((sf.comp (aux_sym_6212 A) aux_sym_4181).mono (by omega) (((aux_sym_5701.aux_sym_5862 _).mul ((aux_sym_5701.aux_sym_5862 A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [aux_sym_398]
      simp only [T', aeval_eq_of_mvpoly_lem_140, aux_sym_10227 ev (aux_sym_1568 T)])
    refine aux_injective_lem_138 bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)

end aux_sym_9078.aux_sym_3096
