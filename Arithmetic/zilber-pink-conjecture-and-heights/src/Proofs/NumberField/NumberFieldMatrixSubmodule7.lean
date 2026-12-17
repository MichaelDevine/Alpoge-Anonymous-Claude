import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq34

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_7951 Std auxDef_13887 aux_sym_8482 IsRat aux_sym_3395 aux_sym_4062 aux_decl_845 aux_sym_270 aux_sym_27)

@[fun_prop] def aux_sym_207 (f : ℕ → ℕ) : Prop := ∃ c, ∀ x, f x ≤ (x + 2) ^ c
@[fun_prop] theorem aux_lem_22600 : aux_sym_207 fun x => x := ⟨1, fun x => by simp⟩
@[fun_prop] theorem aux_lem_17834 (a : ℕ) : aux_sym_207 fun _ => a := ⟨a, fun _ => (Nat.lt_pow_self (by omega)).le⟩
@[fun_prop] theorem aux_lem_2835 {f g : ℕ → ℕ} (a : aux_sym_207 f) (b : aux_sym_207 g) : aux_sym_207 fun x => f x * g x :=
  ⟨_, fun x => (Nat.mul_le_mul (a.choose_spec x) (b.choose_spec x)).trans_eq (pow_add _ _ _).symm⟩
@[fun_prop] theorem aux_lem_21321 {f g : ℕ → ℕ} (a : aux_sym_207 f) (b : aux_sym_207 g) : aux_sym_207 fun x => f x + g x := by
  obtain ⟨m, a⟩ := a
  obtain ⟨n, b⟩ := b
  refine ⟨m + n + 1, fun x => ?_⟩
  have := (a x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right m n))
  have := (b x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left n m))
  rw [pow_succ]
  nlinarith
@[fun_prop] theorem aux_lem_27992 {f : ℕ → ℕ} (a : aux_sym_207 f) (n : ℕ) : aux_sym_207 fun x => f x ^ n :=
  ⟨_, fun x => (Nat.pow_le_pow_left (a.choose_spec x) n).trans_eq (pow_mul _ _ _).symm⟩
@[fun_prop] theorem aux_lem_16495 {f g : ℕ → ℕ} (a : aux_sym_207 f) (b : aux_sym_207 g) : aux_sym_207 fun x => f (g x) :=
  (aux_lem_27992 (aux_lem_21321 b (aux_lem_17834 2)) a.choose).imp fun _ h x => (a.choose_spec _).trans (h x)
theorem aux_sym_207.aux_lem_29 {f : ℕ → ℕ} (h : aux_sym_207 f) : ∃ c, ∀ X : ℝ, 0 ≤ X → (f ⌈X⌉₊ : ℝ) ≤ (X + 2) ^ c := by
  obtain ⟨c, h⟩ := h
  refine ⟨2 * c, fun X aux_sym_2679 => (show _ ≤ ((⌈X⌉₊ : ℝ) + 2) ^ c by exact_mod_cast h _).trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.ceil_lt_add_one aux_sym_2679]) c

theorem AuxNs297.mono {r : ℕ} {κ R : Type} [Ring R] {v : Matrix κ (Fin r) R} {Y Y' : ℝ} (h : AuxNs297 v Y) (le : Y ≤ Y') :
    AuxNs297 v Y' := by
  refine fun n hn => (h n hn).imp fun _ h => ⟨h.1, Submodule.span_mono (fun _ hb => ?_) h.2⟩
  exact ⟨fun j => (hb.1 j).trans le, hb.2.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1.trans le, h.2.2⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem aux_sym_2223 (p : ι → ℝ) {Q : ℕ} (h : 0 < Q) : ∃ (q : ℕ) (l : ι → ℤ), 0 < q ∧ q ≤ Q ^ Fintype.card ι ∧
    ∀ i, |((q : ℝ) • p + aux_sym_529 l) i| * Q ≤ 1 := by
  have aux_sym_9284 : (0 : ℝ) < Q := by exact_mod_cast h
  obtain ⟨a, b, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (j : Fin (Q ^ Fintype.card ι + 1)) i =>
    (⟨⌊Int.fract (j * p i) * Q⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) aux_sym_9284.le)).2
      (mul_lt_of_lt_one_left aux_sym_9284 (Int.fract_lt_one _))⟩ : Fin Q)) (by simp)
  wlog lt : a < b generalizing a b
  · exact this b a ne.symm e.symm (by omega)
  refine ⟨b - a, fun i => ⌊a * p i⌋ - ⌊b * p i⌋, by omega, by omega, fun i => ?_⟩
  have e : ⌊Int.fract (a * p i) * Q⌋₊ = ⌊Int.fract (b * p i) * Q⌋₊ := congrArg Fin.val (congrFun e i)
  have h1 := fun x : ℝ => Nat.floor_le (mul_nonneg (Int.fract_nonneg x) aux_sym_9284.le)
  have h2 := fun x : ℝ => Nat.lt_floor_add_one (Int.fract x * Q)
  rw [← abs_of_pos aux_sym_9284, ← abs_mul, show (((b - a : ℕ) : ℝ) • p + aux_sym_529 fun i => ⌊a * p i⌋ - ⌊b * p i⌋) i =
    Int.fract (b * p i) - Int.fract (a * p i) by
      simp only [aux_sym_529, Int.fract, Nat.cast_sub (show (a : ℕ) ≤ b from lt.le), Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub]
      ring, abs_le]
  constructor <;> linarith [h1 (a * p i), h2 (b * p i), e ▸ h2 (a * p i), e ▸ h1 (a * p i), h1 (b * p i)]

theorem aux_sym_3169 {A : Type} [AddCommGroup A] [Module ℚ A] {B : A →ₗ[ℚ] A →ₗ[ℚ] ℝ} (s : ∀ x y, B x y = B y x)
    (p : ∀ x, 0 ≤ B x x) (x y : A) : B x y ^ 2 ≤ B x x * B y y := by
  have := discrim_le_zero (a := B x x) (b := 2 * B x y) (c := B y y) fun t =>
    Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) fun q => by
      have := p (q • x + y)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def, s y x] at this
      linarith
  rw [discrim] at this
  linarith

omit [DecidableEq ι] in
theorem card_le_lem_32 {f g : ι → ℝ} {a b : ℝ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) :
    |f ⬝ᵥ g| ≤ Fintype.card ι * (a * b) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (hf l) (hg l) (abs_nonneg _) ((abs_nonneg _).trans (hf l)))).trans_eq (by simp))

theorem aux_le_lem_837 (hE : Std E) {X b : ℝ} (aux_sym_5952 : ∀ i j, |J i j| ≤ X) {w : ι → ℝ} (hw : ∀ i, |w i| ≤ b) :
    aux_sym_1914 E J w ≤ Fintype.card ι ^ 3 * X * b ^ 2 :=
  (le_abs_self _).trans ((card_le_lem_32 (fun i => card_le_lem_32 (aux_sym_5952 i) hw) fun i => card_le_lem_32 (a := 1)
    (fun j => by rw [map_apply]; exact_mod_cast hE.2 i j) hw).trans_eq (by ring))

theorem log_lt_lem_14 {a η : ℕ} : (a : ℝ) * (η + Real.log (((a * (η + 4) + 2) ^ 2 : ℕ) + 1)) < ((a * (η + 4) + 2) ^ 2 : ℕ) := by
  push_cast
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have e0 : (0 : ℝ) ≤ a * η := by positivity
  generalize hS : (a : ℝ) * (η + 4) + 2 = S
  have aux_sym_7370 : 2 ≤ S := by linarith
  have : Real.log (S ^ 2 + 1) ≤ 2 * S := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    nlinarith [Real.quadratic_le_exp_of_nonneg (x := 2 * S) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left this a0, mul_nonneg e0 (sub_nonneg.2 aux_sym_7370), mul_nonneg a0 (sub_nonneg.2 aux_sym_7370)]

theorem aux_sym_1168 (h0 : auxDef_6) (h1 : AuxNs474) (n1 : aux_sym_10678) (aux_sym_6544 : AuxNs197) (nz : matrixDef_173) (aux_sym_2364 : aux_sym_2948) (aux_sym_1492 : aux_sym_6486) (aux_sym_4257 : aux_sym_10036) (rel : auxDef_3761) : aux_sym_10087 := by
  intro ι _ _ M r aux_sym_3185 M0
  obtain ⟨c₁, n1⟩ := n1 ι M aux_sym_3185 M0
  obtain ⟨A, hA⟩ := exists_nat_ge c₁
  obtain ⟨c₂, aux_sym_1492⟩ := aux_sym_1492 ι
  obtain ⟨c₃, rel⟩ := rel r
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℕ, η = fun x => 1 + 2 * (A * (x + 1)) + x := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ, R = fun x => (c₂ * x * (η x + 4) + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N', hN⟩ : ∃ N' : ℕ → ℕ, N' = fun x => M * (2 * (4 * R x + 3)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ, Q = fun x => (60 * R x * (Fintype.card ι ^ 3 * x) + 1) * N' x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => R x * N' x * Q x ^ Fintype.card ι + η x := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := aux_sym_207.aux_lem_29 (f := fun x => (Y x + 1) ^ c₃ + Y x) (by subst hY hQ hN hR hη; fun_prop)
  refine ⟨c, fun E J θ g k _ X v T aux_sym_9422 aux_sym_8265 hE dX aux_sym_5952 aux_sym_2105 hX aux_sym_6589 lo G => AuxNs297.mono ?_ (hc X ((Nat.cast_nonneg _).trans dX))⟩
  have aux_sym_3582 := Nat.le_ceil X
  replace hη := congrFun hη ⌈X⌉₊
  replace hR := congrFun hR ⌈X⌉₊
  replace hN := congrFun hN ⌈X⌉₊
  replace hQ := congrFun hQ ⌈X⌉₊
  replace hY := congrFun hY ⌈X⌉₊
  beta_reduce at *
  clear hc
  generalize η ⌈X⌉₊ = η at *
  generalize R ⌈X⌉₊ = R at *
  generalize N' ⌈X⌉₊ = N' at *
  generalize Q ⌈X⌉₊ = Q at *
  generalize Y ⌈X⌉₊ = Y at *
  generalize ⌈X⌉₊ = x at *
  have aux_sym_7579 : 0 < R := hR ▸ by positivity
  have aux_sym_3759 : 0 < N' := hN ▸ by positivity
  have aux_sym_9284 : 0 < Q := hQ ▸ by positivity
  have p0 : ∀ {P}, aux_sym_9507 (aux_decl_224 E θ M P) → 0 ≤ complexDef_631 (aux_decl_224 E θ M P) := fun ⟨t, h⟩ =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨𝒜, a1, a2, a3⟩ := n1 E J θ g T aux_sym_9422 aux_sym_8265 aux_sym_2105
  have hC : c₁ * (complexDef_631 (aux_decl_224 E θ M 0) + 1) ≤ A * (x + 1) :=
    mul_le_mul hA (by linarith) (by linarith [p0 aux_sym_2105]) (Nat.cast_nonneg _)
  have C0 : (0 : ℝ) ≤ A * (x + 1) := by positivity
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  replace hη : (η : ℝ) = 1 + 2 * (A * (x + 1)) + x := by exact_mod_cast hη
  obtain ⟨B, aux_sym_4960, hB⟩ := aux_sym_6544 𝒜 (fun P => complexDef_631 (aux_decl_224 E θ M P)) _ (fun P => p0 ((a1 _).1 P.2)) fun P P' =>
    ((a3 _ P.2).2 _ P'.2).trans hC
  have aux_sym_5846 : ∀ (l : ι → ℤ) y, B ⟨aux_sym_529 l, a2 l⟩ y = 0 := fun l y => by
    suffices B ⟨aux_sym_529 l, a2 l⟩ ⟨aux_sym_529 l, a2 l⟩ = 0 by simpa [this] using aux_sym_3169 aux_sym_4960 (fun x => (hB x).1) ⟨aux_sym_529 l, a2 l⟩ y
    refine ((hB _).1.eq_or_lt.resolve_right fun h => ?_).symm
    obtain ⟨t, ht⟩ := exists_nat_gt (η / B ⟨aux_sym_529 l, a2 l⟩ ⟨aux_sym_529 l, a2 l⟩)
    have e : (⟨aux_sym_529 (t • l), a2 _⟩ : 𝒜) = t • ⟨aux_sym_529 l, a2 l⟩ := Subtype.ext (funext fun i => by simp [aux_sym_529])
    have aux_sym_8407 := (abs_le.1 (hB ⟨aux_sym_529 (t • l), a2 _⟩).2).2
    have aux_sym_6691 := ((h1.1 _ _ (aux_decl_224 E θ M (aux_sym_529 (t • l))) _ 0 (aux_lem_17471 fun a => by
      obtain ⟨z, c, aux_sym_7014, e⟩ := complex_eq_lem_469 T M0 (M • t • l + fun i => ((a i : ℕ) : ℤ))
      refine ⟨aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 M fun i => (a i : ℕ)) (aux_sym_53 1 (t • l)) / 2) * z, 2 * (M * 1), c, by positivity, by
        rw [mul_pow, aux_sym_2859.D.aux_eq_lem_15002 E M0 one_pos, mul_one, aux_sym_7014, one_mul], ?_⟩
      rw [mul_assoc, ← e 0, aux_eq_lem_16499, aux_eq_lem_6825 M0, aux_lem_32901]
      simp [aux_decl_224, aux_sym_1065, aux_sym_165, aux_eq_lem_14222])).2 aux_sym_2105 (complex_ne_zero_lem_8 ((a1 _).1 (a2 _))).1).2
    rw [div_lt_iff₀ h] at ht
    nth_rw 1 2 [e] at aux_sym_8407
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_zero, add_zero] at aux_sym_8407 aux_sym_6691
    nlinarith [mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ t * t by exact_mod_cast Nat.le_mul_self t) h.le]
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin r → ℤ) →ₗ[ℤ] 𝒜, ∀ n, (φ n : ι → ℝ) = v *ᵥ aux_sym_529 n :=
    ⟨Fintype.linearCombination ℤ fun j => ⟨vᵀ j, (a1 _).2 (aux_sym_6589 j).1⟩, fun n => funext fun i => by
      simp [Fintype.linearCombination_apply, mulVec, dotProduct, aux_sym_529, mul_comm]⟩
  have tor : ∀ n (e : ℕ) a, 0 < e → e • (v *ᵥ aux_sym_529 n) = aux_sym_529 a → √(B (φ n) (φ n)) = 0 := fun n e a e0 h => by
    have := aux_sym_5846 a (φ n)
    rw [show (⟨aux_sym_529 a, a2 a⟩ : 𝒜) = e • φ n from Subtype.ext (h.symm.trans (by rw [← hφ]; rfl)), map_nsmul, LinearMap.smul_apply,
      smul_eq_zero] at this
    rw [this.resolve_left e0.ne', Real.sqrt_zero]
  have aux_sym_10411 : ∀ n, √(B (φ n) (φ n)) * Y < 1 → ∃ (e : ℕ) (a : ι → ℤ), 0 < e ∧ e ≤ Y ∧ e • (v *ᵥ aux_sym_529 n) = aux_sym_529 a := by
    intro n hn
    obtain ⟨q, l, q0, h_step_49388, hq⟩ := aux_sym_2223 (v *ᵥ aux_sym_529 n) aux_sym_9284
    refine ⟨q, -l, q0, h_step_49388.trans (hY ▸ (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)), ?_⟩
    obtain ⟨c1, c2, aux_sym_10146⟩ := aux_sym_4257 ι E J θ T
    obtain ⟨W, hW⟩ := aux_sym_10146 ((N' : ℝ) • ((q : ℝ) • v *ᵥ aux_sym_529 n + aux_sym_529 l))
    by_contra ne
    obtain ⟨y, hy⟩ := c2 (nz ι E J θ g T aux_sym_9422) W (4 * R + 3) hW.1.1 (by
      rintro rfl
      refine ne ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 hW.1.2.2).resolve_left (by positivity))]
      exact funext fun i => (Int.cast_neg _).symm)
    have aux_sym_6486 := aux_sym_1492 E J θ k η N' R ((N' : ℝ) • ((q : ℝ) • v *ᵥ aux_sym_529 n + aux_sym_529 l)) (fun i => M • y i) T aux_sym_3759 (by linarith) ?_
      (fun σ hσ N aux_sym_3759 => ?_) (fun N aux_sym_3759 aux_sym_2809 t ht => ?_) (fun P z => ?_) ?_
    · obtain ⟨ξ, h_step_55555, h⟩ := aux_sym_2364 ι E J _ _ (nsmulAddMonoidHom N').range N' _ W aux_sym_3759 (fun a => ⟨a, rfl⟩)
        (fun i => (aux_sym_2859.aux_lem_1878 ι E J).2.1 _ _ T.aux_sym_5811) hW fun m => (aux_sym_6486 m).imp fun ξ h => ⟨h.1, by
          rintro j hj _ ⟨a, rfl⟩
          exact h.2 j (hj.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast aux_sym_7579))) a⟩
      exact h_step_55555 (hy ξ (by simpa only [hN, aux_eq_lem_14646 M0] using h))
    · have b := aux_le_lem_837 hE (fun i j => (aux_sym_5952 i j).trans aux_sym_3582) (b := 1 / (60 * R * (Fintype.card ι ^ 3 * x) + 1))
        (w := (N' : ℝ) • ((q : ℝ) • v *ᵥ aux_sym_529 n + aux_sym_529 l)) fun i => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, le_div_iff₀ (by positivity)]
          refine le_of_eq_of_le ?_ (hq i)
          rw [hQ]
          push_cast
          ring
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
      rw [← mul_assoc, div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      nlinarith [show (0 : ℝ) ≤ 60 * R * (Fintype.card ι ^ 3 * x) by positivity]
    · obtain ⟨u, c, h⟩ := G σ hσ N aux_sym_3759 n
      refine ⟨u, (q : ℤ) • c + (u *ᵥ l - l), ?_⟩
      simpa [show aux_sym_529 (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, -nsmul_eq_mul, -zsmul_eq_mul, -smul_add] using
        c1 N σ u _ _ aux_sym_3759 (c1 N σ u _ c aux_sym_3759 h q l) N' 0
    · have e : (t : ℝ) • (N' : ℝ) • ((q : ℝ) • v *ᵥ aux_sym_529 n + aux_sym_529 l) = (t • N' • (q • φ n + ⟨aux_sym_529 l, a2 l⟩) : 𝒜) := by
        simp [← hφ, Rat.cast_smul_eq_qsmul, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]
      rw [e]
      refine ((a3 _ (Subtype.prop _)).1 N aux_sym_3759 ((hN ▸ dvd_mul_right _ _).trans aux_sym_2809)).imp_right fun h => h.trans ?_
      have aux_sym_8407 := (abs_le.1 (hB (t • N' • (q • φ n + ⟨aux_sym_529 l, a2 l⟩))).2).1
      generalize complexDef_631 (aux_decl_224 E θ M (Subtype.val _)) = z at aux_sym_8407 ⊢
      simp only [map_smul, map_nsmul, map_add, LinearMap.smul_apply, LinearMap.add_apply, aux_sym_5846, aux_sym_4960 _ ⟨aux_sym_529 l, _⟩,
        nsmul_eq_mul, Rat.smul_def, add_zero, mul_zero] at aux_sym_8407
      have aux_sym_6691 : |(t : ℝ)| * N' * q ≤ Y := by
        exact_mod_cast (show |t| * N' * q ≤ R * N' * (Q ^ Fintype.card ι : ℕ) by gcongr).trans (by exact_mod_cast hY ▸ Nat.le_add_right _ _)
      have aux_sym_5404 := pow_le_one₀ (n := 2) (by positivity) ((mul_le_mul_of_nonneg_left aux_sym_6691 (Real.sqrt_nonneg _)).trans hn.le)
      rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hB _).1] at aux_sym_5404
      nlinarith
    · obtain ⟨a, ha⟩ := lo P z
      refine ⟨(2 * (4 * R + 3)) • fun i => ((a i : ℕ) : ℤ), ha.trans ?_⟩
      rw [hN, mul_comm M, aux_eq_lem_14646 (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)
    · have := log_lt_lem_14 (a := c₂ * x) (η := η)
      rw [← hR, Nat.cast_mul] at this
      refine lt_of_le_of_lt ?_ this
      have := Real.log_nonneg (show (1 : ℝ) ≤ R + 1 by simp)
      gcongr
      exact_mod_cast dX.trans aux_sym_3582
  clear n1 aux_sym_1492 a3 hR hN hQ lo G p0 aux_sym_5846
  have aux_sym_7699 : (η : ℝ) ≤ Y := by exact_mod_cast hY ▸ Nat.le_add_left _ _
  rintro n ⟨e, a, e0, he⟩
  refine (rel (fun n => √(B (φ n) (φ n))) Y (by linarith) (fun a b => ?_) (fun t a => ?_) (fun j => ?_)
    (fun n h => (aux_sym_10411 n h).elim fun e ⟨a, h⟩ => tor n e a h.1 h.2.2) n (tor n e a e0 he)).imp fun q h =>
      ⟨h.1, Submodule.span_mono (fun b hb => ?_) h.2⟩
  · rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (hB _).1, Real.sq_sqrt (hB _).1, mul_assoc,
      ← Real.sqrt_mul (hB _).1]
    simp only [map_add, LinearMap.add_apply, aux_sym_4960 (φ b) (φ a)]
    linarith [Real.le_sqrt_of_sq_le (aux_sym_3169 aux_sym_4960 (fun x => (hB x).1) (φ a) (φ b))]
  · simp only [map_zsmul, LinearMap.smul_apply]
    rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]
  · have aux_sym_8407 := (abs_le.1 (hB (φ (Pi.single j 1))).2).2
    rw [hφ, show v *ᵥ aux_sym_529 (Pi.single j 1) = vᵀ j from funext fun i => by
      simp [mulVec, dotProduct, aux_sym_529, Pi.single_apply]] at aux_sym_8407
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(aux_sym_6589 j).2]
  · obtain ⟨e, a, e0, h⟩ := aux_sym_10411 b (by rw [hb.1, zero_mul]; exact one_pos)
    exact ⟨fun j => (hb.2 j).trans (by push_cast; linarith), e, a, e0,
      by exact_mod_cast h.1.trans (Nat.le_add_left _ _), h.2⟩

end aux_sym_2832.aux_sym_2594
