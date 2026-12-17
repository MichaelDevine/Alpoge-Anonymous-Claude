import Proofs.Scheme.SchemeNumberFieldPolyMem
import Proofs.Matrix.MatrixRingHomAlgHomNeZero
import Proofs.LinearMap.LinearMapSubgroupComplexEq
import Proofs.Matrix.MatrixSubmoduleSubringEq
import Proofs.NumberField.NumberFieldPolyMatrixMem

namespace AuxNs4304

open SchemeGaloisNs AuxNs2092.K

variable {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem AuxNs4899.AuxNs151.aux_eq_zero_lem_1943 {F : AuxNs4899 A e g} {X : aux_sym_280 g k _ _} (cover : F.AuxNs151 X) :
    ∃ Y : aux_sym_280 g (k * 9) _ _, F.AuxNs151 Y ∧ ∀ a, Y.map a = 0 → ∃ l, a = (9 : ℝ) • aux_sym_5846 l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (V (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← aux_eq_lem_1453 (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.aux_sym_5808, mul_ne_zero X.ne_zero (by decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h => X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h => ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o => ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1, fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • aux_sym_5846 l = _
    rw [smul_comm, mul_smul, aux_eq_lem_1453 (by decide)]
  · obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
    change N.mulVec (aux_sym_5201 X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec (aux_sym_5201 X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

open aux_sym_1701 aux_sym_9917 aux_sym_4240 in
theorem AuxNs234.norm_lt_of_ring_hom_prime_lem_2 {M : AuxNs1944.AuxStruct297} {ε C Γ} [AddCommGroup C] {X : aux_sym_280 g (k * 9) C Γ} {Y : Ab M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : aux_sym_4014 →+* PadicAlgCl p} {a₀} (h : AuxNs234 ι Y.θ a₀) (t : p ≠ 3) (h_step_54887 : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • aux_sym_5846 l) {σ : Γ} {γ : RingAut aux_sym_4014} (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : ringHomPrimeNormDef_7 ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ} (n₀ : n ≠ 0) {a a' : aux_sym_9092 (Fin g)}
    (ha : X.map (n ^ 2 • aux_sym_152 a) = 0) (move : X.action σ (X.map (aux_sym_152 a)) = X.map (aux_sym_152 a')) (b : aux_sym_6119 (Fin g) 9) :
    ‖ι (aux_sym_10744 9 ε Y.θ ((16 * n) • a) b - 1 * aux_sym_10744 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (aux_ne_zero_lem_413 Y.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have one := K.norm_eq_lem_57 (ε := ι) (K.aux_lem_29175 Y.aux_sym_5355)
  have aux_sym_8231 (m : ℕ) (x : aux_sym_9092 (Fin g)) : aux_sym_152 (m • x) = m • aux_sym_152 x := map_nsmul (AddMonoidHom.mk' aux_sym_152 aux_eq_lem_12072) m x
  have k₀ : 0 < 16 * k := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) := mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : aux_sym_6119 (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : aux_sym_283 b' = aux_sym_283 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [aux_sym_283, b'] <;> push_cast <;> field_simp
  have tb : X.aux_decl_183 b' = aux_sym_79 1 (aux_sym_152 (aux_sym_9366 b)) (aux_sym_4578 X.Ω) := by
    rw [show aux_sym_152 (aux_sym_9366 b) = aux_sym_283 b by ext <;> simp [aux_sym_283, aux_sym_152, aux_sym_9366], ← hb]
    refine if_pos fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((aux_sym_6445.up b).1 ⬝ᵥ l.2 - (aux_sym_6445.up b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, aux_sym_6445.aux_sym_10726, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227, aux_sym_6445.aux_eq_lem_5543]
    push_cast
    ring
  obtain ⟨κ, aux_sym_5344⟩ : ∃ κ, ∀ x, κ * aux_sym_4578 X.Ω (aux_sym_152 x) = e (Y.θ x / Y.θ a₀) := ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← h_step_54887, Y.aux_sym_5355.aux_sym_5344, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (aux_sym_4960 (aux_sym_9366 b) x) * (Y.θ (x + aux_sym_9366 b) / Y.θ a₀)
  have v₁ (x) : κ * X.aux_decl_183 b' (aux_sym_152 x) = e (v x) := by
    rw [tb, aux_sym_79, mul_left_comm, ← aux_eq_lem_12072, aux_sym_5344, aux_eq_lem_2617, map_mul, Y.aux_sym_5355.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + aux_sym_9366 b))
  obtain ⟨G, hG, law⟩ := X.aux_exists_lem_503 σ b'
  have value (m : ℕ) (x x' : aux_sym_9092 (Fin g)) (m₀ : m ≠ 0) (hx : X.map (m ^ 2 • aux_sym_152 x) = 0)
      (u : X.action σ (X.map (aux_sym_152 x)) = X.map (aux_sym_152 x')) : (σ.1 κ • G + -κ • X.aux_decl_183 b') (aux_sym_152 ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, aux_sym_8231 _ x, law m _ _ m₀ hx u, ← aux_sym_8231]
    simp [sub_eq_add_neg]
  have add (x y : aux_sym_4014) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ := map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
  let R : Subring ℂ := Subring.map e
    { carrier := {q | ‖ι q‖ ≤ 1}
      mul_mem' := fun u w => by simpa using mul_le_one₀ u (norm_nonneg _) w
      one_mem' := by simp
      add_mem' := fun u w => (add _ _).trans (max_le u w)
      zero_mem' := by simp
      neg_mem' := by simp }
  let P : Submodule R ℂ :=
    { carrier := e '' {q | ‖ι q‖ < 1}
      add_mem' := by
        rintro _ _ ⟨x, u, rfl⟩ ⟨y, w, rfl⟩
        exact ⟨x + y, (add x y).trans_lt (max_lt u w), map_add e x y⟩
      zero_mem' := ⟨0, by simp, map_zero e⟩
      smul_mem' := by
        rintro ⟨_, x, u, rfl⟩ _ ⟨y, w, rfl⟩
        exact ⟨x * y, by simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 := norm_eq_of_prime_lem_11 (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.AuxNs431 (σ.1 κ • G + -κ • X.aux_decl_183 b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.aux_lem_14317 b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ := theta.aux_lem_157.mem_of_matrix_submodule_lem_3 (P := P) (κ := κ) X.aux_sym_5808 (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.aux_sym_5355.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := AuxNs4764.aux_eq_lem_13947 hx
      exact ⟨_, le x, (aux_sym_5344 x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := AuxNs4764.aux_eq_lem_13947 hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := AuxNs4764.aux_iff_lem_1106.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [aux_decl_185, ← hl, aux_sym_8231, smul_comm, aux_eq_lem_1453 (by decide), ← aux_eq_lem_12072, aux_sym_5344, ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ := AuxNs4764.aux_eq_lem_13947 (x := (k * 9) • aux_decl_185 ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2, ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, aux_decl_185, smul_inv_smul₀ (by positivity), aux_sym_6445.aux_eq_lem_10001, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • aux_sym_152 x) = 0 := by
        rw [hx, smul_comm, aux_decl_185, aux_eq_lem_1453 (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [aux_sym_8231, hx, aux_decl_185, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := aux_sym_152 ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := AuxNs4764.aux_lem_29426 ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by rw [Nat.cast_smul_eq_nsmul, ← aux_sym_8231, (AuxNs4764.aux_iff_lem_1106.1 hm).choose_spec]⟩)
  rw [value _ a a' (by positivity) (aux_sym_280.aux_eq_zero_lem_683 ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [aux_sym_10744, mul_div_assoc] using this

open aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_2950.T in
theorem AuxNs4899.AuxNs151.eq_of_ring_hom_prime_lem_8 {F : AuxNs4899 A e g} {X : aux_sym_280 g k _ _} (cover : F.AuxNs151 X) {p : ℕ}
    [Fact p.Prime] {ι : aux_sym_4014 →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : AuxNs181 K, ringHomPrimeNormDef_7 ι 1 γ.1 → ∀ (j : ℕ) (P : AuxStruct92 A), 3 ^ j • P = 0 → γ • P = P) {γ : AuxNs181 K}
    (f : ringHomPrimeNormDef_7 ι 1 γ.1) {N : ℕ} {P : AuxStruct92 A} (n : ¬ p ∣ N) (o : N • P = 0) : γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.aux_eq_zero_lem_1943
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, h_step_54887, hπ⟩ := number_field_eq_of_matrix_complex_lem_2 (A := aux_sym_3836 A) (j := X.map) ⟨F.dim_eq, X.aux_sym_5808, ⟨fun a z => aux_iff_lem_303.2
    (X.integral a z), _, X.ne_zero, fun l hl => (aux_iff_lem_303.1 hl).elim fun a q => q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := aux_lem_28653 (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_lem ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.aux_sym_7594 τ (AuxNs1944.aux_sym_81 b.le τ) rfl (m • a) (m • a) (h (AuxNs1944.aux_sym_81 b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := aux_lem_5192 e γ.1
  let s : SchemeGaloisNs.aux_sym_34 (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.aux_eq_lem_11567 (σ := s) hσ
  have inj : Function.Injective (aux_sym_3628.map A (i := algebraMap K aux_sym_4014) e rfl) := AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_3836 A) e rfl
  refine aux_eq_lem_9898 (A := aux_sym_3836 A) (γ := γ) (mul_ne_zero m₀ (by decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P := (aux_sym_1701.aux_sym_199 K (aux_sym_3836 A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : AuxNs1944.AuxNs181 K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.aux_sym_1139 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.aux_sym_1139 Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.aux_lem_190 t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o, ha', o', sub_zero,
      smul_zero])) (bal.norm_lt_of_ring_hom_prime_lem_2 t h_step_54887 nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ := AuxNs372.eq_of_ring_hom_alg_hom_lem_50 (A := aux_sym_3836 A) (AuxNs372.aux_lem_16877 aux_sym_199) rfl (by positivity) z
        exact (act R).trans (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' := a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans (((AuxNs372.aux_sym_3628.map (aux_sym_3836 A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end AuxNs4304
