import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly23
import Proofs.Matrix.MatrixSubmoduleSubringEq2

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

variable {K : intermediateFieldDef_13} [NumberField K] {A : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem AuxNs4899.AuxNs151.aux_eq_zero_lem_1943 {F : AuxNs4899 A e g} {X : aux_sym_280 g k _ _}
    (cover : F.AuxNs151 X) :
    ∃ Y : aux_sym_280 g (k * 9) _ _, F.AuxNs151 Y ∧ ∀ a, Y.map a = 0 → ∃ l,
      a = (9 : ℝ) • aux_sym_1429 l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (auxDef_5114 (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← aux_eq_lem_1453 (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.aux_sym_5808, mul_ne_zero X.ne_zero (by
    decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h =>
      X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h =>
      ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o =>
        ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1,
          fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by
            simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by
      simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • aux_sym_1429 l = _
    rw [smul_comm, mul_smul, aux_eq_lem_1453 (by decide)]
  · obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
    change N.mulVec (matrixComplexDef_131 X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec
      (matrixComplexDef_131 X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

theorem AuxNs234.norm_lt_of_ring_hom_prime_lem_2 {M : intermediateFieldDef_80} {ε C Γ} [AddCommGroup C] {X : aux_sym_280 g (k * 9) C Γ}
    {Y : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : aux_sym_7787 →+* PadicAlgCl p} {a₀} (h : AuxNs234 ι Y.θ a₀) (t : p ≠ 3)
      (h_step_54887 : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • aux_sym_1429 l) {σ : Γ} {γ : RingAut aux_sym_7787}
      (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : ringHomPrimeNormDef_6 ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ}
      (n₀ : n ≠ 0) {a a' : auxDef_12653 (Fin g)}
    (ha : X.map (n ^ 2 • aux_sym_10426 a) = 0) (move : X.action σ (X.map (aux_sym_10426 a)) = X.map
      (aux_sym_10426 a')) (b : auxDef_246 (Fin g) 9) :
    ‖ι (auxDef_12635 9 ε Y.θ ((16 * n) • a) b - 1 * auxDef_12635 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι
      (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (aux_ne_zero_lem_279 Y.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have one := AuxNs3220.norm_eq_lem_95 (ε := ι) (AuxNs3220.of_ring_hom_complex_lem_39 Y.aux_sym_5355)
  have aux_sym_8231 (m : ℕ) (x : auxDef_12653 (Fin g)) : aux_sym_10426 (m • x) = m • aux_sym_10426 x :=
    map_nsmul (AddMonoidHom.mk' aux_sym_10426 aux_eq_lem_2824) m x
  have k₀ : 0 < 16 * k :=
    Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) :=
    mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : auxDef_246 (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : auxDef_9866 b' = auxDef_9866 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [auxDef_9866, b'] <;> push_cast <;> field_simp
  have tb : X.aux_decl_183 b' = aux_decl_655 1 (aux_sym_10426 (auxDef_8180 b))
    (matrixComplexDef_110 X.Ω) := by
    rw [show aux_sym_10426 (auxDef_8180 b) = auxDef_9866 b by
      ext <;> simp [auxDef_9866, aux_sym_10426, auxDef_8180], ← hb]
    refine ite_eq_left fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((auxDef_12637 b).1 ⬝ᵥ l.2 - (auxDef_12637 b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, aux_eq_lem_14743, aux_eq_lem_8181,
      aux_eq_lem_8181, aux_eq_lem_14144, aux_eq_lem_11825]
    push_cast
    ring
  obtain ⟨κ, aux_sym_5344⟩ : ∃ κ, ∀ x, κ * matrixComplexDef_110 X.Ω (aux_sym_10426 x) = e (Y.θ x / Y.θ a₀) :=
    ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← h_step_54887, Y.aux_sym_5355.aux_sym_5344, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (auxDef_2073 (auxDef_8180 b) x) * (Y.θ (x + auxDef_8180 b) / Y.θ a₀)
  have v₁ (x) : κ * X.aux_decl_183 b' (aux_sym_10426 x) = e (v x) := by
    rw [tb, aux_decl_655, mul_left_comm, ← aux_eq_lem_2824, aux_sym_5344, aux_eq_lem_5770,
      map_mul, Y.aux_sym_5355.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by
      simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + auxDef_8180 b))
  obtain ⟨G, hG, law⟩ := X.aux_exists_lem_503 σ b'
  have value (m : ℕ) (x x' : auxDef_12653 (Fin g)) (m₀ : m ≠ 0)
    (hx : X.map (m ^ 2 • aux_sym_10426 x) = 0)
      (u : X.action σ (X.map (aux_sym_10426 x)) = X.map (aux_sym_10426 x')) :
        (σ.1 κ • G + -κ • X.aux_decl_183 b') (aux_sym_10426 ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, aux_sym_8231 _ x, law m _ _ m₀ hx u, ← aux_sym_8231]
    simp [sub_eq_add_neg]
  have add (x y : aux_sym_7787) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ :=
    map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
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
        exact ⟨x * y, by
          simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 :=
    norm_eq_of_prime_lem_2 (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.AuxNs431 (σ.1 κ • G + -κ • X.aux_decl_183 b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.aux_lem_14317 b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ :=
    theta.aux_lem_157.mem_of_matrix_submodule_lem_3 (P := P) (κ := κ) X.aux_sym_5808 (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.aux_sym_5355.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := aux_eq_lem_14696 hx
      exact ⟨_, le x, (aux_sym_5344 x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := aux_eq_lem_14696 hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := aux_iff_lem_353.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [aux_decl_185, ← hl, aux_sym_8231, smul_comm, aux_eq_lem_1453 (by decide), ← aux_eq_lem_2824, aux_sym_5344,
        ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ :=
        aux_eq_lem_14696 (x := (k * 9) • aux_decl_185 ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2,
        ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, aux_decl_185, smul_inv_smul₀ (by
          positivity), aux_eq_lem_14980, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • aux_sym_10426 x) = 0 := by
        rw [hx, smul_comm, aux_decl_185, aux_eq_lem_1453 (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by
        rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [aux_sym_8231, hx, aux_decl_185, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := aux_sym_10426 ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := aux_ne_zero_lem_182 ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by
        rw [Nat.cast_smul_eq_nsmul, ← aux_sym_8231,
          (aux_iff_lem_353.1 hm).choose_spec]⟩)
  rw [value _ a a' (by
    positivity) (aux_sym_280.aux_eq_zero_lem_683 ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by
    rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [auxDef_12635, mul_div_assoc] using this

theorem AuxNs4899.AuxNs151.eq_of_ring_hom_prime_lem_8 {F : AuxNs4899 A e g} {X : aux_sym_280 g k _ _}
    (cover : F.AuxNs151 X) {p : ℕ}
    [Fact p.Prime] {ι : aux_sym_7787 →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : auxDef_1946 K, ringHomPrimeNormDef_6 ι 1 γ.1 → ∀ (j : ℕ) (P : algHomDef_172 A),
      3 ^ j • P = 0 → γ • P = P) {γ : auxDef_1946 K}
    (f : ringHomPrimeNormDef_6 ι 1 γ.1) {N : ℕ} {P : algHomDef_172 A} (n : ¬ p ∣ N) (o : N • P = 0) :
      γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.aux_eq_zero_lem_1943
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, h_step_54887, hπ⟩ :=
    AuxNs4048.number_field_eq_of_matrix_complex_lem (A := AuxNs4048.auxDef_3296 A) (j := X.map) ⟨F.dim_eq, X.aux_sym_5808,
    ⟨fun a z => aux_iff_lem_1042.2
    (X.integral a z), _, X.ne_zero, fun l hl => (aux_iff_lem_1042.1 hl).elim fun a q =>
      q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := aux_lem_28653 (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_lem ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j)
      ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.aux_sym_7594 τ (aux_decl_105 b.le τ) rfl (m • a) (m • a) (h (aux_decl_105 b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := complex_eq_of_ring_hom_lem_17 e γ.1
  let s : ringHomSubgroupDef (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.aux_eq_lem_11567 (σ := s) hσ
  have inj : Function.Injective (AuxNs3789.ringHomDef_94 A (i := algebraMap K aux_sym_7787) e rfl) :=
    injective_of_ring_hom_lem_10 (AuxNs4048.auxDef_3296 A) e rfl
  refine aux_eq_lem_9898 (A := AuxNs4048.auxDef_3296 A) (γ := γ) (mul_ne_zero m₀ (by
    decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P :=
    (aux_lem_20477 K (AuxNs4048.auxDef_3296 A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : auxDef_8156 K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.aux_sym_1139 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.aux_sym_1139 Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.aux_lem_190 t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o,
      ha', o', sub_zero,
      smul_zero])) (bal.norm_lt_of_ring_hom_prime_lem_2 t h_step_54887 nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ :=
          eq_of_ring_hom_alg_hom_lem_34 (A := AuxNs4048.auxDef_3296 A)
          (aux_lem_12413 aux_lem_20477) rfl (by
            positivity) z
        exact (act R).trans
          (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' :=
        a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans
        (((AuxNs5425.ringHomDef_94 (AuxNs4048.auxDef_3296 A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

private theorem aux_eq_zero_lem_950 {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ}
    (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (eq_zero_of_coprime_lem ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z,
        map_zero,
        neg_zero]

private theorem aux_eq_zero_lem_1785 {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q,
    3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ)
      (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by
      rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine aux_eq_zero_lem_950 (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine aux_eq_zero_lem_950 U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem aux_eq_lem_2255 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (aux_eq_zero_lem_1785 (div 3 three_ne_zero) k₀ S h j P o)

section Model
open Matrix Module

theorem AuxNs1056.of_ring_hom_prime_lem_7 {g p : ℕ} [Fact p.Prime] {ι : auxDef_6726 →+* PadicAlgCl p}
    {e : auxDef_6726 →+* ℂ} {c c' : ℂ}
    {y y' : auxDef_246 (Fin g) 9 → auxDef_6726} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a))
      (r : AuxNs1056 ι y) :
    AuxNs1056 ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := norm_ne_zero_of_ring_hom_prime_lem_3 ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : intermediateFieldDef_80} [NumberField K] [NumberField M] {A : AuxNs4790 K}
    {e : auxDef_6726 →+* ℂ} {ε : ℚ → auxDef_6726}
  {g p : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)} {π : auxDef_12653 (Fin g) →+ auxDef_4766 A}
    [Fact p.Prime] {ι : auxDef_6726 →+* PadicAlgCl p}

omit [NumberField K] in
theorem aux_iff_lem_261 (b : AuxNs4048.AuxNs872 A X π) (t : p ≠ 3)
    (all : (∀ γ : auxDef_8156 K, ringHomPrimeNormDef_2 ι 1 γ.1 → ∀ (j : ℕ) (P : auxDef_4766 A),
      3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : auxDef_8156 K, ringHomPrimeNormDef_2 ι 1 γ.1 → ∀ (N : ℕ) (P : auxDef_4766 A), ¬ p ∣ N →
        N • P = 0 → γ • P = P) :
    (∀ γ : auxDef_8156 K, ringHomPrimeNormDef_2 ι 1 γ.1 → ∀ (N : ℕ) (P : auxDef_4766 A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : auxDef_8156 K, ringHomPrimeNormDef_2 ι 1 γ.1 → ∀ P : auxDef_4766 A, 3 • P = 0 →
        γ • P = P) ∧ ∃ a₀, AuxNs234 ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (aux_lem_28653 t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ =>
      all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_lem ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.aux_sym_7594 τ (aux_decl_105 b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (aux_decl_105 b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.aux_sym_7835.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := ne_zero_of_finset_lem_26 γ.1 (S ∪ Finset.univ.image fun i => (β i : auxDef_6726))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : ringHomPrimeNormDef_2 ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using AuxNs3220.of_ring_hom_prime_lem_3 f k
  refine aux_eq_lem_2255 (fun n z => (aux_lem_20477 K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine aux_eq_lem_9898 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.aux_sym_1139 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.aux_sym_1139 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.aux_sym_7594 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.aux_decl_496 t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

variable {K : intermediateFieldDef_13} [NumberField K] {A : SchemeStruct7 K} {e : aux_sym_7787 →+* ℂ} {g k : ℕ}

theorem AuxNs4899.iff_of_exp_lem_2 (F : AuxNs4899 A e g) {Ω} {y : auxDef_246 (Fin g) 9 →
    aux_sym_7787} (k₀ : k ≠ 0)
    (cover : AuxNs769 F.exp.ker Ω k) (rep : AuxNs352 e y (aux_sym_1156 9 Ω)) (aux_sym_1762 : auxDef_10164 A)
      {w : auxDef_10727 K}
    (t : ¬ auxDef_4115 w 3) : auxDef_2373 A w ↔ ∀ E : aux_decl_879 w, AuxNs1056 E.e y ∧
      ∀ s : auxDef_1946 K, ringHomPrimeNormDef_6 E.e 1 s.1 →
      ∀ P : algHomDef_172 A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, aux_sym_6518, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := aux_sym_1762 e g F
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  obtain ⟨P, hP⟩ := s.complex_eq_lem_496
  let j : auxDef_5114 (Fin g) →+ AuxNs4048.ringHomAlgHomComplexDef_26 (AuxNs4048.auxDef_3296 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (matrixComplexDef_131 Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    AuxNs4048.number_field_eq_of_matrix_complex_lem (A := AuxNs4048.auxDef_3296 A) (j := j) ⟨F.dim_eq, s,
      ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact aux_iff_lem_1042.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (AuxNs4048.complex_eq_of_matrix_lem_21 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := aux_iff_lem_1042.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (AuxNs4048.complex_eq_of_matrix_lem_21 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, N₀, hj⟩ hε
  have point (c : auxDef_246 (Fin g) 9) :
    aux_sym_10426 (auxDef_8180 c) = auxDef_9866 c := by
      ext <;> simp [auxDef_9866, aux_sym_10426, auxDef_8180]
  have value (c) : κ * e (y c) = X.c * e (X.θ (auxDef_8180 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.aux_sym_5355.aux_sym_5344 (auxDef_8180 c) :)
  have c₀ : X.c ≠ 0 := (aux_ne_zero_lem_279 X.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have aux_sym_3308 (E : aux_decl_879 w) (m : ℕ) : auxDef_4115 w m ↔ E.p ∣ m :=
    (AuxNs6421.aux_iff_lem_1166 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : aux_decl_879 w) : E.p ≠ 3 := fun q => t ((aux_sym_3308 E 3).2 q.dvd)
  have key (E : aux_decl_879 w) := aux_iff_lem_261 (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.eq_of_ring_hom_prime_lem_8 (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (aux_iff_lem_902 (ne E)).2
    ((h E).1.of_ring_hom_prime_lem_7 aux_sym_6518 value)⟩ γ f m R fun d => o ((aux_sym_3308 E m).2 d)⟩
  obtain ⟨three, aux_sym_6859⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((aux_sym_3308 E m).1 d)
  exact ⟨((aux_iff_lem_902 (ne E)).1 aux_sym_6859).of_ring_hom_prime_lem_7 c₀ fun a => (value a).symm, three⟩

end AuxNs4304

end
