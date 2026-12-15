import Proofs.MatrixLinear.ArtinGaloisNs1208Iff178
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs1208
open MvPolynomial Function

variable {σ k K L A B : Type} [Field k] [Field K] [Field L] [CommRing A] [CommRing B] {u : σ → K} {i : σ} {x y : K}
abbrev complexAnalyticDef_58 (v : σ → A) : MvPolynomial σ ℤ →+* A := eval₂Hom (Int.castRingHom A) v
theorem artin_galois_eq_of_mvpoly_poly_lem_346 (f : A →+* B) (v : σ → A) (P : MvPolynomial σ ℤ) : f (complexAnalyticDef_58 v P) = complexAnalyticDef_58 (f ∘ v) P :=
  RingHom.congr_fun (ringHom_ext' (f := f.comp (complexAnalyticDef_58 v)) (RingHom.ext_int _ _) (by simp)) P
theorem artin_galois_eq_of_mvpoly_poly_lem_362 [Algebra k K] (v : σ → K) (P : MvPolynomial σ ℤ) : complexAnalyticDef_58 v P = aeval v (map (Int.castRingHom k) P) :=
  RingHom.congr_fun (ringHom_ext' (g := (aeval v : MvPolynomial σ k →ₐ[k] K).toRingHom.comp (map _)) (RingHom.ext_int _ _) (by simp)) P
theorem hom [Algebra k K] (h : AlgebraicIndependent k u) (v : σ → K) {P} (z : complexAnalyticDef_58 u P = 0) : complexAnalyticDef_58 v P = 0 := by
  rw [artin_galois_eq_of_mvpoly_poly_lem_362 (k := k), h.eq_zero_of_aeval_eq_zero _ ((artin_galois_eq_of_mvpoly_poly_lem_362 u P).symm.trans z), map_zero]
variable [DecidableEq σ]
variable (u i) in
def PolynomialRingsNs1928 : Subring (K × K) where
  carrier := {x | ∃ P Q, complexAnalyticDef_58 (update u i 0) Q ≠ 0 ∧ x.1 * complexAnalyticDef_58 u Q = complexAnalyticDef_58 u P ∧ x.2 * complexAnalyticDef_58 (update u i 0) Q = complexAnalyticDef_58 (update u i 0) P}
  mul_mem' := fun ⟨P, Q, a, b, c⟩ ⟨P', Q', a', b', c'⟩ => ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_mul, map_mul, ← b, ← b', Prod.fst_mul]; ring, by rw [map_mul, map_mul, ← c, ← c', Prod.snd_mul]; ring⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := fun ⟨P, Q, a, b, c⟩ ⟨P', Q', a', b', c'⟩ => ⟨P * Q' + P' * Q, Q * Q', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_add, map_mul, map_mul, map_mul, ← b, ← b', Prod.fst_add]; ring,
    by rw [map_add, map_mul, map_mul, map_mul, ← c, ← c', Prod.snd_add]; ring⟩
  zero_mem' := ⟨0, 1, by simp⟩
  neg_mem' := fun ⟨P, Q, a, b, c⟩ => ⟨-P, Q, a, by rw [map_neg, ← b, Prod.fst_neg]; ring, by rw [map_neg, ← c, Prod.snd_neg]; ring⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 [Algebra k K] (h : AlgebraicIndependent k u) {y'} (a : (x, y) ∈ PolynomialRingsNs1928 u i) (b : (x, y') ∈ PolynomialRingsNs1928 u i) : y = y' := by
  obtain ⟨P, Q, a, b, c⟩ := sub_mem a b
  exact sub_eq_zero.1 ((mul_eq_zero.1 (c.trans (hom h _ (by simpa using b.symm)))).resolve_right a)
theorem artin_galois_mem_lem_1220 {W : Subring ℚ} (r : W →+* K) (c : W) : (r c, r c) ∈ PolynomialRingsNs1928 u i := by
  have e : r c * (c.1.den : ℤ) = c.1.num := by
    rw [← map_intCast r, ← map_mul, ← map_intCast r]; exact congrArg r (Subtype.ext (by simp))
  refine ⟨(c.1.num :), ((c.1.den : ℤ) :), ?_, ?_, ?_⟩ <;> simp only [map_intCast, e]
  intro z
  obtain ⟨a, b, t⟩ := Int.isCoprime_iff_gcd_eq_one.2 (show c.1.num.gcd c.1.den = 1 from c.1.reduced)
  have := congrArg (Int.cast (R := K)) t
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, ← e, z] at this
  simp at this
theorem InjStruct4 (h : (x, y) ∈ PolynomialRingsNs1928 u i) : ∃ d : K, ∀ (W L : Type) [CommRing W] [Field L] (ι : W →+* K) (r : W →+* L) (u' : σ → W) (x' y' d' : W),
    Injective ι → ι ∘ u' = u → ι x' = x → ι y' = y → ι d' = d → (r x', r y') ∈ PolynomialRingsNs1928 (r ∘ u') i := by
  obtain ⟨P, Q, n, s, t⟩ := h
  refine ⟨(complexAnalyticDef_58 (update u i 0) Q)⁻¹, ?_⟩
  rintro W L _ _ ι r u x y d j rfl rfl rfl c
  have e : ∀ {B : Type} [CommRing B] (f : W →+* B) P, complexAnalyticDef_58 (update (f ∘ u) i 0) P = f (complexAnalyticDef_58 (update u i 0) P) := fun f P => by
    rw [artin_galois_eq_of_mvpoly_poly_lem_346, comp_update, map_zero]
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · rw [e]
    exact right_ne_zero_of_mul_eq_one (a := r d) (by rw [← map_mul, show d * complexAnalyticDef_58 (update u i 0) Q = 1 from
      j (by rw [map_mul, c, ← e, inv_mul_cancel₀ n, map_one]), map_one])
  · simp only [← artin_galois_eq_of_mvpoly_poly_lem_346, ← map_mul] at s ⊢
    rw [j s]
  · simp only [e, ← map_mul] at t ⊢
    rw [j t]
theorem artin_galois_mem_of_submodule_lem_8 [CharZero K] [CharZero L] (h : AlgebraicIndependent ℚ u) (M : Submodule ℚ L) (φ : L →ₗ[ℚ] K)
    (a : ∀ x ∈ M, ∃ y, (φ x, y) ∈ PolynomialRingsNs1928 u i) : ∃ T : L →ₗ[ℚ] K, ∀ x ∈ M, (φ x, T x) ∈ PolynomialRingsNs1928 u i := by
  choose t ht using fun x : M => a x x.2
  obtain ⟨T, e⟩ := (AddMonoidHom.mk' t fun x y => matrix_linear_eq_of_mvpoly_poly_lem_8 h (ht _) (by simpa using add_mem (ht x) (ht y))).toRatLinearMap.exists_extend
  exact ⟨T, fun x m => (show T x = t ⟨x, m⟩ from LinearMap.congr_fun e ⟨x, m⟩) ▸ ht ⟨x, m⟩⟩
theorem artin_galois_exists_of_prod_lem [Fintype σ] {p : ℕ} (p0 : 0 < p) {C : K →+ K} (lin : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : σ → Fin p, C (∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) (a : (x, y) ∈ PolynomialRingsNs1928 u i) : ∃ y, (C x, y) ∈ PolynomialRingsNs1928 u i := by
  have c : ∀ P, C (complexAnalyticDef_58 u P) ∈ (complexAnalyticDef_58 u).range := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add P Q a b => rw [map_add, map_add]; exact add_mem a b
    | monomial α n =>
      rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, eq_intCast, ← zsmul_eq_mul, map_zsmul, show ∏ j, u j ^ α j =
        (∏ j, u j ^ (α j / p)) ^ p * ∏ j, u j ^ (⟨α j % p, Nat.mod_lt _ p0⟩ : Fin p).1 by
          simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod'], lin, mon]
      exact zsmul_mem (mul_mem (prod_mem fun j _ => pow_mem (RingHom.mem_range.2 ⟨X j, eval₂Hom_X' ..⟩) _) (by split_ifs <;> simp)) n
  obtain ⟨P, Q, a, b, -⟩ := a
  obtain ⟨R, e⟩ := c (P * Q ^ (p - 1))
  refine ⟨_, R, Q, a, ?_, div_mul_cancel₀ _ a⟩
  rw [e, map_mul, map_pow, ← b, mul_assoc, mul_pow_sub_one p0.ne', mul_comm, mul_comm x, lin]
theorem val_exists_of_mvpoly_poly_lem [CharZero K] [Finite σ] (h : AlgebraicIndependent ℚ u) (top : Subfield.closure (Set.range u) = ⊤) (A : ValuationSubring K)
    (s : A.valuation (u i) < 1) (g : ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → A.valuation (aeval (fun j => u j.1) P) = 1) :
    CoreArithmeticNs1252 A (u i) ∧ ∀ x ∈ A, ∃ y, (x, y) ∈ PolynomialRingsNs1928 u i ∧ (A.valuation x < 1 → y = 0) := by
  have m : ∀ j, u j ∈ A := fun j => (A.valuation_le_one_iff _).1 (if e : j = i then e ▸ s.le else by simpa using (g _ (X_ne_zero ⟨j, e⟩)).le)
  have u0 := h.ne_zero i
  have d : ∀ P : MvPolynomial σ ℤ, X i ∣ P - complexAnalyticDef_58 (update X i 0) P := fun P => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1
    (RingHom.congr_fun (ringHom_ext' (g := (Ideal.Quotient.mk _).comp (complexAnalyticDef_58 (update X i 0))) (RingHom.ext_int _ _) fun j => by
      by_cases e : j = i <;> simp [e]) P))
  have e : ∀ P, complexAnalyticDef_58 u (complexAnalyticDef_58 (update X i 0) P) = complexAnalyticDef_58 (update u i 0) P := fun P => by
    rw [artin_galois_eq_of_mvpoly_poly_lem_346, comp_update, map_zero]; congr 3; exact funext fun j => eval₂Hom_X' ..
  have a : ∀ P, complexAnalyticDef_58 (update u i 0) P ≠ 0 → A.valuation (complexAnalyticDef_58 u P) = 1 := fun P n => by
    obtain ⟨R, r⟩ := d P
    have t : aeval (fun j : {j // j ≠ i} => u j.1) (complexAnalyticDef_58 (fun j => if e : j = i then 0 else (X ⟨j, e⟩ : MvPolynomial _ ℚ)) P) =
        complexAnalyticDef_58 (update u i 0) P := (artin_galois_eq_of_mvpoly_poly_lem_346 (aeval (R := ℚ) _).toRingHom _ P).trans (by
      congr 2; exact funext fun j => by by_cases e : j = i <;> simp [e])
    have v := t ▸ g _ fun z => n (by rw [← t, z, map_zero])
    have w : complexAnalyticDef_58 u R ∈ A := (show _ = complexAnalyticDef_58 u R from artin_galois_eq_of_mvpoly_poly_lem_346 A.subtype (fun j => ⟨_, m j⟩) R) ▸ Subtype.prop _
    rw [eq_add_of_sub_eq r, map_add, e, map_mul, eval₂Hom_X', Valuation.map_add_eq_of_lt_right _ ((core_arithmetic_eq_of_matrix_lem_334 A s w).trans_eq v.symm), v]
  have f : ∀ y ∈ Subring.closure (Set.range u), y ≠ 0 → ∃ (n : ℕ) (P : _), y = u i ^ n * complexAnalyticDef_58 u P ∧ complexAnalyticDef_58 (update u i 0) P ≠ 0 := fun y c n => by
    obtain ⟨P, rfl⟩ : y ∈ (complexAnalyticDef_58 u).range := (Subring.closure_le (t := (complexAnalyticDef_58 u).range)).2 (Set.range_subset_iff.2 fun j => ⟨X j, eval₂Hom_X' ..⟩) c
    obtain ⟨l, R, r, rfl⟩ := WfDvdMonoid.max_power_factor (fun z => n (by rw [z, map_zero]) : P ≠ 0) (X_prime (i := i)).irreducible
    refine ⟨l, R, by simp, fun z => r ?_⟩
    simpa only [map_injective _ (Int.castRingHom ℚ).injective_int ((h.eq_zero_of_aeval_eq_zero _ ((artin_galois_eq_of_mvpoly_poly_lem_362 u _).symm.trans
      ((e R).trans z))).trans (map_zero _).symm), sub_zero] using d R
  have k : ∀ x : K, x ≠ 0 → ∃ (n : ℤ) (y : K), A.valuation (x / u i ^ n) = 1 ∧ (x / u i ^ n, y) ∈ PolynomialRingsNs1928 u i := fun x n => by
    obtain ⟨y, c, z, c', rfl⟩ := Subfield.mem_closure_iff.1 (top.ge (Subfield.mem_top x))
    obtain ⟨l, P, rfl, b⟩ := f y c (div_ne_zero_iff.1 n).1
    obtain ⟨l', Q, rfl, b'⟩ := f z c' (div_ne_zero_iff.1 n).2
    have q := right_ne_zero_of_mul (div_ne_zero_iff.1 n).2
    refine ⟨l - l', complexAnalyticDef_58 (update u i 0) P / complexAnalyticDef_58 (update u i 0) Q, ?_⟩
    rw [show u i ^ l * complexAnalyticDef_58 u P / (u i ^ l' * complexAnalyticDef_58 u Q) / u i ^ (l - l' : ℤ) = complexAnalyticDef_58 u P / complexAnalyticDef_58 u Q by rw [zpow_sub₀ u0]; simp only [zpow_natCast]; field_simp]
    exact ⟨by rw [map_div₀, a P b, a Q b', div_one], P, Q, b', div_mul_cancel₀ _ q, div_mul_cancel₀ _ b'⟩
  refine ⟨⟨u0, s, fun x n => (k x n).imp fun _ ⟨_, a, _⟩ => ⟨(A.valuation_le_one_iff _).1 a.le, (A.valuation_le_one_iff _).1
    (by rw [map_inv₀, a, inv_one])⟩⟩, fun x c => ?_⟩
  obtain rfl | n := eq_or_ne x 0
  · exact ⟨0, zero_mem _, fun _ => rfl⟩
  obtain ⟨(_ | l) | l, y, a, b⟩ := k x n
  · exact ⟨y, by simpa using b, fun z => absurd (by simpa using a) z.ne⟩
  · exact ⟨0, by simpa [u0, ← zpow_natCast (u i), zpow_ne_zero] using mul_mem b (pow_mem (show (u i, 0) ∈ PolynomialRingsNs1928 u i from ⟨X i, 1, by simp⟩) (l + 1)), fun _ => rfl⟩
  · refine absurd a (ne_of_lt ?_)
    rw [zpow_negSucc, div_inv_eq_mul, pow_succ, ← mul_assoc, mul_comm]
    exact core_arithmetic_eq_of_matrix_lem_334 A s (mul_mem c (pow_mem (m i) l))
theorem deriv_sum_eq_of_coeff_lem [CharZero K] [CharZero L] [Algebra K L] (top : Subfield.closure (Set.range u) = ⊤) (D : Derivation ℚ L L)
    (h : ∀ j, D (algebraMap K L (u j)) = if i = j then 1 else 0) : ∃ D' : Derivation ℚ K K, ∀ j, D' (u j) = if i = j then 1 else 0 := by
  have inj := (algebraMap K L).injective
  choose d hd using fun x : K => show D (algebraMap K L x) ∈ (algebraMap K L).range by
    refine Subfield.closure_induction (p := fun x _ => D (algebraMap K L x) ∈ (algebraMap K L).range) ?_ (by simp) (fun a b _ _ s t => ?_)
      (fun a _ s => ?_) (fun a _ s => ?_) (fun a b _ _ s t => ?_) (top.ge (Subfield.mem_top x))
    · rintro _ ⟨j, rfl⟩
      rw [h]; split_ifs <;> simp
    · rw [map_add, map_add]; exact add_mem s t
    · rw [map_neg, map_neg]; exact neg_mem s
    · rw [map_inv₀, Derivation.leibniz_inv]; exact mul_mem ⟨-a⁻¹ ^ 2, by simp⟩ s
    · rw [map_mul, Derivation.leibniz]; exact add_mem (mul_mem ⟨a, rfl⟩ t) (mul_mem ⟨b, rfl⟩ s)
  exact ⟨.mk' (AddMonoidHom.mk' d fun a b => inj (by simp [hd])).toRatLinearMap fun a b => inj (by simp [hd]), fun j => inj (by simp [hd, h])⟩
omit [DecidableEq σ] in
theorem ArtinGaloisStruct12 [CharZero L] (u : σ → L) (h : FiniteDimensional (IntermediateField.adjoin ℚ (Set.range u)) L) : ∃ (K : Type) (_ : Field K)
    (_ : CharZero K) (_ : Algebra K L) (v : σ → K), FiniteDimensional K L ∧ algebraMap K L ∘ v = u ∧ Subfield.closure (Set.range v) = ⊤ := by
  refine ⟨IntermediateField.adjoin ℚ (Set.range u), inferInstance, inferInstance, inferInstance,
    fun j => ⟨u j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩, h, rfl, eq_top_iff.2 fun ⟨x, m⟩ _ => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem x m => exact m.elim fun j e => Subfield.subset_closure ⟨j, Subtype.ext e⟩
  | algebraMap c => exact SubfieldClass.ratCast_mem _ c
  | add _ _ _ _ a b => exact add_mem (a trivial) (b trivial)
  | inv _ _ a => exact inv_mem (a trivial)
  | mul _ _ _ _ a b => exact mul_mem (a trivial) (b trivial)
omit [DecidableEq σ] in
theorem submodule_mem_lem_284 [Algebra k L] (N : AddSubgroup L) (sc : ∀ (c : k), ∀ x ∈ N, c • x ∈ N) {t t' : Set L} {a b : L}
    (h : ∀ γ ∈ t, ∀ x ∈ N, a * γ * x ∈ N) (h' : ∀ x ∈ t', b * x ∈ N) (j : ℕ) :
    ∀ x ∈ Submodule.span k t ^ j * Submodule.span k t', a ^ j * b * x ∈ N := by
  have s : ∀ {t : Set L} {b : L}, (∀ x ∈ t, b * x ∈ N) → ∀ x ∈ Submodule.span k t, b * x ∈ N := fun h x m =>
    Submodule.span_induction h (by simp) (fun _ _ _ _ a b => mul_add (R := L) .. ▸ add_mem a b)
      (fun c _ _ a => (mul_smul_comm c (α := k) (β := L) ..).symm ▸ sc c _ a) m
  induction j with
  | zero => simpa using s h'
  | succ j ih =>
    intro x m
    rw [pow_succ', mul_assoc] at m
    refine Submodule.mul_induction_on m (fun γ u y v => ?_) fun _ _ a b => mul_add (R := L) .. ▸ add_mem a b
    convert s (b := a * (a ^ j * b * y)) (fun γ u => by convert h γ u _ (ih y v) using 1; ring) γ u using 1
    ring
omit [DecidableEq σ] in
theorem artin_galois_exists_of_submodule_lem [Algebra k L] [Algebra K L] (E : Subring (K × K)) (sc : ∀ c : k, ∃ q : K, (q, q) ∈ E ∧ ∀ x : L, c • x = q • x) {t t' m : Set L}
    {a b : L} (h : ∀ x ∈ m, (∃ y, (Algebra.trace K L x, y) ∈ E) ∧ ∀ γ ∈ t, a * γ * x ∈ Submodule.span (E.map (RingHom.fst _ _)) m)
    (h' : ∀ x ∈ t', b * x ∈ Submodule.span (E.map (RingHom.fst _ _)) m) (j : ℕ) {x : L}
    (u : x ∈ Submodule.span k t ^ j * Submodule.span k t') : ∃ y, (Algebra.trace K L (a ^ j * b * x), y) ∈ E := by
  generalize Algebra.trace K L = τ at h
  generalize hA : E.map (RingHom.fst K K) = A at h h'
  have polynomial_rings_le_lem_1280 : ∀ x, x ∈ A ↔ ∃ y, (x, y) ∈ E := fun x => by simp [← hA]
  simp only [← polynomial_rings_le_lem_1280] at h ⊢
  have linear_recurrence_eq_lem_486 : ∀ x ∈ Submodule.span A m, τ x ∈ A := fun x a => by
    induction a using Submodule.span_induction with
    | mem x a => exact (h x a).1
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | smul c x _ a => rw [Subring.smul_def, map_smul]; exact mul_mem c.2 a
  refine linear_recurrence_eq_lem_486 _ (submodule_mem_lem_284 (Submodule.span A m).toAddSubgroup (fun c x a => ?_) (fun γ b x (a : x ∈ Submodule.span A m) => ?_) h' j x u)
  · obtain ⟨q, e, b⟩ := sc c
    rw [b]
    exact Submodule.smul_mem _ (⟨q, (polynomial_rings_le_lem_1280 q).2 ⟨q, e⟩⟩ : A) a
  · induction a using Submodule.span_induction with
    | mem x a => exact (h x a).2 γ b
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | smul c x _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a
omit [DecidableEq σ] in
theorem separable_finite_lem [CharZero K] [Finite σ] (top : Subfield.closure (Set.range u) = ⊤) : (⊤ : IntermediateField ℚ K).FG ∧
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range u)) K ∧ Algebra.IsSeparable (IntermediateField.adjoin ℚ (Set.range u)) K := by
  have submoduleDef_184 : IntermediateField.adjoin ℚ (Set.range u) = ⊤ := eq_top_iff.2 fun x _ => (Subfield.closure_le (t := (IntermediateField.adjoin ℚ
    (Set.range u)).toSubfield)).2 (IntermediateField.subset_adjoin _ _) (top.ge (Subfield.mem_top x))
  have : FiniteDimensional (IntermediateField.adjoin ℚ (Set.range u)) K := .of_surjective (Algebra.linearMap _ K) fun x => ⟨⟨x, submoduleDef_184.ge trivial⟩, rfl⟩
  exact ⟨submoduleDef_184 ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range u), this, inferInstance⟩
theorem pre [CharZero K] [CharZero L] [Finite σ] [Algebra K L] [FiniteDimensional K L] (ind : AlgebraicIndependent ℚ u)
    (top : Subfield.closure (Set.range u) = ⊤) (O : ValuationSubring L) (q : ∀ c : ℚ, (c : L) ∈ O) (matrix_linear_le_lem_2338 : O.valuation (algebraMap K L (u i)) < 1)
    (ga : ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → O.valuation (aeval (fun j => algebraMap K L (u j.1)) P) = 1) {G M : Submodule ℚ L}
    {H : ℕ → Submodule ℚ L} (I : Finset ℕ) (fg : G.FG) (sum_exists_lem_330 : ∀ r, (H r).FG) (polynomial_rings_iff_lem_218 : M.FG) {s : ℕ} (s0 : 0 < s) {J g w : L} (polynomial_rings_lt_lem_158 : w ≠ 0)
    (hy : (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
      O.valuation (η * J * algebraMap K L (u i)) ^ s < O.valuation w ^ r)) (artinGaloisDef_1108 : g ∈ M)
    (schemes_curves_prop_lem_1272 : O.valuation w ≤ O.valuation (g * J * algebraMap K L (u i)) ^ s) : ∃ (A : ValuationSubring K) (h : L) (n : ℕ) (m : Finset L) (κ : K)
      (T : L →ₗ[ℚ] K), (∀ a ∈ A, ∃ b, (a, b) ∈ PolynomialRingsNs1928 u i) ∧ J ≠ 0 ∧ (κ, 0) ∈ PolynomialRingsNs1928 u i ∧
      (∀ x ∈ M, (κ * Algebra.trace K L (h * J * x), T x) ∈ PolynomialRingsNs1928 u i) ∧ M ⊓ LinearMap.ker T < M ∧
      (∀ x ∈ m, Algebra.trace K L x ∈ A ∧ ∀ γ ∈ G, h ^ s * γ * x ∈ Submodule.span A (m : Set L)) ∧
      ∀ r ∈ I, ∀ x ∈ G ^ n * H r, h ^ (s * n + r) * x * J ∈ Submodule.span A (m : Set L) := by
  obtain ⟨un, ev⟩ := val_exists_of_mvpoly_poly_lem ind top (O.comap (algebraMap K L)) ((val_iff_lem_178 ..).2 matrix_linear_le_lem_2338) fun P n => by
    have e : O.valuation (algebraMap K L _) = 1 := (congrArg O.valuation (comp_aeval_apply (fun j : {j // j ≠ i} => u j.1)
      (algebraMap K L).toRatAlgHom P)).trans (ga P n)
    exact (((O.comap (algebraMap K L)).valuation_le_one_iff _).2 ((O.valuation_le_one_iff _).1 e.le)).eq_of_not_lt fun z =>
      e.not_lt ((val_iff_lem_178 ..).1 z)
  obtain ⟨h, n, N, ⟨m, rfl⟩, mvpoly_poly_eq_lem_1152, n1, polynomial_rings_not_lem_24⟩ := matrix_linear_prop_of_matrix_lem O q un I fg sum_exists_lem_330 s0 polynomial_rings_lt_lem_158 hy schemes_curves_prop_lem_1272
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : L →ₗ[ℚ] K, ∀ x, Λ x = Algebra.trace K L (h * J * x) :=
    ⟨((Algebra.trace K L).toAddMonoidHom.comp (AddMonoidHom.mulLeft _)).toRatLinearMap, fun _ => rfl⟩
  obtain ⟨_, ⟨g₁, m₁, rfl⟩, IsMatrixLinearLePred76⟩ := val_exists_of_submodule_lem (O.comap (algebraMap K L)) (fun c : ℚ => show algebraMap K L (c : K) ∈ O from
    (map_ratCast (algebraMap K L) c).symm ▸ q c) (polynomial_rings_iff_lem_218.map Λ)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := (not_le.1 (mt (ValuationSubring.valuation_le_one_iff ..).1 mvpoly_poly_eq_lem_1152)).trans_le (IsMatrixLinearLePred76 _ ⟨g, artinGaloisDef_1108, by rw [hΛ, mul_right_comm]⟩)
  have matrix_linear_le_lem_2338 : (O.comap (algebraMap K L)).valuation (Λ g₁)⁻¹ < 1 := (map_inv₀ ..).trans_lt (inv_lt_one_of_one_lt₀ matrix_linear_mem_of_mvpoly_poly_lem_134)
  obtain ⟨_, h_step_hyp_62068, z0⟩ := ev _ ((ValuationSubring.valuation_le_one_iff ..).1 matrix_linear_le_lem_2338.le)
  obtain rfl := z0 matrix_linear_le_lem_2338
  have matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : ∀ a ∈ O.comap (algebraMap K L), ∃ b, (a, b) ∈ PolynomialRingsNs1928 u i := fun a h => (ev a h).imp fun _ => And.left
  obtain ⟨T, hT⟩ := artin_galois_mem_of_submodule_lem_8 ind M (LinearMap.mulLeft ℚ (Λ g₁)⁻¹ ∘ₗ Λ) fun x m => matrix_linear_ne_zero_of_mvpoly_poly_lem_16 _ ((ValuationSubring.valuation_le_one_iff ..).1
    ((map_mul ..).trans_le (by rw [map_inv₀]; exact inv_mul_le_one_of_le₀ (IsMatrixLinearLePred76 _ ⟨x, m, rfl⟩) zero_le)))
  refine ⟨_, h, n, m, _, T, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, fun e => mvpoly_poly_eq_lem_1152 (by rw [e, mul_zero, map_zero]; exact zero_mem _), h_step_hyp_62068, fun x a => hΛ x ▸ hT x a,
    inf_lt_left.2 fun l => zero_ne_one ((l m₁).symm.trans (matrix_linear_eq_of_mvpoly_poly_lem_8 ind (hT _ m₁) ?_)), fun x a => n1 x (Submodule.subset_span a), polynomial_rings_not_lem_24⟩
  rw [show (LinearMap.mulLeft ℚ (Λ g₁)⁻¹ ∘ₗ Λ) g₁ = 1 from inv_mul_cancel₀ fun e => by simp [e] at matrix_linear_mem_of_mvpoly_poly_lem_134]
  exact one_mem _

end MatrixLinearNs2160.MatrixLinearNs718.ArtinGaloisNs1208
