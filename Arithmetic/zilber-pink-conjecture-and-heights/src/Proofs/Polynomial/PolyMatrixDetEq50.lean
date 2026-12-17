import Proofs.IntermediateField.IntermediateFieldPolyMatrixMem5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs5604 AuxNs34 Eqv aux_sym_3395 aux_sym_10647 aux_sym_3308)
variable {D : AuxStruct54} {C : D.AuxNs171} {p n : ℕ}
theorem aux_eq_lem_12289 (α β : aux_sym_5046 n ℚ) : AuxNs6498.aux_decl_38 (α * β) = AuxNs6498.aux_decl_38 α * AuxNs6498.aux_decl_38 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_eq_lem_8533 : AuxNs6498.aux_decl_38 (1 : aux_sym_5046 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem aux_eq_lem_9471 (k : ℕ) (α : aux_sym_5046 n ℚ) : aux_sym_4055 p ((k : ℚ) • α) = (k : aux_sym_1633 p) • aux_sym_4055 p α := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact map_nsmul (aux_sym_7115 p).mapMatrix k α
theorem aux_iff_lem_186 {a : aux_sym_5046 n (aux_sym_1633 p)} : normDef_41 1 a 0 ↔ ∀ q, aux_sym_2031 q 1 a := by simp [aux_sym_2605]
theorem aux_eq_lem_7687 (t : aux_sym_3583 D.n ℚ) : ad D.L (aux_sym_1633 p) (aux_sym_10311 p t) = aux_sym_4055 p (ad D.L ℚ t) := Matrix.ext fun i j => funext fun q => by
  simp [ad, aux_sym_10311, aux_sym_4055, Matrix.sum_apply]
theorem aux_eq_lem_14660 {t : aux_sym_3583 D.n ℚ} {θ : aux_sym_5046 D.n ℚ} (h : θ ∈ Algebra.adjoin ℚ {ad D.L ℚ t}) {g : aux_sym_5046 D.n (aux_sym_1633 p)} (a : Lie.AuxNs120 D.L g)
    (f : g *ᵥ aux_sym_10311 p t = aux_sym_10311 p t) : g * aux_sym_4055 p θ = aux_sym_4055 p θ * g := by
  induction h using Algebra.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.1 hz, ← aux_eq_lem_7687, a.2, f]
  | algebraMap r =>
    rw [show aux_sym_4055 p (algebraMap ℚ (aux_sym_5046 D.n ℚ) r) = scalar _ (aux_sym_7115 p r) from diagonal_map (map_zero (aux_sym_7115 p))]
    exact (scalar_commute _ (fun _ => Commute.all _ _) g).symm
  | add x y _ _ hx hy => rw [show aux_sym_4055 p (x + y) = aux_sym_4055 p x + aux_sym_4055 p y from map_add (aux_sym_7115 p).mapMatrix x y, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [aux_eq_lem_7517, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]
theorem aux_lem_19745 {U : aux_sym_5898 D.n} {θ : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} (hy : y ∈ aux_sym_4713 U) (h : ∀ a ∈ U, θ *ᵥ a = a) : AuxNs6498.aux_sym_79 θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem aux_lem_15332 {a b : aux_sym_3583 D.n ℚ} (h : ad D.L ℚ a *ᵥ b = 0) : ad D.L ℚ b *ᵥ a = 0 := funext fun k => by
  have := congrFun h k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.zero_apply] at this ⊢
  rw [Finset.sum_comm, ← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [D.L.alt i j k]; push_cast; ring
theorem eq_of_prime_lem_4 (hp : p.Prime) (h3 : 3 < p) {u : ℕ → aux_sym_5046 n ℤ} {γ : aux_sym_5046 n (aux_sym_1633 p)} (hu : AuxNs6770 u γ) {t : aux_sym_3583 n ℤ}
    (h : ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ t - t) i) : γ *ᵥ aux_sym_10311 p (aux_sym_7755 t) = aux_sym_10311 p (aux_sym_7755 t) := by
  let Z : aux_sym_5046 n ℤ := .of fun i _ => t i
  have : γ * aux_sym_4055 p (aux_sym_3395 Z) = aux_sym_4055 p (aux_sym_3395 Z) := eq_of_prime_lem_114 hp h3 fun M l => aux_sym_2605.2 fun q => by
    refine ((aux_sym_2605.1 (hu M l.1 l.2.2) q).aux_sym_828 (aux_lem_8454 (norm_nonneg _)) (norm_nonneg _) (aux_lem_23385 _) (aux_lem_23385 Z)).symm.trans ?_
    choose k hk using fun i => h M i l.1
    refine aux_eq_lem_7517 _ _ ▸ aux_eq_lem_7136 _ _ ▸ aux_sym_2605.1 (of_prime_lem_86 hp ⟨0, .of fun i _ => k i, Matrix.ext fun i j => ?_⟩) q
    simpa [aux_sym_3395, Z, Matrix.mul_apply, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (hk i)
  exact funext fun i => congrFun (congrFun this i) i
theorem aux_eq_lem_8362 {α : aux_sym_5046 n ℚ} {A : aux_sym_5046 n ℤ} {d : ℕ} (hd : d.Coprime p) (h0 : 0 < d) (a : aux_sym_3395 A = (d : ℚ) • α)
    (h : ∀ q : auxDef_9580 p, aux_sym_2031 q 1 (aux_sym_4055 p α)) : ∃ B, aux_sym_3395 B = α := by
  refine ⟨.of fun i j => (α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one
    (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl e => of_norm_lem_18 (h ⟨⟨l, hl⟩, fun e' => ?_⟩ i j) e)⟩
  have h2 : α i j = Rat.divInt (A i j) d := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
    exact (congrFun (congrFun a i) j).symm
  exact hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hd (e.trans (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))) (dvd_of_eq e'))
theorem aux_sym_7850 (k : ℕ) (A : aux_sym_5046 n ℤ) : aux_sym_3395 ((k : ℤ) • A) = (k : ℚ) • aux_sym_3395 A := Matrix.ext fun i j => by
  simp only [aux_sym_3395, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem aux_sym_10647.aux_lem_11440 {N N' : ℕ} {α β : aux_sym_5046 n ℚ} (h : aux_sym_10647 N α) (h' : aux_sym_10647 N' β) : aux_sym_10647 (N * N') (α * β) := by
  obtain ⟨a0, a1, A, B, a, b⟩ := h
  obtain ⟨aux_sym_3389, aux_sym_8407, A', B', a', b'⟩ := h'
  exact ⟨Nat.mul_pos a0 aux_sym_3389, det_mul α β ▸ mul_ne_zero a1 aux_sym_8407, A * A', B' * B,
    by rw [aux_eq_lem_7136, a, a', smul_mul_smul_comm, Nat.cast_mul],
    by rw [aux_eq_lem_7136, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩
theorem aux_sym_10647.aux_decl_130 {N : ℕ} {α β : aux_sym_5046 n ℚ} (h : aux_sym_10647 N α) (e : β * α = 1) : aux_sym_10647 N β := by
  obtain ⟨a0, -, A, B, a, b⟩ := h
  exact ⟨a0, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e, det_one]; exact one_ne_zero), B, A,
    by rw [b, inv_eq_left_inv e], by rw [a, inv_eq_right_inv e]⟩
theorem AuxNs3969.pow {N : ℕ} {η : aux_sym_5046 n (aux_sym_1633 p)} (h : AuxNs3969 N η) (m : ℕ) : AuxNs3969 (N ^ m) (η ^ m) :=
  ⟨pow_pos h.1 m, h.2.1.pow m, aux_iff_lem_186.2 fun q => by rw [Nat.cast_pow, ← smul_pow]; exact (aux_iff_lem_186.1 h.2.2.1 q).pow m,
    aux_iff_lem_186.2 fun q => by rw [Nat.cast_pow, ← inv_pow', ← smul_pow]; exact (aux_iff_lem_186.1 h.2.2.2 q).pow m⟩
theorem aux_lem_12350 {d N : ℕ} {δ : aux_sym_5046 D.n ℚ} (h : AuxNs6498.aux_sym_10430 D D d δ) (h' : aux_sym_10647 N δ) : AuxNs6498.aux_sym_10430 D D N δ := by
  obtain ⟨-, a, β, b, e, e', -⟩ := h
  obtain ⟨h0, -, A, B, hA, hB⟩ := h'
  rw [inv_eq_left_inv e] at hB
  exact ⟨h0, a, β, b, e, e', fun i j => ⟨(congrArg Rat.den (congrFun (congrFun hA i) j)).symm.trans (Rat.den_intCast _),
    (congrArg Rat.den (congrFun (congrFun hB j) i)).symm.trans (Rat.den_intCast _)⟩⟩
section
variable {a a' η : aux_sym_5046 n (aux_sym_1633 p)} {δ : aux_sym_5046 n ℚ} {d N : ℕ} (e : a * a' = 1) (ha : ∀ q, aux_sym_2031 q 1 a ∧ aux_sym_2031 q 1 a') (hd : d.Coprime p)
  (aux_sym_9054 : aux_sym_10647 d δ) (h : aux_sym_4055 p δ * a = a * η)
include e h in
theorem aux_eq_lem_5981 : aux_sym_4055 p δ = aux_sym_4629 e (mul_eq_one_comm.1 e) η := by
  rw [show aux_sym_4629 e _ η = a * η * a' from rfl, ← h, Matrix.mul_assoc, e, Matrix.mul_one]
include e ha hd aux_sym_9054 h
theorem aux_lem_29958 (hη : AuxNs3969 N η) : aux_sym_10647 N δ := by
  obtain ⟨h0, h1, A, B, hA, hB⟩ := aux_sym_9054
  have k : ∀ {α : aux_sym_5046 n ℚ} {A z}, aux_sym_3395 A = (d : ℚ) • α → aux_sym_4055 p α = a * z * a' → normDef_41 1 ((N : aux_sym_1633 p) • z) 0 →
      ∃ B, aux_sym_3395 B = (N : ℚ) • α := fun hA e' c => aux_eq_lem_8362 hd h0 (by rw [aux_sym_7850, hA, smul_comm]) fun q => by
    rw [aux_eq_lem_9471, e', ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact ((ha q).1.aux_lem_3202 (aux_iff_lem_186.1 c q)).aux_lem_3202 (ha q).2
  obtain ⟨A', hA'⟩ := k hA (aux_eq_lem_5981 e h) hη.2.2.1
  obtain ⟨B', hB'⟩ := k hB (eq_of_det_lem_11 h1 (by
    rw [aux_eq_lem_5981 e h]
    exact (map_mul (aux_sym_4629 e _) η η⁻¹).symm.trans (by
      rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hη.2.1), map_one]))) hη.2.2.2
  exact ⟨hη.1, h1, A', B', hA', hB'⟩
theorem aux_lem_4247 (hη : AuxNs2410 N η) : IsIntegral ℤ ((N : ℚ) • δ) := by
  obtain ⟨h0, -, A, -, hA, -⟩ := aux_sym_9054
  obtain ⟨-, d', h1, h2⟩ := hη
  let f : aux_sym_5046 n ℤ →ₗ[ℤ] aux_sym_5046 n ℚ := ((DistribSMul.toAddMonoidHom _ (d' : ℚ)⁻¹).comp
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom).toIntLinearMap
  refine isIntegral_of_submodule_noetherian (Algebra.adjoin ℤ {(N : ℚ) • δ}) (isNoetherian_of_le (t := LinearMap.range f) ?_) _
    (Algebra.self_mem_adjoin_singleton _ _)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro z hz
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hz
  obtain ⟨B, hB⟩ := aux_eq_lem_8362 (α := (d' : ℚ) • ((N : ℚ) • δ) ^ k) (A := (d' : ℤ) • ((N : ℤ) • A) ^ k) (hd.pow_left k) (pow_pos h0 k)
    (by rw [aux_sym_7850, aux_eq_lem_5619, aux_sym_7850, hA, smul_comm (N : ℚ), smul_pow, smul_comm, Nat.cast_pow]) fun q => by
      rw [aux_eq_lem_9471, aux_eq_lem_15127, aux_eq_lem_9471, aux_eq_lem_5981 e h, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_pow, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul (aux_sym_1633 p), ← Nat.cast_smul_eq_nsmul (aux_sym_1633 p)]
      exact ((ha q).1.aux_lem_3202 (aux_iff_lem_186.1 (h2 k) q)).aux_lem_3202 (ha q).2
  exact ⟨B, show (d' : ℚ)⁻¹ • aux_sym_3395 B = _ by rw [hB, inv_smul_smul₀ (Nat.cast_ne_zero.2 h1.ne')]⟩
omit ha hd aux_sym_9054 in
theorem poly_le_lem_27 (q : auxDef_9580 p) : (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree ≤ (minpoly ℚ δ).natDegree := by
  let φ : aux_sym_5046 n ℚ →+* aux_sym_5046 n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : auxDef_9580 p => ℚ_[q.1.1]) q).mapMatrix.comp
    ((aux_sym_4629 (mul_eq_one_comm.1 e) e).comp (aux_sym_7115 p).mapMatrix)
  have h1 : φ.toRatAlgHom δ = η.map (· q) := congrArg (·.map (· q)) (show a' * aux_sym_4055 p δ * a = η by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, mul_eq_one_comm.1 e, Matrix.one_mul])
  have m := minpoly.monic (Matrix.isIntegral δ)
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (m.map (algebraMap ℚ _)).ne_zero).trans Polynomial.natDegree_map_le
  rw [Polynomial.aeval_map_algebraMap, ← h1, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end
theorem AuxNs2410.pow {N : ℕ} {η : aux_sym_5046 n (aux_sym_1633 p)} (h : AuxNs2410 N η) (m : ℕ) : AuxNs2410 (N ^ m) (η ^ m) :=
  let ⟨a, d, b, c⟩ := h
  ⟨pow_pos a m, d, b, fun k => by rw [Nat.cast_pow, ← smul_pow, ← pow_mul]; exact c _⟩
variable [Fact p.Prime] {e : aux_sym_6649 D C p}
theorem aux_sym_22.aux_sym_288 {P : aux_sym_3628 e} {y a E} (h : aux_sym_22 P ⟨y, a, E⟩) (E' : AuxStruct153 e) : aux_sym_22 P ⟨y, a, E'⟩ := by
  obtain ⟨P', Q', a1, ⟨d, c, α, hk, e1, e2, -⟩, a2⟩ := h
  obtain ⟨-, -, β, -, aux_sym_7858, -⟩ := id hk
  exact ⟨P', ⟨Q'.y, Q'.a, E' * AuxNs6498.aux_decl_38 β⟩, a1, ⟨d, c, α, hk, e1, e2, by rw [Matrix.mul_assoc, ← aux_eq_lem_12289, aux_sym_7858, aux_eq_lem_8533, Matrix.mul_one]⟩, a2⟩
theorem aux_lem_15327 {Z : aux_sym_3628 e} {η j} {𝔱 : aux_sym_5898 D.n} (h : Eq (Z.aux_decl_212 η) (Z.aux_sym_53 j)) (z : Z.a * Z.a⁻¹ = 1) (ta : aux_sym_9778 Z.a 𝔱 η) :
    ∃ β, AuxNs742 D 𝔱 β ∧ aux_sym_4055 p β * Z.a = Z.a * η := by
  obtain ⟨d, -, α, ⟨-, -, β, b, e1, -⟩, -, e2, -⟩ := h
  have aux_sym_7858 : aux_sym_4055 p β * Z.a = Z.a * η := (congrArg (aux_sym_4055 p β * ·) e2).trans (by
    rw [← Matrix.mul_assoc, ← aux_eq_lem_7517, e1, aux_eq_lem_7028, Matrix.one_mul]; rfl)
  refine ⟨β, ⟨b, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e1, det_one]; exact one_ne_zero), fun x hx => aux_injective_lem_263 (p := p) ?_⟩, aux_sym_7858⟩
  have := ta x hx
  rwa [← aux_sym_7858, mulVec_mulVec, Matrix.mul_assoc, z, Matrix.mul_one, aux_eq_lem_14197] at this
omit [Fact p.Prime] in
theorem aux_lem_26796 {e : Loc p} {Λ ϱ} (h : e.AuxNs104 Λ ϱ) : e.AuxNs104 ⊤ ϱ :=
  ⟨aux_lem_22657 le_top le_rfl h.1, h.2.1, fun τ a => ⟨aux_lem_22657 le_top le_rfl (h.2.2 τ a).1, (h.2.2 τ a).2⟩⟩

def Le (Z a : ℝ) (i : ℕ) : Prop := 2 ≤ Z ∧ 0 ≤ a ∧ a ≤ Z ^ i
section
variable {Z a b : ℝ} {i j : ℕ}
theorem Le.mul (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b) (i + j) :=
  ⟨h.1, mul_nonneg h.2.1 h'.2.1, pow_add Z i j ▸ mul_le_mul h.2.2 h'.2.2 h'.2.1 (h.2.1.trans h.2.2)⟩
theorem Le.pow (h : Le Z a i) (k : ℕ) : Le Z (a ^ k) (i * k) :=
  ⟨h.1, pow_nonneg h.2.1 k, pow_mul Z i k ▸ pow_le_pow_left₀ h.2.1 h.2.2 k⟩
theorem Le.up (h : Le Z a i) (e : i ≤ j) : a ≤ Z ^ j := h.2.2.trans (pow_le_pow_right₀ (by linarith [h.1]) e)
theorem Le.add (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b) (i + j + 1) := ⟨h.1, add_nonneg h.2.1 h'.2.1, by
  have := h.up (Nat.le_add_right i j)
  have := h'.up (Nat.le_add_left j i)
  rw [pow_succ]
  nlinarith [h.1, h.2.1]⟩
theorem Le.aux_decl_157 (h : Le Z a i) (h0 : 0 ≤ b) (e : b ≤ a) : Le Z b i := ⟨h.1, h0, e.trans h.2.2⟩
theorem Le.c (h : 2 ≤ Z) (c : ℕ) : Le Z c c := ⟨h, c.cast_nonneg, (by exact_mod_cast Nat.lt_two_pow_self.le : (c : ℝ) ≤ 2 ^ c).trans
  (pow_le_pow_left₀ two_pos.le h c)⟩
theorem Le.aux_sym_6 {a b : ℕ} (h : Le Z a i) (e : b ≤ a) : Le Z b i := h.aux_decl_157 b.cast_nonneg (Nat.cast_le.2 e)
theorem Le.aux_sym_225 {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b : ℕ) (i + j) := Nat.cast_mul (α := ℝ) a b ▸ h.mul h'
theorem Le.aux_sym_2268 {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b : ℕ) (i + j + 1) := Nat.cast_add (R := ℝ) a b ▸ h.add h'
theorem Le.aux_sym_10535 {a : ℕ} (h : Le Z a i) (k : ℕ) : Le Z (a ^ k : ℕ) (i * k) := Nat.cast_pow (α := ℝ) a k ▸ h.pow k
end
theorem log_le_lem_305 (a k : ℕ) : Real.log (a ^ k : ℕ) ≤ (k * a : ℕ) := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self a.cast_nonneg) k.cast_nonneg

end aux_sym_6671.aux_sym_4504
