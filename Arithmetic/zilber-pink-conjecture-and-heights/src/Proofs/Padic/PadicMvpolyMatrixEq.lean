import Proofs.Padic.PadicMatrixIdeal
import Proofs.Matrix.MatrixDetSubmoduleEqZero4
import Proofs.Matrix.MatrixSubmoduleLinearMap16
import Proofs.NumberField.NumberFieldPadicSubmoduleEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2111.M
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.Z.AuxNs34 Filter Topology
open MvPolynomial (eval X aeval aeval_X pderiv)
open NormedSpace (exp)
open Complex (ofReal)
variable {n : ℕ} {D : AuxStruct54} {Q : MvPolynomial (Fin D.n) ℚ}

lemma aux_sym_5461 {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] (f : A →+* B) (x : σ → A) (Q : MvPolynomial σ ℚ) :
    f (aeval x Q) = aeval (f ∘ x) Q := MvPolynomial.comp_aeval_apply x f.toRatAlgHom Q
lemma mvpoly_eval_eq_of_ring_hom_lem_18 {F A : Type} [CommRing F] [CommRing A] (f : F →+* A) (g : aux_sym_5046 n F) (x : aux_sym_3583 n A) :
    MvPolynomial.eval₂Hom f x ∘ (g.map MvPolynomial.C *ᵥ X) = g.map f *ᵥ x := funext fun i => by simp [mulVec, dotProduct]
lemma of_aeval_lem_5 {F : Type} [Field F] [CharZero F] {g : aux_sym_5046 D.n F} (h : ∀ Q, AuxNs262 D Q → ∀ x, aeval (g *ᵥ x) Q = aeval x Q) : ringHomDef_52 D g := by
  intro Q i A _ _ f x
  have k : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (f : F →+* A) (x : aux_sym_3583 D.n A), MvPolynomial.eval₂Hom f x
      (aeval (g.map MvPolynomial.C *ᵥ X) Q - aeval X Q) = aeval (g.map f *ᵥ x) Q - aeval x Q := fun f x => by
    rw [map_sub, aux_sym_5461, aux_sym_5461, mvpoly_eval_eq_of_ring_hom_lem_18]
    exact congrArg (_ - aeval · Q) (funext (MvPolynomial.eval₂Hom_X' f x))
  rw [← sub_eq_zero, ← k, MvPolynomial.funext (q := 0) fun x => (k (RingHom.id F) x).trans (sub_eq_zero.2 (h Q i x)), map_zero]
lemma of_ring_hom_complex_lem_43 {F : Type} [Field F] [CharZero F] {g : aux_sym_5046 D.n F} (j : F →+* ℂ) (h : ∀ Q, AuxNs262 D Q → ∀ x, aeval (g.map j *ᵥ x) Q = aeval x Q) :
    ringHomDef_52 D g := of_aeval_lem_5 fun Q i x => j.injective (by rw [aux_sym_5461, aux_sym_5461, aux_eq_lem_2050]; exact h Q i _)
lemma aux_sym_10830 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (i : Fin n) : f ∘ Pi.single i 1 = Pi.single i 1 :=
  funext fun k => by simp [Pi.single_apply, apply_ite f]
lemma aux_lem_29620 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {g : aux_sym_5046 D.n R} (h : aux_sym_10576 D.L g) : aux_sym_10576 D.L (g.map f) := fun x => by
  have k : ∀ i, g.map f * ad D.L R' (Pi.single i 1) = ad D.L R' (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rwa [map_mul, map_mul, aux_eq_lem_10227, aux_eq_lem_10227, aux_eq_lem_2050, aux_sym_10830] at this
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sum_eq_of_finset_lem_161, aux_sym_8511, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, k]
lemma mvpoly_deriv_of_complex_lem_5 {σ : Type} [Fintype σ] {u : ℂ → σ → ℂ} {u' : σ → ℂ} {t : ℂ} (h : ∀ o, HasDerivAt (u · o) (u' o) t)
    (Q : MvPolynomial σ ℚ) : HasDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u t) (pderiv o Q) * u' o) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t (a : ℂ)
  | add P Q a b => simpa [add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    rw [add_comm, mul_comm _ (u t i)]
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_assoc, apply_ite (aeval (u t))]
lemma complex_deriv_of_linear_map_lem_2 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℂ] ℂ) (t : ℂ) :
    HasDerivAt (fun t : ℂ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)
variable (D) in
def aux_sym_6424 (φ : aux_sym_3583 D.n ℂ → ℂ) : Prop := ∀ x v, φ (exp (ad D.L ℂ x) *ᵥ v) = φ v
open scoped Matrix.Norms.Operator in
lemma aux_decl_104 (h : AuxNs262 D Q) : aux_sym_6424 D (aeval · Q) := fun x v => by
  have k : ∀ v, ∑ i, aeval v (pderiv i Q) * (ad D.L ℂ x *ᵥ v) i = 0 := fun v => by
    have k : ∀ j, ∑ i, aeval v (pderiv i Q) * (ad D.L ℂ (Pi.single j 1) *ᵥ v) i = 0 := fun j => by
      have := congrArg (aeval v) (h (Pi.single j 1))
      rw [← aux_sym_10830 (algebraMap ℚ ℂ), ← aux_eq_lem_10227]
      simpa [mulVec, dotProduct] using this
    rw [pi_eq_sum_univ' x]
    simp only [sum_eq_of_finset_lem_161, aux_sym_8511, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ (x _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, k, mul_zero, Finset.sum_const_zero]
  have d1 : ∀ (t : ℂ) i, HasDerivAt (fun t : ℂ => (exp (t • ad D.L ℂ x) *ᵥ v) i) (((ad D.L ℂ x * exp (t • ad D.L ℂ x)) *ᵥ v) i) t :=
    fun t i => complex_deriv_of_linear_map_lem_2 (ad D.L ℂ x) (LinearMap.proj i ∘ₗ (mulVecBilin ℂ ℂ).flip v) t
  simp only [← mulVec_mulVec] at d1
  have d : ∀ t : ℂ, HasDerivAt (fun t : ℂ => aeval (exp (t • ad D.L ℂ x) *ᵥ v) Q) 0 t := fun t =>
    (mvpoly_deriv_of_complex_lem_5 (u := fun t => exp (t • ad D.L ℂ x) *ᵥ v) (d1 t) Q).congr_deriv (k _)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
lemma aux_sym_6424.comp {φ} (h : aux_sym_6424 D φ) {g : aux_sym_5046 D.n ℂ} (u : IsUnit g) (a : aux_sym_10576 D.L g) : aux_sym_6424 D fun v => φ (g *ᵥ v) := fun x v => by
  have d := (isUnit_iff_isUnit_det g).1 u
  have := h (g *ᵥ x) (g *ᵥ v)
  rwa [a.aux_eq_lem_13733 (mul_nonsing_inv g d), Matrix.exp_conj _ _ u, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ d, ← mulVec_mulVec] at this
lemma aux_sym_6424.aux_sym_152 {φ} (h : aux_sym_6424 D φ) (x : aux_sym_3583 D.n ℝ) (v) : φ ((exp (ad D.L ℝ x)).map ofReal *ᵥ v) = φ v := by rw [N.MatrixSubmoduleNs11.aux_lem_23175, ← complex_eq_lem_106, h]
lemma aux_sym_9374 {k k' : aux_sym_5046 n ℝ} (e : k * k' = 1) {B : ℝ} (b : ∀ i r s, |(k ^ i) r s| ≤ B ∧ |(k' ^ i) r s| ≤ B) {O : Set (aux_sym_5046 n ℝ)}
    (o : O ∈ 𝓝 1) : ∃ m, 0 < m ∧ k ^ m ∈ O := by
  have c := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -B) (b := B)
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun i => (fun r s => (k ^ i) r s, fun r s => (k' ^ i) r s)) fun i =>
    ⟨fun r _ s _ => abs_le.1 (b i r s).1, fun r _ s _ => abs_le.1 (b i r s).2⟩
  have t1 : Tendsto (fun i => k ^ φ i) atTop (𝓝 (of a.1)) := t.fst_nhds
  have t2 : Tendsto (fun i => k' ^ φ i) atTop (𝓝 (of a.2)) := t.snd_nhds
  have q : ∀ i, k ^ i * k' ^ i = 1 := fun i => pow_mul_pow_eq_one i e
  rw [tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t1.mul t2) (.of_forall fun i => (q _).symm)] at o
  obtain ⟨i, h⟩ := (((t1.comp (tendsto_add_atTop_nat 1)).mul t2).eventually o).exists
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (m i.lt_succ_self)
  refine ⟨d + 1, d.succ_pos, Set.mem_of_eq_of_mem ?_ h⟩
  rw [Function.comp_apply, show φ (i + 1) = d + 1 + φ i from hd.trans (by omega), pow_add k (d + 1), mul_assoc, q, mul_one]
lemma aux_sym_5201 {g : aux_sym_5046 D.n ℝ} (r : aux_sym_10665.aux_sym_4497 D g) : ∃ m, 0 < m ∧ ∀ φ, aux_sym_6424 D φ → ∀ v, φ (g.map ofReal ^ m *ᵥ v) = φ v := by
  obtain ⟨Y, -, e, -⟩ := aux_sym_10278.A.aux_sym_2787 aux_sym_10665.P.aux_sym_4150 (r.2 _ aux_sym_10665.P.aux_sym_4150)
  obtain ⟨k, rk, aux_sym_5270, rfl⟩ : ∃ k, aux_sym_10665.aux_sym_4497 D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ g = exp (ad D.L ℝ Y) * k :=
    ⟨_, Z.aux_sym_4567.aux_sym_6450 (exp_mem_lem_10 D (-Y)) r, by
      rw [← mulVec_mulVec, e, mulVec_mulVec, aux_eq_lem_14178, mul_eq_one_comm.1 (exp_eq_lem_88 _), one_mulVec], by
      rw [← mul_assoc, aux_eq_lem_14178, exp_eq_lem_88, one_mul]⟩
  have p : ∀ i, N.AuxNs120 D (k ^ i) ∧ k ^ i *ᵥ D.y₀ = D.y₀ := fun i => by
    induction i with
    | zero => exact ⟨N.MatrixDetNs5.aux_lem_2885, one_mulVec _⟩
    | succ i h => exact ⟨pow_succ k i ▸ N.MatrixDetNs5.aux_sym_2164 h.1 rk.1, by rw [pow_succ, ← mulVec_mulVec, aux_sym_5270, h.2]⟩
  obtain ⟨B, b⟩ := aux_sym_10665.P.aux_decl_373 (D := D)
  obtain ⟨m, m0, h⟩ := aux_sym_9374 (mul_nonsing_inv k rk.1.1) (fun i r s => by
    have := b _ (p i).1 r s
    rwa [(p i).2, ← inv_pow'] at this) (aux_sym_10278.A.aux_sym_3679 univ_mem)
  obtain ⟨x, -, h⟩ := h (p m).1
  have a := Z.aux_sym_4567.aux_lem_24750 rk.1
  have q : ∀ i φ, aux_sym_6424 D φ → ∀ v, φ ((exp (ad D.L ℝ Y) * k).map ofReal ^ i *ᵥ v) = φ ((k ^ i).map ofReal *ᵥ v) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro φ f v
      rw [pow_succ', pow_succ', Z.aux_sym_4567.aux_eq_lem_13605 k, ← mulVec_mulVec, ← mulVec_mulVec, ← ih _ (f.comp ((isUnit_iff_isUnit_det _).2 a.1) a.2)]
      generalize (exp (ad D.L ℝ Y) * k).map ofReal ^ i *ᵥ v = w
      rw [Z.aux_sym_4567.aux_eq_lem_13605, ← mulVec_mulVec, f.aux_sym_152]
  exact ⟨m, m0, fun φ f v => by rw [q m φ f, ← h, f.aux_sym_152]⟩
lemma eq_zero_of_mvpoly_lem_11 {σ : Type} (d : ℕ) (w : MvPolynomial σ ℤ) (h : ¬ 3 ∣ d) (k : ∀ i, ∃ b, d ^ i • w = 3 ^ i • b) : w = 0 := by
  ext m
  obtain ⟨b, e⟩ := k (w.coeff m).natAbs
  replace e := (MvPolynomial.coeff_smul m _ w).symm.trans ((congrArg (·.coeff m) e).trans (MvPolynomial.coeff_smul m _ b))
  rw [nsmul_eq_mul, nsmul_eq_mul] at e
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((Nat.isCoprime_iff_coprime.2 ((Nat.prime_three.coprime_iff_not_dvd.2 h).pow _
    _)).dvd_of_dvd_mul_left ⟨_, e⟩) (by rw [Int.natAbs_natCast]; exact Nat.lt_pow_self (by norm_num))
lemma aux_lem_14144 {Λ : Type} [AddCommGroup Λ] (s : ∀ (d : ℕ) (w : Λ), ¬ 3 ∣ d → (∀ i, ∃ b, d ^ i • w = 3 ^ i • b) → w = 0)
    (t : ∀ w : Λ, 3 • w = 0 → w = 0) (P : Λ) (m : ℕ) :
    0 < m → ∀ N T : AddMonoid.End Λ, T = 1 + 3 • N → (T ^ m) P = P → 3 • N P = 0 := by
  have key : ∀ (d : ℕ) (S : AddMonoid.End Λ) w, ¬ 3 ∣ d → (d : AddMonoid.End Λ) w + 3 • S w = 0 → w = 0 := fun d S w h e =>
    s d w h fun i => ⟨((-S) ^ i) w, by
      rw [AddMonoid.End.natCast_apply] at e
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', mul_smul, ih, smul_comm, ← map_nsmul _ d, eq_neg_of_add_eq_zero_left e, ← smul_neg, map_nsmul, ← mul_smul]
        rfl⟩
  induction m using Nat.strong_induction_on with | _ m ih =>
  rintro m0 N _ rfl h
  by_cases c : 3 ∣ m
  · obtain ⟨e, rfl⟩ := c
    rw [pow_mul] at h
    exact key 1 (N + N * N) _ (by norm_num) (t _ (ih e (by omega) (by omega) (((1 : ℕ) + 3 • (N + N * N)) * 3 • N) _
      (by rw [Nat.cast_one]; noncomm_ring) h))
  obtain ⟨S, e⟩ : ∃ S, (1 + 3 • N) ^ m = 1 + (m + 3 • S) * 3 • N := by
    clear ih m0 h c
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih => exact ih.elim fun S e => ⟨S + N * (m + 3 • S), by rw [pow_succ', e, Nat.cast_succ]; noncomm_ring⟩
  rw [e] at h
  exact key m S _ c (add_eq_left.1 h)
lemma aux_sym_713 {σ : Type} (Q : MvPolynomial σ ℚ) : ∃ (d : ℕ) (P : MvPolynomial σ ℤ), d ≠ 0 ∧ ∀ v : σ → ℂ, aeval v P = d * aeval v Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, .C a.num, a.den_ne_zero, fun v => by simp [Rat.cast_def, mul_div_cancel₀]⟩
  | add P Q a b =>
    obtain ⟨⟨d, P, d0, a⟩, e, Q, e0, b⟩ := a, b
    exact ⟨d * e, e * P + d * Q, mul_ne_zero d0 e0, fun v => by simp only [map_add, map_mul, map_natCast, a, b, Nat.cast_mul]; ring⟩
  | mul_X P i a =>
    obtain ⟨d, P, d0, a⟩ := a
    exact ⟨d, P * X i, d0, fun v => by simp only [map_mul, aeval_X, a, mul_assoc]⟩
lemma aux_lem_28995 {γ : aux_sym_5527 D.n} (g : γ ∈ D.aux_sym_5807 3) : ringHomDef_52 D (AuxNs6498.aux_sym_3395 γ.1) := of_ring_hom_complex_lem_43 (Rat.castHom ℂ) fun Q i v => by
  obtain ⟨m, m0, h⟩ := aux_sym_5201 (Z.aux_sym_4567.aux_lem_27576 (((aux_lem_8125 D 3).1 γ).1 g).1)
  obtain ⟨d, P, d0, e⟩ := aux_sym_713 Q
  choose G hG using aux_sym_8451 g
  let T := aeval (R := ℤ) (γ.1.map MvPolynomial.C *ᵥ X : aux_sym_3583 D.n (MvPolynomial (Fin D.n) ℤ))
  have t : ∀ P, ∃ P', T P = P + 3 • P' := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp⟩
    | add P Q a b => obtain ⟨⟨P', a⟩, Q', b⟩ := a, b; exact ⟨P' + Q', by rw [map_add, a, b, smul_add]; abel⟩
    | mul_X P i a =>
      obtain ⟨P', a⟩ := a
      have : T (X i) = X i + 3 * ∑ j, .C (G i j) * X j := by
        simp only [T, aeval_X, mulVec, dotProduct, map_apply, fun j => sub_eq_iff_eq_add'.1 (hG i j)]
        simp [add_mul, Finset.sum_add_distrib, one_apply, Finset.mul_sum, mul_assoc]
      exact ⟨P' * T (X i) + P * ∑ j, .C (G i j) * X j, by rw [map_mul, a, add_mul, smul_mul_assoc, smul_add, this]; ring⟩
  choose N hN using t
  let N' : AddMonoid.End (MvPolynomial (Fin D.n) ℤ) := AddMonoidHom.mk' N fun a b => smul_right_injective _ three_ne_zero
    (add_left_cancel (a := a + b) ((hN _).symm.trans (by simp only [map_add, hN a, hN b, smul_add]; abel)))
  obtain ⟨T', hT⟩ : ∃ T' : AddMonoid.End (MvPolynomial (Fin D.n) ℤ), ∀ P, T' P = T P := ⟨T.toRingHom.toAddMonoidHom, fun _ => rfl⟩
  have k : ∀ v P, aeval v (T P) = aeval (aux_sym_7426 ℂ γ *ᵥ v) P := fun v P =>
    (MvPolynomial.comp_aeval_apply _ (aeval v) P).trans (congrArg (aeval · P) (mvpoly_eval_eq_of_ring_hom_lem_18 (algebraMap ℤ ℂ) _ v))
  have k' : ∀ (i : ℕ) v, aeval v ((T' ^ i) P) = aeval (aux_sym_7426 ℂ γ ^ i *ᵥ v) P := fun i => by
    induction i with
    | zero => simp
    | succ i ih => exact fun v => by rw [pow_succ', pow_succ, ← mulVec_mulVec, ← ih, ← k, ← hT]; rfl
  have z : 3 • N P = 0 := aux_lem_14144 eq_zero_of_mvpoly_lem_11 (fun w h => (smul_eq_zero.1 h).resolve_left three_ne_zero) P m m0 N' T'
    (AddMonoidHom.ext fun P => (hT P).trans (hN P)) (MvPolynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
      (MvPolynomial.funext fun v => by
        rw [MvPolynomial.eval_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def, k', e, e,
          ← show (aux_sym_7426 ℝ γ).map ofReal = aux_sym_7426 ℂ γ from Matrix.ext fun _ _ => Complex.ofReal_intCast _]
        exact congrArg _ (h _ (aux_decl_104 i) v)))
  have := k v P
  rw [hN, z, add_zero, e, e] at this
  rw [show (AuxNs6498.aux_sym_3395 γ.1).map (Rat.castHom ℂ) = aux_sym_7426 ℂ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0) this).symm
lemma aux_decl_305 {T : Submodule ℝ (aux_sym_3583 D.n ℝ)} {c : aux_sym_3583 D.n ℝ} (m : c ∈ D.X) (t : c ∈ T) (h : ∀ y, y ∈ T ↔ ∀ x ∈ T, ad D.L ℝ x *ᵥ y = 0) :
    ∃ a ∈ T, ∀ v, ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ v = 0 → v ∈ T := by
  have cm : ∀ a ∈ T, ∀ b ∈ T, Commute (ad D.L ℝ a) (ad D.L ℝ b) := fun a p b q => sub_eq_zero.1 (by rw [← aux_eq_lem_5927, (h b).1 q a p, aux_eq_zero_lem_1359])
  obtain ⟨a, p, aux_sym_6281⟩ := (measure fun a => Module.finrank ℝ (LinearMap.ker (ad D.L ℝ a).mulVecLin)).wf.has_min T ⟨c, t⟩
  have sk : ∀ v, ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ v = 0 → ad D.L ℝ a *ᵥ v = 0 := fun v z => by_contra fun o =>
    ((aux_lem_13689 (aux_sym_10142 m)).dotProduct_mulVec_pos o).ne' (by
      rw [star_trivial, aux_sym_9137, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, aux_eq_lem_8861, mulVec_mulVec _ (ad D.L ℝ a), aux_sym_2332,
        ((Commute.one_right _).add_right (((cm a p c t).pow_right 2).smul_right _)).eq, ← mulVec_mulVec, z]
      simp)
  refine ⟨a, p, fun v z => (h v).2 fun b q => ?_⟩
  let f := fun x => LinearMap.toContinuousLinearMap ((ad D.L ℝ x).mulVecLin ∘ₗ (LinearMap.range (ad D.L ℝ a).mulVecLin).subtype)
  have aux_sym_1771 : Continuous fun s : ℝ => f a + s • f b := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨s, s1, s0⟩ := ((((aux_sym_1771.tendsto' 0 (f a) ((congrArg (f a + ·) (zero_smul ℝ _)).trans (add_zero _))).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, w, rfl⟩ k
      exact Subtype.ext (sk w k))))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have r := add_mem p (T.smul_mem s q)
  have e := Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.ker (ad D.L ℝ (a + s • b)).mulVecLin) (fun w k =>
    congrArg Subtype.val ((injective_iff_map_eq_zero _).1 s1 ⟨_, w, rfl⟩ (by
      change ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ w + s • ad D.L ℝ b *ᵥ ad D.L ℝ a *ᵥ w = 0
      rw [← smul_mulVec, ← add_mulVec, ← aux_sym_8511, ← aux_sym_5935, mulVec_mulVec, (cm _ r a p).eq, ← mulVec_mulVec,
        show ad D.L ℝ (a + s • b) *ᵥ w = 0 from k, mulVec_zero]))) (not_lt.1 (aux_sym_6281 _ r))
  have k : ad D.L ℝ (a + s • b) *ᵥ v = 0 := e.ge (sk v z)
  rw [aux_sym_5935, aux_sym_8511, add_mulVec, sk v z, zero_add, smul_mulVec] at k
  exact (smul_eq_zero.1 k).resolve_left s0
lemma aux_sym_1814 {𝔱 : aux_sym_5898 D.n} {c : aux_sym_3583 D.n ℝ} (A : D.aux_sym_7570 𝔱 c) (h : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) {g : aux_sym_5046 D.n ℂ} (u : IsUnit g)
    (a : aux_sym_10576 D.L g) (f : ∀ t ∈ 𝔱, g *ᵥ aux_sym_135 (aux_sym_8218 t) = aux_sym_135 (aux_sym_8218 t)) (Q) (i : AuxNs262 D Q) (v : aux_sym_3583 D.n ℂ) : aeval (g *ᵥ v) Q = aeval v Q := by
  have h' : ∀ y, y ∈ aux_sym_4713 𝔱 ↔ ∀ x ∈ aux_sym_4713 𝔱, ad D.L ℝ x *ᵥ y = 0 := fun y => by
    rw [← aux_iff_lem_1689, show D.aux_sym_5619 𝔱 = 𝔱 from Submodule.ext fun z => by simp only [aux_iff_lem_1823, h z, aux_eq_lem_10312 z, neg_eq_zero]]
  obtain ⟨b, m, r⟩ := aux_decl_305 A.1 A.2.2 h'
  obtain ⟨π, hπ⟩ := (aux_sym_4713 𝔱).subtype.exists_leftInverse_of_injective (aux_sym_4713 𝔱).ker_subtype
  obtain ⟨l, l1, aux_sym_1247⟩ := exp_eq_of_linear_map_lem_2 (aux_sym_5248 D.L ℝ) (LinearMap.toMatrix' ((aux_sym_4713 𝔱).subtype ∘ₗ π)) b
  simp only [LinearMap.toMatrix'_mulVec, ← aux_eq_lem_15803] at l1 aux_sym_1247
  have e := aux_sym_1247.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun w z => by
      replace z := (l1 w).symm.trans z
      have k := congrArg (ad D.L ℝ b *ᵥ ·) z
      simp only [mulVec_add, mulVec_zero] at k
      rw [show ad D.L ℝ b *ᵥ ((aux_sym_4713 𝔱).subtype ∘ₗ π) w = 0 from (h' _).1 (π w).2 b m, zero_add, aux_eq_lem_10312 w, mulVec_neg, neg_eq_zero] at k
      rw [(h' b).1 m w (r w k), add_zero] at z
      exact (congrArg Subtype.val (LinearMap.congr_fun hπ ⟨w, r w k⟩)).symm.trans z)))
  have f' : ∀ t ∈ aux_sym_4713 𝔱, g *ᵥ aux_sym_135 t = aux_sym_135 t := fun t k => (aux_lem_31391 (W := LinearMap.eqLocus (g.mulVecLin.restrictScalars ℝ ∘ₗ linearMapComplexDef_12 _) (linearMapComplexDef_12 _))).2 f k
  have o : ∀ᶠ w in map (fun v => exp (ad D.L ℝ v) *ᵥ (b + ((aux_sym_4713 𝔱).subtype ∘ₗ π) v)) (𝓝 0), aeval (g *ᵥ aux_sym_135 w) Q = aeval (aux_sym_135 w) Q :=
    eventually_map.2 (.of_forall fun w => by
      rw [eq_of_matrix_lem_759]
      exact (((aux_decl_104 i).comp u a).aux_sym_152 _ _).trans ((congrArg (aeval · Q) (f' _ (add_mem m (π w).2))).trans ((aux_decl_104 i).aux_sym_152 _ _).symm))
  rw [e] at o
  obtain ⟨z, ε, e0, o⟩ : ∃ z, ∃ ε > 0, ∀ w ∈ Metric.ball z ε, aeval (g *ᵥ aux_sym_135 w) Q = aeval (aux_sym_135 w) Q :=
    ⟨_, Metric.eventually_nhds_iff_ball.1 o⟩
  have k : ∀ x : aux_sym_3583 D.n ℂ, eval x (aeval (g.map MvPolynomial.C *ᵥ X) Q - aeval X Q) = aeval (g *ᵥ x) Q - aeval x Q := fun x => by
    rw [map_sub, aux_sym_5461, aux_sym_5461]
    exact congrArg₂ (aeval · Q - aeval · Q) (mvpoly_eval_eq_of_ring_hom_lem_18 (RingHom.id ℂ) g x) (funext MvPolynomial.eval_X)
  refine sub_eq_zero.1 ((k v).symm.trans ((congrArg (eval v) (MvPolynomial.funext_set (q := 0) (fun i => ofReal '' Metric.ball (z i) ε)
    (fun i => (infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)).image Complex.ofReal_injective.injOn) fun x hx => ?_)).trans (map_zero _)))
  choose w aux_sym_3055 aux_sym_2416 using fun i => hx i trivial
  rw [k, ← show aux_sym_135 w = x from funext aux_sym_2416, o w ((dist_pi_lt_iff e0).2 aux_sym_3055), sub_self, map_zero]

theorem aux_lem_608 (aux_sym_4751 : auxDef_10135) : auxDef_13513 := fun D C p hp => ⟨fun _ => aux_lem_28995, fun 𝔱 c A h => ⟨fun δ i f => of_ring_hom_complex_lem_43 (Rat.castHom ℂ) (aux_sym_1814 A h
  (((isUnit_iff_isUnit_det δ).2 (det_lem_54 i)).map (Rat.castHom ℂ).mapMatrix) (aux_lem_29620 _ i.2.2.1) fun t m =>
    (aux_eq_lem_2050 (Rat.castHom ℂ) δ t).symm.trans (congrArg _ (f t m))), fun σ w y y' a m k => by
  obtain ⟨b, hb⟩ := aux_eq_lem_16374 (p := p) m
  have aux_sym_1303 := aux_lem_3959 (mk_iff.2 ⟨w, m, hb⟩)
  obtain ⟨e⟩ := AuxNs2424.AuxNs4533.aux_sym_369 p
  let j := e.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])
  have ib : ringHomDef_52 D (aux_decl_331 b) := of_ring_hom_complex_lem_43 j (aux_sym_1814 A h (g := b.map (j.comp PadicInt.Coe.ringHom)) (aux_sym_1303.1.map (RingHom.mapMatrix _))
    (aux_lem_29620 _ aux_sym_1303.2) fun t ht => by
      obtain ⟨d, T, -, d0, hT, -⟩ := aux_lt_lem_566 t t
      have z := aux_sym_4751 D C σ c w m T (by
        rw [aux_eq_lem_10312, aux_iff_lem_1689.1 ((show D.aux_sym_5619 𝔱 = 𝔱 from Submodule.ext fun z => by
          simp only [aux_iff_lem_1823, h z, aux_eq_lem_10312 z, neg_eq_zero]).symm ▸ A.2.2) _ (aux_sym_7515 (hT ▸ 𝔱.smul_mem _ ht)), neg_zero])
      have aux_sym_7014 : b *ᵥ (Int.castRingHom _ ∘ T) = Int.castRingHom _ ∘ T := funext fun i => PadicInt.ext_of_toZModPow.1 fun l => by
        refine (congrFun (aux_eq_lem_2050 (PadicInt.toZModPow l) b _) i).trans ?_
        rw [← aux_sym_3555, hb, show PadicInt.toZModPow l ∘ Int.castRingHom ℤ_[p] ∘ T = Int.castRingHom _ ∘ T from funext fun i =>
          map_intCast _ _, aux_sym_8374, ← aux_eq_lem_2050]
        exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (z _ i aux_decl_188)).symm.trans (map_intCast _ _).symm
      have aux_sym_619 := (aux_eq_lem_2050 (j.comp PadicInt.Coe.ringHom) b _).symm.trans (congrArg _ aux_sym_7014)
      rw [show j.comp PadicInt.Coe.ringHom ∘ Int.castRingHom ℤ_[p] ∘ T = (d : ℂ) • aux_sym_135 (aux_sym_8218 t) from funext fun i =>
        (map_intCast _ _).trans (by simpa [aux_sym_7755, aux_sym_135, aux_sym_8218] using congrArg (Rat.cast : ℚ → ℂ) (congrFun hT i)), mulVec_smul] at aux_sym_619
      exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') aux_sym_619)
  have ap : ∀ l, ∃ β ∈ D.aux_sym_5807 3, aux_sym_3555 l (aux_decl_54 β.1 * b) = aux_sym_3555 l a := fun l => by
    obtain ⟨u, k', -⟩ := id k
    obtain ⟨c', v, v1, v2⟩ := (auxDef_13783 C).tot _ σ y y' u (aux_sym_4182 (p := p) (j := l)) (dvd_mul_right _ _) k' c A.1
    obtain ⟨β, g, -, r⟩ := (auxDef_13783 C).aux_sym_192 m (one_mem _) ((aux_sym_10665.P.aux_sym_324 c).symm ▸ v1 :)
    have := r _ (aux_sym_4182 (p := p) (j := l))
    rw [Units.val_one, mul_one] at this
    exact ⟨β, g, by rw [aux_lem_22748 k k' aux_sym_4182 (dvd_mul_left _ _) (aux_lem_30736 (aux_lem_4726 v2) this), map_mul, map_mul, aux_eq_lem_4113,
      aux_lem_22748 (mk_iff.2 ⟨w, m, hb⟩) m aux_sym_4182 (dvd_mul_left _ 3) aux_sym_6933]⟩
  choose β g r using ap
  have t : Tendsto (fun l => aux_decl_54 (β l).1 * b) atTop (𝓝 a) := tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun k' =>
    tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (norm_nonneg _), fun ε e =>
      (norm_lt_lem_35 e).elim fun l q => (eventually_ge_atTop l).mono fun i c => q _ _ (aux_eq_lem_4025 c (r i)) k k'⟩)
  refine of_aeval_lem_5 fun Q i x => ?_
  have c : Continuous fun g : aux_sym_5046 D.n ℤ_[p] => aeval (aux_decl_331 g *ᵥ x) Q := by
    simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    exact (MvPolynomial.continuous_eval _).comp ((continuous_id.matrix_map continuous_subtype_val).matrix_mulVec continuous_const)
  refine tendsto_nhds_unique_of_eventuallyEq ((c.tendsto a).comp t) tendsto_const_nhds (.of_forall fun l => ?_)
  refine Eq.trans (congrArg (aeval · Q) ?_) ((aux_lem_28995 (g l) Q i _ (Rat.castHom ℚ_[p]) _).trans (ib Q i _ (RingHom.id _) x))
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ x) ((Matrix.map_mul (f := PadicInt.Coe.ringHom)).trans (congrArg (· * _) (Matrix.ext fun _ _ =>
    (map_intCast PadicInt.Coe.ringHom _).trans (Rat.cast_intCast _).symm)))⟩⟩

end aux_sym_6671.AuxNs2111.M
