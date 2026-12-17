import Proofs.Padic.PadicMatrixZmodIff
import Proofs.Matrix.MatrixDetSubmoduleEq54

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over auxDef_8790)
open aux_sym_7836 (aux_sym_3395)

abbrev aux_sym_2723 := ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → Prop
abbrev aux_sym_9184 (P : aux_sym_2723) : Prop := primeDef_117 fun e _ => P e
theorem aux_sym_9184.aux_decl_400 {P Q : aux_sym_2723} (a : aux_sym_9184 P) (b : aux_sym_9184 Q) : aux_sym_9184 fun e => P e ∧ Q e := fun D C g s =>
  let ⟨c, h, u⟩ := a D C g s; let ⟨c', _, v⟩ := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem aux_sym_9184.mono {P Q : aux_sym_2723} (a : aux_sym_9184 P) (h : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D C p), P e → Q e) : aux_sym_9184 Q :=
  fun D C g s => let ⟨c, h0, u⟩ := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem aux_sym_4472 : aux_sym_9184 fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
theorem aux_lem_8257 : AuxNs462 I x x := fun f => (sub_self (x f)).symm ▸ I.zero_mem
theorem aux_lem_33138 (h : AuxNs462 I x y) : AuxNs462 I y x := fun f => neg_sub (y f) (x f) ▸ I.neg_mem (h f)
theorem aux_decl_537 (h : AuxNs462 I x y) (k : AuxNs462 I y z) : AuxNs462 I x z := fun f => sub_add_sub_cancel (z f) (y f) (x f) ▸ I.add_mem (k f) (h f)
theorem of_ring_hom_lem_141 (h : AuxNs462 I x y) (η : R' →+* R) : AuxNs462 I (x.comp η) (y.comp η) := fun f => h (η f)
theorem of_ring_hom_lem_107 (h : AuxNs462 I x y) (β : A →+* B) {J : Ideal B} (l : I ≤ J.comap β) : AuxNs462 J (β.comp x) (β.comp y) := fun f =>
  map_sub β (y f) (x f) ▸ l (h f)
theorem ideal_comap_le_of_ring_hom_lem {a : A} (β : A →+* B) {J : Ideal B} (h : β a ∈ J) : Ideal.span {a} ≤ J.comap β := (Ideal.span_singleton_le_iff_mem _).2 h
theorem ideal_comap_le_of_ring_hom_lem_2 {p : ℕ} (β : A →+* B) : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap β :=
  ideal_comap_le_of_ring_hom_lem β (map_natCast β p ▸ Ideal.mem_span_singleton_self _)
end
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ}
theorem aux_sym_4537 (e : Loc p) (a : e.w.V) : a ∈ maximalIdeal e.w.V ↔ e.v.ν a.1 < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, h⟩ := h.exists_right_inv
    have := congrArg (fun z : e.w.V => e.v.ν z.1) h
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
    exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.aux_sym_3482 _).1 u.2)
  · exact .of_mul_eq_one ⟨a.1⁻¹, (e.aux_sym_3482 _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩
      (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))
theorem aux_sym_9586 (s : AuxStruct242) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega
theorem aux_iff_lem_1719 (s : AuxStruct242) {A : Type} [CommRing A] {g : aux_sym_5046 s.s.N A} : AuxNs6498.AuxNs6441 g ↔ AuxNs6441 s.H s.μ g := forall₂_congr fun i j =>
  imp_congr_left (by have := s.hH.2.2 i; have := s.hH.2.2 j; rw [Fin.lt_def]; omega)
theorem aux_injective_lem_259 (e : Loc p) : Function.Injective e.ι := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : e.w.V => v.1) h))
theorem aux_sym_6769 (e : Loc p) (k : aux_sym_5046 e.s.N e.W) : e.C (k.map e.W.subtype) = (k.map e.ι).map e.w.V.subtype := rfl
theorem aux_lem_207 (e : Loc p) (g h : aux_sym_5046 e.s.N e.K) : e.C (g * h) = e.C g * e.C h := Matrix.map_mul
theorem aux_eq_lem_317 (e : Loc p) (k : aux_sym_5046 e.s.N e.W) : (k.map e.ringHomDef_149).map e.W.subtype = (k.map e.W.subtype).map e.σ := rfl
variable {L L' M d d' : ℕ} {α β : aux_sym_5046 D.n ℚ} {y y' : aux_sym_3583 D.n ℝ} {γ : aux_sym_5527 D.n}
theorem aux_lem_31002 {v : AuxNs6498.aux_sym_360 p} {j} (h : auxDef_8790 v 𝒞 y) : AuxNs6498.aux_sym_5458 v 𝒞 M j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem aux_lem_32588 {v : AuxNs6498.aux_sym_360 p} {j} (h : AuxNs6498.aux_sym_5458 v 𝒞 M j y y') : AuxNs6498.aux_sym_5458 v 𝒞 M j y' y :=
  let ⟨i, a, b, c⟩ := h; ⟨i, b, a, fun f u w => (Valuation.map_sub_swap _ _ _).trans_lt (c f u w)⟩
theorem aux_eq_lem_9693 {s : AuxNs6498.AuxNs38} {E} (h : AuxNs6498.Frame s y E) : ∃ S : Matrix (Fin D.n) (Fin s.N) ℂ, E * S = 1 := by
  obtain ⟨g, k⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.1.trans (by simp)))
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact k)⟩
theorem aux_eq_lem_4216 (h : aux_sym_10430 D D d α) : aux_decl_38 α * aux_decl_38 α⁻¹ = 1 := by rw [← aux_eq_lem_12289, aux_eq_lem_8832 h, aux_eq_lem_8533]
theorem aux_eq_lem_10626 (h : aux_sym_10430 D D d α) : aux_decl_38 α⁻¹ * aux_decl_38 α = 1 := mul_eq_one_comm.1 (aux_eq_lem_4216 h)
theorem eq_of_matrix_complex_lem_169 {m : ℕ} {E E' : Matrix (Fin m) (Fin D.n) ℂ} (h : aux_sym_10430 D D d α) (k : E * aux_decl_38 α = E' * aux_decl_38 α) : E = E' := by
  simpa only [Matrix.mul_assoc, aux_eq_lem_4216 h, Matrix.mul_one] using congrArg (fun M : Matrix (Fin m) (Fin D.n) ℂ => M * aux_decl_38 α⁻¹) k
theorem aux_eq_lem_1689 (h : aux_sym_10430 D D d α) : aux_sym_79 α⁻¹ (aux_sym_79 α y) = y := by rw [← aux_lem_12298, aux_eq_lem_14076 h, aux_lem_7875]
theorem aux_lem_17577 (h : aux_sym_10430 D D d α) (k : 0 < d') : aux_sym_10430 D D (d * d') α := mul_one α ▸ aux_lem_5129 h (aux_lem_3587 k)
theorem aux_eq_lem_14271 (h : D.Hom D α) : aux_decl_38 α * D.aux_sym_905 y = D.aux_sym_905 (aux_sym_79 α y) * aux_decl_38 α := by
  have k : ∀ v, aux_decl_38 α * ad D.L ℂ v = ad D.L ℂ (aux_decl_38 α *ᵥ v) * aux_decl_38 α := fun v => by
    have a : ∀ x : aux_sym_3583 D.n ℚ, aux_decl_38 (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by ext; simp [ad, Matrix.sum_apply]
    conv_lhs => rw [pi_eq_sum_univ' v]
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [mulVec_sum, L.sum_eq_of_finset_lem_161, mulVec_smul, L.aux_sym_8511, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg aux_decl_38 (h.1 (Pi.single i 1))
    rw [aux_eq_lem_12289, aux_eq_lem_12289, a, a] at this
    convert this using 3 <;> ext j <;> simp [Pi.single_apply, apply_ite]
  rw [AuxStruct54.aux_sym_905, k]
  congr 2; ext i; simp [aux_sym_135, aux_sym_79, mulVec, dotProduct]
theorem of_complex_lem_915 (s : AuxStruct242) {E E'} {Γ : aux_sym_5046 s.s.N ℂ} {c : ℂ} (f : AuxNs6498.Frame s.s y E) (f' : AuxNs6498.Frame s.s (aux_sym_79 α y) E') (h : D.Hom D α)
    (k : c • (E' * aux_decl_38 α) = Γ * E) : AuxNs6498.AuxNs6441 Γ := by
  obtain ⟨S, hS⟩ := aux_eq_lem_9693 f
  obtain ⟨S', hS'⟩ := aux_eq_lem_9693 f'
  let Q : aux_sym_5046 s.s.N ℂ → aux_sym_5046 s.s.N ℂ := fun J => (2 : ℂ)⁻¹ • (Complex.I • J - J ^ 2)
  have aux_sym_8248 : ∀ {m : ℕ} (W : Matrix (Fin s.s.N) (Fin m) ℂ) (A : aux_sym_5046 m ℂ) B, W * A = B * W →
      W * ((2 : ℂ)⁻¹ • (Complex.I • A - A ^ 2)) = Q B * W := fun W A B t => by
    simp only [Q, pow_two, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, t]
    rw [Matrix.mul_assoc B W, t, Matrix.mul_assoc]
  have row : ∀ {y E}, AuxNs6498.Frame s.s y E → ∀ a b, (s.s.w a ≠ 2 → Q (-ad s.s.L ℂ (E *ᵥ aux_sym_135 y)) a b = 0) ∧
      (s.s.w a = 0 → (1 - Q (ad s.s.L ℂ (E *ᵥ aux_sym_135 y))) a b = 0) := fun {y E} f a b => by
    obtain ⟨S, hS⟩ := aux_eq_lem_9693 f
    have z : ∀ X : aux_sym_5046 s.s.N ℂ, (X * E) a = 0 → X a b = 0 := fun X t => by
      rw [← mul_one X, ← hS, ← Matrix.mul_assoc, mul_apply, t]; simp
    refine ⟨fun t => z _ ?_, fun t => z _ ?_⟩
    · rw [← aux_sym_8248 E (-D.aux_sym_905 y) _ (by rw [Matrix.mul_neg, Matrix.neg_mul]; exact congrArg _ (f.2.1 _))]
      refine (congrArg (E a ᵥ* ·) ?_).trans ((f.2.2.2.2 a).1 t)
      simp only [aux_sym_68, smul_neg, neg_sq, ← neg_add']
    · rw [Matrix.sub_mul, ← aux_sym_8248 E (D.aux_sym_905 y) _ (f.2.1 _), Matrix.one_mul]
      exact sub_eq_zero.2 ((f.2.2.2.2 a).2 t).symm
  set J := ad s.s.L ℂ (E *ᵥ aux_sym_135 y)
  set J' := ad s.s.L ℂ (E' *ᵥ aux_sym_135 (aux_sym_79 α y))
  have i : Γ * J = J' * Γ := by
    rw [← mul_one (Γ * J), ← mul_one (J' * Γ), ← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Γ, ← f.2.1,
      Matrix.mul_assoc J', ← Matrix.mul_assoc Γ, ← k, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc E', ← Matrix.mul_assoc J',
      ← f'.2.1, Matrix.mul_assoc E']
    exact congrArg (fun X => (c • (E' * X)) * S) (aux_eq_lem_14271 h)
  have u : IsUnit (aux_sym_9261 s.s.L ℂ).det := by
    have t : ∀ (S : Type) [CommRing S], (aux_sym_9261 s.s.L S).det = ((aux_sym_9261 s.s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (aux_sym_9261 s.s.L ℤ)).symm
    have := s.hH.1.aux_sym_9261
    rw [s.hH.2.1, t] at this
    exact t ℂ ▸ Ne.isUnit (by exact_mod_cast this)
  have g : ∀ a b, (s.s.w a : ℕ) + s.s.w b ≠ 2 → aux_sym_9261 s.s.L ℂ a b = 0 := fun a b t => Int.cast_eq_zero.2
    (Finset.sum_eq_zero fun i _ => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun j _ => by_contra fun z => by
      have := s.s.aux_sym_8744 _ _ _ (left_ne_zero_of_mul z); have := s.s.aux_sym_8744 _ _ _ (right_ne_zero_of_mul z); omega)
  have du : ∀ x, aux_sym_9261 s.s.L ℂ * Q (ad s.s.L ℂ x) = (Q (-ad s.s.L ℂ x))ᵀ * aux_sym_9261 s.s.L ℂ := fun x => by
    rw [aux_sym_8248 _ _ (-ad s.s.L ℂ x)ᵀ (by rw [transpose_neg, neg_mul, L.aux_eq_lem_351, neg_neg])]
    simp [Q, transpose_pow]
  have col : ∀ (X Y : aux_sym_5046 s.s.N ℂ) b, aux_sym_9261 s.s.L ℂ * X = Yᵀ * aux_sym_9261 s.s.L ℂ → (∀ a u, (s.s.w a : ℕ) + s.s.w b = 2 → Y a u = 0) →
      ∀ a, (Γ * X) a b = 0 := fun X Y b t z a => by
    rw [← nonsing_inv_mul_cancel_left _ X u, t, ← Matrix.mul_assoc, mul_apply]
    exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (Matrix.mul_apply.trans <| Finset.sum_eq_zero fun a _ => (em _).elim
      (fun t => mul_eq_zero_of_left (z a u t) _) fun t => mul_eq_zero_of_right _ (g a b t))
  have aux_sym_1666 : ∀ (X : aux_sym_5046 s.s.N ℂ) a b, (∀ u, X a u = 0) → (X * Γ) a b = 0 := fun X a b t => by simp [mul_apply, t]
  intro a b t
  rw [Fin.lt_def] at t
  have := (s.s.w b).2
  by_cases z : s.s.w a = 0
  · have h1 := col _ _ b (du _) (fun a u t => (row f a u).1 fun z => by rw [z] at t; omega) a
    have h2 := aux_sym_1666 _ a b fun u => (row f' a u).2 z
    rwa [sub_mul, one_mul, ← aux_sym_8248 Γ J J' i, Matrix.sub_apply, h1, sub_zero] at h2
  · have z' : (s.s.w a : ℕ) ≠ 0 := fun t => z (Fin.ext t)
    have h1 := col (1 - Q (-J)) (1 - Q J) b (by
      have := du (-(E *ᵥ aux_sym_135 y)); rw [L.aux_eq_lem_14178, neg_neg] at this
      rw [mul_sub, this, transpose_sub, sub_mul, mul_one, transpose_one, one_mul])
      (fun a u t => (row f a u).2 (Fin.ext (by show _ = 0; omega))) a
    have h2 := aux_sym_1666 _ a b fun u => (row f' a u).1 fun z => by rw [z] at t; omega
    rwa [mul_sub, mul_one, aux_sym_8248 Γ (-J) (-J') (by rw [mul_neg, neg_mul, i]), Matrix.sub_apply, h2, sub_zero] at h1
variable [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {a : AuxStruct121 e.w 𝒞 e.s L} {b : AuxStruct121 e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : AuxStruct153 e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : aux_sym_3628 e}
theorem aux_lem_13786 (h : M.Coprime p) : 0 < M := Nat.pos_of_ne_zero fun z => (aux_decl_168 (p := p)).ne_one (by simpa [z] using h)
theorem aux_lem_12350 {j : ℕ} (h : aux_sym_10430 D D (d * p ^ j) α) (c : d.Coprime p) (u : ∀ q, aux_sym_2031 q 1 (aux_sym_4055 p α)) (u' : ∀ q, aux_sym_2031 q 1 (aux_sym_4055 p α⁻¹)) :
    aux_sym_10430 D D (p ^ j) α := by
  have k : ∀ α : aux_sym_5046 D.n ℚ, (∃ A, aux_sym_3395 A = ((d * p ^ j : ℕ) : ℚ) • α) → (∀ q, aux_sym_2031 q 1 (aux_sym_4055 p α)) → ∃ A, aux_sym_3395 A = ((p ^ j : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => aux_sym_10118.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ j : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (aux_lem_13786 c).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine of_norm_lem_18 (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (aux_sym_10707 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := aux_iff_lem_2089.1 h
  exact aux_iff_lem_2089.2 ⟨pow_pos aux_decl_168.pos j, h1, h2, h3, k _ h4 u, k _ h5 u'⟩
theorem aux_mem_lem_2709 {k} (h : k ∈ aux_sym_8795 D p L) (l : M ∣ L) : k ∈ aux_sym_8795 D p M :=
  ⟨h.1, aux_sym_2605.2 fun q => (aux_sym_2605.1 h.2.1 q).mono (aux_sym_7175 q l), h.2.2⟩
theorem aux_mem_lem_113 (h : γ ∈ D.aux_sym_5807 M) : aux_sym_4055 p (aux_sym_5088 γ) ∈ aux_sym_8795 D p M :=
  ⟨aux_mem_lem_2260 (aux_lem_11085 h), of_prime_lem_170 h aux_decl_168, aux_iff_lem_890.2 fun _ => by rw [aux_eq_lem_13502 (aux_lem_11085 h), aux_lem_692]; exact aux_lem_24390 _⟩
theorem aux_sym_7285 (h : a.aux_sym_7508 x y E) : auxDef_8790 e.w 𝒞 y := (a.fr _ _ _ h).1
theorem aux_sym_778 (h : a.aux_sym_7508 x y E) : y ∈ D.X := (aux_sym_7285 h).elim fun _ c => c.1
theorem aux_decl_336 (h : a.aux_sym_7508 x y E) {A B : aux_sym_5046 e.s.N ℂ} (k : A * E = B * E) : A = B := by
  obtain ⟨S, t⟩ := aux_eq_lem_9693 (a.fr _ _ _ h).2.1
  simpa only [Matrix.mul_assoc, t, Matrix.mul_one] using congrArg (fun M : AuxStruct153 e => M * S) k
theorem aux_sym_7477 (h : a.aux_sym_7508 x y E) : a.aux_sym_7508 x y' E' ↔ ∃ γ ∈ D.aux_sym_5807 L, y' = aux_sym_79 (aux_sym_5088 γ) y ∧ E' * aux_decl_38 (aux_sym_5088 γ) = E := by
  simp only [aux_eq_lem_2869, complex_eq_lem_569]; exact (a.fr _ _ _ h).2.2 y' E'
theorem aux_lem_25468 (u : γ ∈ D.aux_sym_5807 L) (h : a.aux_sym_7508 x (aux_sym_79 (aux_sym_5088 γ) y) E) : a.aux_sym_7508 x y (E * aux_decl_38 (aux_sym_5088 γ)) := (aux_sym_7477 h).2 ⟨γ⁻¹, inv_mem u, by
  rw [← aux_lem_692, aux_eq_lem_1689 (aux_lem_11085 u)], by rw [← aux_lem_692, Matrix.mul_assoc, aux_eq_lem_4216 (aux_lem_11085 u), Matrix.mul_one]⟩
theorem complex_iff_lem_8 : (∀ f, e.w.V.valuation (x f - x' f : ℂ) < 1) ↔ AuxNs462 (maximalIdeal _) x' x :=
  forall_congr' fun f => (e.w.V.valuation_lt_one_iff (x f - x' f)).symm
theorem aux_sym_8326 (h : a.aux_sym_7508 x y E) (s : AuxNs6498.aux_sym_5458 e.w 𝒞 L 0 y y') : ∃! x', (∃ E', a.aux_sym_7508 x' y' E') ∧ AuxNs462 (maximalIdeal _) x' x := by
  simpa only [complex_iff_lem_8] using (a.aux_sym_8326 _ _ _ h y').1 s
theorem aux_sym_1626 (h : a.aux_sym_7508 x y E) (h' : a.aux_sym_7508 x' y E') (m : AuxNs462 (maximalIdeal _) x x') : x = x' :=
  (aux_sym_8326 h' (aux_lem_31002 (aux_sym_7285 h))).unique ⟨⟨_, h⟩, m⟩ ⟨⟨_, h'⟩, aux_lem_8257⟩
theorem aux_lem_23106 (h : a.aux_sym_7508 x y E) (h' : a.aux_sym_7508 x' y' E') (m : AuxNs462 (maximalIdeal _) x x') : AuxNs6498.aux_sym_5458 e.w 𝒞 L 0 y y' :=
  (a.aux_sym_8326 _ _ _ h y').2 ⟨x', ⟨⟨_, h'⟩, complex_iff_lem_8.2 (aux_lem_33138 m)⟩, fun _ ⟨⟨_, t⟩, u⟩ => aux_sym_1626 t h' (aux_decl_537 (complex_iff_lem_8.1 u) m)⟩
theorem aux_sym_6318 {b : AuxStruct121 e.w 𝒞 e.s (3 * M)} (hb : b ∈ e.𝒜 _) {z} (l : L = 3 * M * d ^ 2) (c : M.Coprime p) (c' : d.Coprime p)
    (h : aux_sym_10430 D D d α) (m : y ∈ D.X) (o : b.aux_sym_7508 z (aux_sym_79 α y) E) : ∃ a ∈ e.𝒜 L, ∃ x η g E, a.aux_sym_7508 x y E ∧ x.comp η = z ∧ Over a b η g α := by
  subst l
  obtain ⟨a, u, x, η, g, ⟨E, h1⟩, h2⟩ := e.fld_1150.aux_sym_6318 M d α y b hb z E c c' h m o
  exact ⟨a, u, x, η, g, E, h1, h2⟩
theorem aux_decl_322 (i) : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
theorem aux_lem_11220 : Over a a (.id _) 1 1 := ⟨fun i => by
  have : (1 : aux_sym_5046 e.s.N a.R).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c]
  simp only [RingHom.id_apply, aux_decl_322, Units.val_one, this, zero_add, one_mul, mul_one],
  fun _ _ h => one_apply_ne fun z => h.ne (z ▸ rfl), fun _ => by simp, fun x y E h => ⟨E, E, h, (aux_lem_7875 y).symm ▸ h, by
    rw [aux_eq_lem_8533, Units.val_one, Matrix.map_one _ (by simp) (by simp)]; simp⟩⟩
theorem aux_lem_6248 (o : Over a b η g α) : auxDef_3608 e.H ⊤ g.1 :=
  ⟨⟨g.isUnit, fun v => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 v)⟩, fun _ _ _ => trivial⟩
theorem aux_lem_21437 (o : Over a b η g α) : AuxNs6441 e.H e.μ g.1 := (aux_iff_lem_1719 e.toAuxStruct242).1 o.2.1
theorem aux_lem_28487 (o : Over a b η g α) (φ φ' i) : derivationRingHomSumDef e.H (e.aux_sym_78 a φ) (e.aux_sym_78 b φ') (a.d i) (.id _) η g.1 := by
  have := o.1 i
  rwa [← e.hH.2.1, ← aux_decl_322 (a := a) i] at this
theorem eq_of_ring_hom_lem_160 {A : Type} [CommRing A] (x : a.R →+* A) : g.1.map x * g⁻¹.1.map x = 1 := by
  rw [← Matrix.map_mul, g.mul_inv, Matrix.map_one _ (map_zero x) (map_one x)]
theorem eq_of_ring_hom_lem_79 {A : Type} [CommRing A] (x : a.R →+* A) : g⁻¹.1.map x * g.1.map x = 1 := mul_eq_one_comm.1 (eq_of_ring_hom_lem_160 x)
def aux_sym_192 (α : aux_sym_5046 D.n ℚ) (P : aux_sym_3628 e) : aux_sym_3628 e := ⟨aux_sym_79 α P.y, aux_sym_4055 p α * P.a, P.E * aux_decl_38 α⁻¹⟩
theorem aux_eq_lem_5829 (h : aux_sym_10430 D D d α) : (aux_sym_192 α P).E * aux_decl_38 α = P.E := by rw [aux_sym_192, Matrix.mul_assoc, aux_eq_lem_10626 h, Matrix.mul_one]
theorem aux_lem_25298 (h : aux_sym_10430 D D d α) (c : d.Coprime p) : Eq P (aux_sym_192 α P) := ⟨d, c, α, h, rfl, rfl, aux_eq_lem_5829 h⟩
theorem aux_lem_833 (u : γ ∈ D.aux_sym_5807 M) (h : Q.y = aux_sym_79 (aux_sym_5088 γ) P.y ∧ Q.a = aux_sym_4055 p (aux_sym_5088 γ) * P.a ∧ Q.E * aux_decl_38 (aux_sym_5088 γ) = P.E) : Eq P Q :=
  ⟨1, Nat.coprime_one_left p, _, aux_lem_11085 u, h⟩
theorem eq_refl : Eq P P := ⟨1, Nat.coprime_one_left p, 1, aux_lem_5485, (aux_lem_7875 _).symm, by rw [aux_eq_lem_7028, one_mul], by rw [aux_eq_lem_8533, Matrix.mul_one]⟩
theorem aux_lem_8412 (h : Eq P Q) : Eq Q P := let ⟨d, c, _, k, h1, h2, h3⟩ := h; ⟨d, c, _, aux_lem_33225 k, by rw [h1, aux_eq_lem_1689 k],
  by rw [h2, ← mul_assoc, aux_eq_lem_12667 k, one_mul], by rw [← h3, Matrix.mul_assoc, aux_eq_lem_4216 k, Matrix.mul_one]⟩
theorem aux_lem_291 (h : Eq P Q) (h' : Eq Q T) : Eq P T := let ⟨_, c, _, k, h1, h2, h3⟩ := h; let ⟨_, c', _, k', g1, g2, aux_sym_8244⟩ := h'
  ⟨_, c'.mul_left c, _, aux_lem_5129 k' k, by rw [g1, h1, aux_lem_12298], by rw [g2, h2, aux_eq_lem_7517, mul_assoc], by
    rw [aux_eq_lem_12289, ← Matrix.mul_assoc, aux_sym_8244, h3]⟩
theorem aux_lem_11999 (h : Eq P Q) (θ) : Eq (P.aux_decl_212 θ) (Q.aux_decl_212 θ) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, (congrArg (· * θ) h2).trans (mul_assoc _ _ _), h3⟩
theorem aux_lem_30535 (h : Eq P Q) (g) : Eq (P.aux_sym_53 g) (Q.aux_sym_53 g) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, h2, (Matrix.mul_assoc _ _ _).trans (congrArg _ h3)⟩
theorem aux_lem_33461 (h : Eq P Q) (o : P.AuxNs149) : Q.AuxNs149 := let ⟨d, _, α, k, h1, h2, _⟩ := h
  ⟨h1 ▸ e.aux_sym_2926 d α _ k o.1, h2 ▸ aux_mem_lem_2510 (aux_mem_lem_2260 k) o.2⟩
theorem aux_sym_4737 {c z h} (t : Eq P Q) (u : aux_sym_6738 P c z h) : aux_sym_6738 Q c z h :=
  let ⟨u1, aux_sym_8753, T, aux_sym_10939, u4⟩ := u; ⟨u1, aux_lem_33461 t aux_sym_8753, T, aux_lem_291 (aux_lem_8412 t) aux_sym_10939, u4⟩
theorem aux_lem_29374 {h b} (t : Eq P Q) (u : aux_sym_7954 P h b) : aux_sym_7954 Q h b := let ⟨u1, c, z, aux_sym_8753, aux_sym_10939⟩ := u; ⟨u1, c, z, aux_sym_4737 t aux_sym_8753, aux_sym_10939⟩
variable (h3 : 3 < p)
include h3
theorem aux_decl_202 (i : auxDef_8790 e.w 𝒞 y) (u : γ ∈ D.aux_sym_5807 3) (f : y = aux_sym_79 (aux_sym_5088 γ) y) : aux_sym_5088 γ = 1 := aux_lem_30062 ((eq_of_prime_lem_114 aux_decl_168 h3 fun M l => of_prime_lem_170
  (aux_sym_10111 (dvd_mul_left M 3) (((e.aux_sym_9828.aux_sym_8097 M 0 l.2.2).1 y y (aux_lem_31002 i)).2 γ u (by
    rw [← aux_eq_lem_2869, ← f]; exact aux_lem_31002 i)).1) aux_decl_168).trans aux_eq_lem_7028.symm)
theorem aux_eq_lem_15347 (l : 3 ∣ L) (h : a.aux_sym_7508 x y E) (h' : a.aux_sym_7508 x y E') : E' = E := by
  obtain ⟨γ, u, t, rfl⟩ := (aux_sym_7477 h).1 h'
  rw [aux_decl_202 h3 (aux_sym_7285 h) (aux_sym_10111 l u) t, aux_eq_lem_8533, Matrix.mul_one]
theorem aux_eq_lem_2389 (l : 3 ∣ L) (o : Over a b η g α) (h : a.aux_sym_7508 x y E) :
    ∃ E', b.aux_sym_7508 (x.comp η) (aux_sym_79 α y) E' ∧ E' * aux_decl_38 α = (g.1.map x).map e.w.V.subtype * E := by
  obtain ⟨E₁, E', h1, h2, t⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, aux_eq_lem_15347 h3 l h h1] at t
  exact ⟨E', h2, t⟩
theorem aux_lem_15920 (l : 3 ∣ L) (o : Over a b η g 1) (h : a.aux_sym_7508 x y E) : b.aux_sym_7508 (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E', t, u⟩ := aux_eq_lem_2389 h3 l o h
  rwa [← u, aux_eq_lem_8533, Matrix.mul_one, ← aux_lem_7875 y]
theorem aux_lem_26411 (h : Eq P Q) (u : P.a ∈ aux_sym_8795 D p 3) (v : Q.a ∈ aux_sym_8795 D p 3) :
    ∃ γ ∈ D.aux_sym_5807 3, Q.y = aux_sym_79 (aux_sym_5088 γ) P.y ∧ Q.a = aux_sym_4055 p (aux_sym_5088 γ) * P.a ∧ Q.E * aux_decl_38 (aux_sym_5088 γ) = P.E := by
  obtain ⟨d, c, α, k, t⟩ := h
  obtain ⟨γ, w, rfl⟩ := aux_lem_24660 k c three_pos (aux_sym_10146 h3) (by
    have := aux_lem_15787 v (aux_lem_17792 h3 u); rwa [t.2.1, mul_assoc, aux_eq_lem_4967 h3 u.1, mul_one] at this)
  exact ⟨γ, w, t⟩
theorem aux_eq_lem_10663 {c z h} (t : aux_sym_6738 P c z h) (u : P.a ∈ aux_sym_8795 D p 3) : ∃ E, c.aux_sym_7508 z P.y E ∧ P.E = h * E := by
  obtain ⟨-, -, Q, t, v, E, o, w⟩ := t
  obtain ⟨γ, m, h1, -, h2⟩ := aux_lem_26411 h3 t u v
  exact ⟨_, aux_lem_25468 m (h1 ▸ o), by rw [← h2, w, Matrix.mul_assoc]⟩
theorem aux_lem_18183 {k k'} (h : k ∈ aux_sym_8795 D p 3) (h' : k' ∈ aux_sym_8795 D p 3) : normDef_41 M k k' ↔ k'⁻¹ * k ∈ aux_sym_8795 D p M :=
  have i := aux_lem_17792 h3 h'
  ⟨fun t => ⟨(aux_lem_15787 i h).1, aux_sym_2605.2 fun q => aux_eq_lem_16587 h3 h'.1 ▸ (aux_lem_8454 (norm_nonneg _)).aux_sym_828 (aux_sym_2605.1 t q) (norm_nonneg _)
    (aux_lem_12701 i) (aux_lem_12701 h'), (aux_lem_15787 i h).2.2⟩, fun t => aux_sym_2605.2 fun q => by
      have := (aux_lem_8454 (a := k') (norm_nonneg _)).aux_sym_828 (aux_sym_2605.1 t.2.1 q) (norm_nonneg _) (aux_lem_12701 h') aux_lem_23791
      rwa [← mul_assoc, aux_eq_lem_4967 h3 h'.1, one_mul, mul_one] at this⟩

end aux_sym_6671.aux_sym_4504.X
