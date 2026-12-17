import Proofs.NumberField.NumberFieldPadicMatrixEq3
import Proofs.Padic.PadicPolyMatrixEq12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_5898
open Matrix NumberField aux_sym_8460
open L (aux_sym_10576 aux_eq_lem_10312 aux_sym_8511)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)

theorem aux_sym_4293 {ι P V M : Type} [Fintype ι] [Fintype P] [SMul ℂ V] {S : Set M} {X : Set ℂ} {B : ℕ} (aux_sym_5058 : M → P → Prop) (f : M → ι → V)
    (hX : X.encard ≤ B) (a : ∀ A ∈ S, ∃ p, aux_sym_5058 A p) (b : ∀ A ∈ S, ∀ A' ∈ S, ∀ p, aux_sym_5058 A p → aux_sym_5058 A' p → ∀ i, ∃ χ ∈ X, f A i = χ • f A' i)
    (c : ∀ A ∈ S, ∀ A' ∈ S, f A = f A' → A = A') : S.encard ≤ (Fintype.card P * B ^ Fintype.card ι : ℕ) := by
  obtain rfl | ⟨A₀, h₀⟩ := S.eq_empty_or_nonempty
  · simp
  have : Nonempty S := ⟨⟨A₀, h₀⟩⟩
  choose p a using fun A : S => a A A.2
  choose χ m e using fun A : S => b A A.2 _ (p.invFun (p A)).2 (p A) (a A)
    ((congrArg (aux_sym_5058 _) (Function.invFun_eq ⟨A, rfl⟩)).mp (a _))
  have j : Function.Injective fun A : S => (p A, fun i => (⟨χ A i, m A i⟩ : X)) := fun A A' h => Subtype.ext (c A A.2 A' A'.2
    (funext fun i => by
      rw [e, e A', show p A = p A' from congrArg Prod.fst h, show χ A i = χ A' i from congrArg (fun x => (x.2 i).1) h]))
  have aux_sym_6232 := Set.finite_of_encard_le_coe hX
  have := aux_sym_6232.to_subtype
  have := Finite.of_injective _ j
  rw [← aux_sym_6232.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq] at hX
  rw [← S.toFinite.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective _ j).trans ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := ι)]
  gcongr
theorem aux_sym_373 {m c K N : ℕ} (h : m ≤ c) (p : 0 < N) :
    m ^ m * (K * (N * N).divisors.card ^ K) ^ m ≤ (2 * N.divisors.card) ^ ((c + 3 * K) * c) := by
  have t : 1 ≤ N.divisors.card := Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 p.ne'⟩
  have u : (N * N).divisors.card ≤ (2 * N.divisors.card) ^ 2 := by
    rw [Nat.divisors_mul]; exact Finset.card_mul_le.trans (by nlinarith)
  have v : ∀ a, a ≤ (2 * N.divisors.card) ^ a := fun a => (Nat.lt_pow_self (by omega)).le
  rw [← mul_pow, pow_mul, show c + 3 * K = c + (K + 2 * K) by ring, pow_add, pow_add, pow_mul _ 2]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul (h.trans (v c)) (Nat.mul_le_mul (v K) (Nat.pow_le_pow_left u K))) m).trans
    (Nat.pow_le_pow_right (by positivity) h)
theorem int {m M : ℕ} {h : Matrix (Fin m) (Fin m) ℚ} {H : Matrix (Fin m) (Fin m) ℤ} (z : H.map Int.cast = (M : ℚ) • h)
    {w : Fin m → ℂ} (aux_sym_6643 : w ≠ 0) {χ : ℂ} (e : h.map (Rat.cast : ℚ → ℂ) *ᵥ w = χ • w) : IsIntegral ℤ (M * χ) := by
  have : Submodule.span ℤ (Set.range w) ≤ (Submodule.span ℤ (Set.range w)).comap (LinearMap.mulLeft ℤ (M * χ)) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨H i, ?_⟩)
    rw [LinearMap.mulLeft_apply, mul_assoc, ← show _ = χ * w i from congrFun e i, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun z i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    rw [zsmul_eq_mul, this, mul_assoc, map_apply]
  exact isIntegral_of_smul_mem_submodule _ (fun b => aux_sym_6643 (funext fun i => Submodule.span_eq_bot.1 b _ (Set.mem_range_self i)))
    (Submodule.fg_span (Set.finite_range w)) _ this
open ComplexOrder in
theorem aux_sym_8293 {m : ℕ} {M κ : Matrix (Fin m) (Fin m) ℂ} (p : M.PosDef) {y w : Fin m → ℂ} {μ : ℂ} {r : ℝ} (e : κ *ᵥ w = μ • M *ᵥ w)
    (u : ‖μ‖ = 1) (o : star (y - w) ⬝ᵥ κ *ᵥ w = 0) (t : star y ⬝ᵥ M *ᵥ y = r) :
    ‖star y ⬝ᵥ κ *ᵥ w‖ ≤ r ∧ (star y ⬝ᵥ κ *ᵥ w = 0 → w = 0) := by
  obtain ⟨v, rfl⟩ : ∃ v, y = v + w := ⟨y - w, by simp⟩
  have u0 : μ ≠ 0 := norm_ne_zero_iff.1 (u.trans_ne one_ne_zero)
  rw [add_sub_cancel_right, e, dotProduct_smul, smul_eq_zero, or_iff_right u0] at o
  have o' : star w ⬝ᵥ M *ᵥ v = 0 := by
    rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, p.1.eq, o, star_zero]
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, o, o', add_zero, zero_add] at t
  rw [e, dotProduct_smul, star_add, add_dotProduct, o, zero_add, norm_smul, u, one_mul, smul_eq_zero, or_iff_right u0]
  refine ⟨Complex.real_le_real.1 ?_, fun z => by_contra fun aux_sym_6643 => (p.dotProduct_mulVec_pos aux_sym_6643).ne' z⟩
  rw [Complex.norm_of_nonneg' (p.posSemidef.dotProduct_mulVec_nonneg w), ← t]
  exact le_add_of_nonneg_left (p.posSemidef.dotProduct_mulVec_nonneg v)
theorem aux_sym_209 {m : ℕ} {K : Type} [Field K] {A : Matrix (Fin m) (Fin m) K} (h : IsNilpotent A) {c : K} {w : Fin m → K} (aux_sym_6643 : w ≠ 0)
    (e : A *ᵥ w = c • w) : c = 0 := by
  obtain ⟨k, h⟩ := h
  have : ∀ k, (A ^ k) *ᵥ w = c ^ k • w := fun k => by
    induction k with
    | zero => simp
    | succ k p => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, p, smul_smul, pow_succ']
  exact pow_eq_zero_iff'.1 ((smul_eq_zero.1 ((this k).symm.trans (by rw [h, zero_mulVec]))).resolve_right aux_sym_6643) |>.1
section
variable {n m : ℕ} {L : MatrixSumStruct n} {L₁ : MatrixSumStruct m} {K : Type} [Field K] {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) {a y : aux_sym_3583 n K}
  {e ε : aux_sym_5046 n K} {J B B' : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K}
theorem aux_sym_208 (W : Submodule K (aux_sym_3583 n K)) (p : y - ∑ k, R.π k *ᵥ y ∈ W) (q : ∀ k, R.π k *ᵥ y ≠ 0 → R.z k ∈ W) : y ∈ W := by
  rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y)]
  refine add_mem p (sum_mem fun k _ => ?_)
  obtain ⟨c, h⟩ := aux_eq_lem_3924 R k y
  by_cases z : R.π k *ᵥ y = 0
  · rw [z]; exact W.zero_mem
  · rw [← h]; exact W.smul_mem c (q k z)
theorem aux_decl_77 (t : a ∈ T) (k : Fin R.m) (y : aux_sym_3583 n K) : R.π k *ᵥ ad L K a *ᵥ y = R.α k a • R.π k *ᵥ y := by
  rw [mulVec_mulVec, aux_eq_lem_708 R k t, smul_mulVec]
theorem aux_sym_105 (k : Fin R.m) : R.α k (R.c k) = 2 := ((R.co k).2.2 k).1.trans (by rw [(R.co k).2.1]; norm_num)
theorem aux_sym_5578 (k : Fin R.m) : ad L K (R.z k) *ᵥ ad L K (R.z k) *ᵥ R.z (R.aux_sym_6568 k) = (-2 : K) • R.z k := by
  rw [aux_eq_lem_10312, ((R.aux_sym_7358 _ (R.co k).1).2 k).1, neg_smul, ← aux_sym_105 R k]; rfl
include R in
theorem aux_decl_677 (t : a ∈ T) (h : ad L K a *ᵥ y ∈ T) : ad L K a *ᵥ y = 0 :=
  aux_sym_208 R (LinearMap.ker (ad L K a).mulVecLin) ((R.aux_sym_7358 a t).1 _ (R.dec y).1) fun k z => show ad L K a *ᵥ R.z k = 0 by
    rw [((R.aux_sym_7358 a t).2 k).1, (smul_eq_zero.1 ((aux_decl_77 R t k y).symm.trans ((R.aux_sym_3763 k).2.2.2 _ h))).resolve_right z, zero_smul]
theorem card : R.m ≤ n := by
  have : LinearIndependent K R.z := Fintype.linearIndependent_iff.2 fun g h k => by
    have := congrArg (R.π k *ᵥ ·) h
    simp only [mulVec_sum, mulVec_smul, mulVec_zero] at this
    rw [Finset.sum_eq_single k (fun j _ w => by rw [(R.aux_sym_3763 j).2.2.1 k w.symm, smul_zero]) (by simp), (R.aux_sym_3763 k).2.1] at this
    exact (smul_eq_zero.1 this).resolve_right (R.aux_sym_3763 k).1
  simpa using this.fintype_card_le_finrank
def aux_sym_10607 (e : aux_sym_5046 n K) : Prop := (∀ s ∈ T, e *ᵥ s ∈ T) ∧ ∀ k, e *ᵥ R.z k = R.z k ∨ e *ᵥ R.z k = 0
theorem aux_sym_41 (h : aux_sym_10607 R e) (W : Submodule K (aux_sym_3583 n K)) (p : ∀ s ∈ T, s ∈ W) (q : ∀ k, e *ᵥ R.z k = R.z k → R.z k ∈ W) (y : aux_sym_3583 n K) :
    e *ᵥ y ∈ W := aux_sym_208 R (W.comap e.mulVecLin) (p _ (h.1 _ (R.dec y).1)) fun k _ => show e *ᵥ R.z k ∈ W by
  obtain w | w := h.2 k <;> rw [w]
  exacts [q k w, W.zero_mem]
theorem aux_eq_lem_15793 (s : aux_sym_10453 L e) (z : aux_sym_10607 R e) (h : ∀ a b, B *ᵥ ad L K a *ᵥ b = ad L₁ K (B *ᵥ a) *ᵥ B *ᵥ b)
    (h' : ∀ a b, B' *ᵥ ad L K a *ᵥ b = ad L₁ K (B' *ᵥ a) *ᵥ B' *ᵥ b) (q : ∀ k, (B * e) *ᵥ R.z k = (B' * e) *ᵥ R.z k) :
    B * e = B' * e := by
  let W := LinearMap.eqLocus B.mulVecLin B'.mulVecLin
  have u : ∀ k, e *ᵥ R.z k = R.z k → B *ᵥ R.z k = B' *ᵥ R.z k := fun k w => by simpa only [← mulVec_mulVec, w] using q k
  have aux_sym_4960 : ∀ a b, ad L K a *ᵥ b ∈ W → ad L K b *ᵥ a ∈ W := fun a b p => by rw [aux_eq_lem_10312]; exact neg_mem p
  have s0 : ∀ a ∈ T, ∀ k, e *ᵥ R.z k = R.z k → ad L K a *ᵥ R.z k ∈ W := fun a t k w => by
    rw [((R.aux_sym_7358 a t).2 k).1]; exact W.smul_mem _ (u k w)
  have i : ∀ a, (∀ b ∈ T, ad L K a *ᵥ b ∈ W) → (∀ k, e *ᵥ R.z k = R.z k → ad L K a *ᵥ R.z k ∈ W) → ∀ b, ad L K a *ᵥ e *ᵥ b ∈ W :=
    fun a => aux_sym_41 R z (W.comap (ad L K a).mulVecLin)
  have f : ∀ a b, ad L K (e *ᵥ a) *ᵥ e *ᵥ b ∈ LinearMap.range e.mulVecLin ⊓ W := fun a b => ⟨⟨ad L K (e *ᵥ a) *ᵥ b, by
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, s.2.2.1 _ (by rw [mulVec_mulVec, s.1])]⟩, i _
    (fun b t => aux_sym_4960 _ _ (i b (fun c w => by rw [(R.aux_sym_7358 b t).1 c w]; exact W.zero_mem) (s0 b t) a))
    (fun k w => aux_sym_4960 _ _ (i _ (fun b t => aux_sym_4960 _ _ (s0 b t k w)) (fun j w' => (h _ _).trans (by
      rw [u k w, u j w']; exact (h' _ _).symm)) a)) b⟩
  obtain w | w := s.2.2.2.2 (_ ⊓ W) inf_le_left fun a y ⟨⟨b, t⟩, _⟩ => t ▸ f a b
  · obtain ⟨a, t⟩ := s.2.2.2.1
    exact (t (aux_eq_lem_4159 fun b => by rw [← mulVec_mulVec, zero_mulVec]; exact w.le (f a b))).elim
  · exact aux_eq_lem_4159 fun b => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (w.ge ⟨b, rfl⟩).2
section
variable (p : aux_sym_3377 L L₁ J J' ε)
include p
theorem aux_sym_6436 (y w : aux_sym_3583 m K) : J' *ᵥ ad L₁ K y *ᵥ w = ad L K (J' *ᵥ y) *ᵥ J' *ᵥ w := by rw [mulVec_mulVec, p.aux_eq_lem_15149, mulVec_mulVec]
theorem aux_sym_10170 (y : aux_sym_3583 m K) (a : aux_sym_3583 n K) : ad L₁ K y *ᵥ J *ᵥ a = J *ᵥ ad L K (J' *ᵥ y) *ᵥ a := by
  rw [mulVec_mulVec, ← p.aux_eq_lem_959, mulVec_mulVec]
theorem aux_sym_10163 (a b : aux_sym_3583 n K) : J *ᵥ ad L K a *ᵥ b = ad L₁ K (J *ᵥ a) *ᵥ J *ᵥ b := by
  rw [aux_sym_10170 p, mulVec_mulVec a, p.a, aux_eq_lem_1350 p.e, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, p.b]
theorem aux_eq_lem_8698 (a : aux_sym_3583 n K) (w : aux_sym_3583 m K) : J' *ᵥ ad L₁ K (J *ᵥ a) *ᵥ w = ad L K a *ᵥ J' *ᵥ w := by
  rw [aux_sym_6436 p, mulVec_mulVec a, p.a, aux_eq_lem_1350 p.e, p.e, ← mulVec_mulVec, mulVec_mulVec w ε, p.c]
theorem aux_sym_7353 (a : aux_sym_3583 n K) (w : aux_sym_3583 m K) : (J *ᵥ a) ⬝ᵥ aux_sym_9261 L₁ K *ᵥ w = a ⬝ᵥ aux_sym_9261 L K *ᵥ J' *ᵥ w := by
  rw [mulVec_mulVec, ← p.aux_sym_9261, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
end
variable [CharZero K]
theorem aux_sym_5312 (h : ∀ s ∈ T, ∃ c : K, ad L K s *ᵥ y = c • y) : y ∈ T ∨ ∃ j, ∃ c : K, c • R.z j = y := by
  have u : ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, ad L K s *ᵥ y = R.α k s • y := fun k z s t => by
    obtain ⟨c, h⟩ := h s t
    have := aux_decl_77 R t k y
    rw [h, mulVec_smul] at this
    rw [h, show c = R.α k s from smul_left_injective K z this]
  by_cases z : ∀ k, R.π k *ᵥ y = 0
  · exact .inl (aux_sym_208 R T (R.dec y).1 fun k h => (h (z k)).elim)
  obtain ⟨j, z⟩ := not_forall.1 z
  have aux_sym_3129 : y ≠ 0 := fun h => z (by rw [h, mulVec_zero])
  have s : ∑ k, R.π k *ᵥ y = R.π j *ᵥ y := Finset.sum_eq_single j (fun k _ h => by_contra fun w => h (R.inj _ _ fun s t =>
    smul_left_injective K aux_sym_3129 ((u k w s t).symm.trans (u j z s t)))) (by simp)
  have t : R.c j ∈ T := (R.co j).1
  have := (R.aux_sym_7358 _ t).1 _ (R.dec y).1
  rw [s, mulVec_sub, u j z _ t, mulVec_mulVec, aux_eq_lem_2685 R j t, smul_mulVec, ← smul_sub, aux_sym_105, smul_eq_zero, sub_eq_zero] at this
  exact .inr ⟨j, (aux_eq_lem_3924 R j y).imp fun c h => h.trans (this.resolve_left two_ne_zero).symm⟩
theorem aux_sym_5058 (p : aux_sym_3377 L L₁ J J' ε) {g g' : aux_sym_5046 m K} (h : aux_sym_10576 L₁ g') (i : g' * g = 1) (c : J * J' * g' = g' * (J * J'))
    (q : ∀ j, ad L K (R.z j) * e ≠ 0 → ∀ a ∈ T, (R.π j * J' * g * J) *ᵥ a = 0) (k : Fin R.m) (w : e *ᵥ R.z k = R.z k) :
    ∃ j, ∃ c : K, g' *ᵥ J *ᵥ R.z k = c • J *ᵥ R.z j := by
  have aux_sym_7256 : J *ᵥ J' *ᵥ g' *ᵥ J *ᵥ R.z k = g' *ᵥ J *ᵥ R.z k := by
    rw [mulVec_mulVec, mulVec_mulVec, c, ← mulVec_mulVec, mulVec_mulVec _ (J * J'), Matrix.mul_assoc, p.a, p.b]
  obtain t | ⟨j, c, t⟩ := aux_sym_5312 R (y := J' *ᵥ g' *ᵥ J *ᵥ R.z k) fun s t => by
    have : ad L K (R.z k) *ᵥ J' *ᵥ g *ᵥ J *ᵥ s ∈ Submodule.span K {R.z k} :=
      aux_sym_208 R ((Submodule.span K {R.z k}).comap (ad L K (R.z k)).mulVecLin) (by
        rw [Submodule.mem_comap, mulVecLin_apply, aux_eq_lem_10312, ((R.aux_sym_7358 _ (R.dec _).1).2 k).1]
        exact neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))) fun j z => by
        have : ad L K (R.z j) * e = 0 := by_contra fun o => z (by simpa only [← mulVec_mulVec] using q j o s t)
        have : ad L K (R.z j) *ᵥ R.z k = 0 := by rw [← w, mulVec_mulVec, this, zero_mulVec]
        rw [Submodule.mem_comap, mulVecLin_apply, aux_eq_lem_10312, this, neg_zero]; exact zero_mem _
    obtain ⟨c, u⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨-c, by rw [← aux_eq_lem_8698 p, show J *ᵥ s = g' *ᵥ g *ᵥ J *ᵥ s by rw [mulVec_mulVec, i, one_mulVec], ← h.aux_sym_1028, aux_sym_10170 p, aux_eq_lem_10312, ← u,
      ← neg_smul, mulVec_smul, mulVec_smul, mulVec_smul]⟩
  · have := congrArg (J' *ᵥ g' *ᵥ J *ᵥ ·) (aux_sym_5578 R k)
    simp only [aux_sym_10163 p, h.aux_sym_1028, aux_sym_6436 p, mulVec_smul] at this
    rw [aux_decl_677 R t (this ▸ T.smul_mem _ t), eq_comm, smul_eq_zero] at this
    exact ⟨k, 0, by rw [← aux_sym_7256, this.resolve_left (by norm_num), mulVec_zero, zero_smul]⟩
  · exact ⟨j, c, by rw [← aux_sym_7256, ← t, mulVec_smul]⟩
end

abbrev aux_sym_4629 : ℂ ≃+* ℂ := starRingAut
def AuxStruct23 (F : AuxStruct297) : Prop := ∀ σ : ℂ ≃+* ℂ, ∀ z ∈ F, σ (star z) = star (σ z)
theorem AuxStruct23.aux_decl_213 {F F' : AuxStruct297} (a : AuxStruct23 F) (b : AuxStruct23 F') : AuxStruct23 (F ⊔ F') := fun σ =>
  sup_le (c := ((σ.toRingHom.comp (starRingEnd ℂ)).eqLocusField ((starRingEnd ℂ).comp σ.toRingHom)).toIntermediateField
    fun q => by simp) (a σ) (b σ)
theorem aux_decl_130 {F : AuxStruct297} {a b : Type} [Fintype b] {A : Matrix a b ℂ} {w : b → ℂ} (p : matrixComplexDef_135 F A) (q : ∀ i, w i ∈ F) (i : a) :
    (A *ᵥ w) i ∈ F := sum_mem fun j _ => mul_mem (p i j) (q j)
theorem aux_sym_7358 {m M : ℕ} {L : MatrixSumStruct m} {F : AuxStruct297} (st : AuxStruct23 F) {h : aux_sym_5046 m ℚ} {H : aux_sym_5046 m ℤ} (z : aux_sym_7836.aux_sym_3395 H = (M : ℚ) • h) (a : aux_sym_10576 L (aux_sym_9701 h))
    {w : aux_sym_3583 m ℂ} (aux_sym_6643 : w ≠ 0) (aux_sym_5996 : ∀ i, w i ∈ F) {μ χ : ℂ} (aux_sym_3731 : μ ≠ 0) (aux_sym_551 : χ ≠ 0)
    (b : ad L ℂ w *ᵥ ad L ℂ w *ᵥ (aux_sym_4629 ∘ w) = μ • w) (e : aux_sym_9701 h *ᵥ w = χ • w) :
    χ ∈ F ∧ IsIntegral ℤ (M * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1 := by
  obtain ⟨k, aux_sym_8840⟩ := Function.ne_iff.1 aux_sym_6643
  have f : χ ∈ F := by
    rw [eq_div_of_mul_eq aux_sym_8840 (show χ * w k = _ from (congrFun e k).symm)]
    exact div_mem (aux_decl_130 (fun i j => SubfieldClass.ratCast_mem F _) aux_sym_5996 k) (aux_sym_5996 k)
  have e' := eq_of_matrix_lem_783 aux_sym_4629 (aux_sym_9701 h) w
  rw [e, eq_of_matrix_lem_109, aux_sym_4990.aux_eq_lem_15398] at e'
  have := a.aux_sym_1028 w (ad L ℂ w *ᵥ (aux_sym_4629 ∘ w))
  rw [b, a.aux_sym_1028, mulVec_smul, e, ← e'] at this
  simp only [aux_sym_8511, smul_mulVec, mulVec_smul, b, smul_smul] at this
  have h : χ * aux_sym_4629 χ = 1 := mul_left_cancel₀ (mul_ne_zero aux_sym_3731 aux_sym_551) (by linear_combination -smul_left_injective ℂ aux_sym_6643 this)
  refine ⟨f, int z aux_sym_6643 e, fun σ => ?_⟩
  have := congrArg (‖σ ·‖) h
  simp only [map_mul, starRingAut_apply, st σ χ f, norm_mul, norm_star, map_one, norm_one] at this
  nlinarith [norm_nonneg (σ χ)]
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q : ℕ} (s : AuxNs2662 i c q)
theorem aux_sym_3994 (aux_sym_8633 : aux_sym_4436) : aux_sym_10607 s.R' i.e :=
  have := (aux_sym_8633 _ _ _ _ _ _ s.R' _ _ _ (L.det_ne_zero_lem_7 D.mem) (L.det_ne_zero_lem_7 D'.mem) s.aux_sym_5284.2.2.1 s.aux_sym_5284.2.2.2.2.1).2.2
  ⟨this.1, fun k => (this.2 k).1⟩
theorem aux_decl_204 : FiniteDimensional ℚ ↥(s.L ⊔ s.L' ⊔ i.F) :=
  have := s.aux_sym_638.1.pt.2.2.1
  have := s.aux_sym_638.2.1.pt.2.2.1
  have := s.fl.1.1
  inferInstance
theorem aux_sym_212 : AuxStruct23 (s.L ⊔ s.L' ⊔ i.F) := .aux_decl_213 (.aux_decl_213 (fun σ z m => (s.aux_sym_638.1.pt.2.2.2.2 σ z m).2) fun σ z m => (s.aux_sym_638.2.1.pt.2.2.2.2 σ z m).2)
  fun σ z m => by rw [(s.fl.1.2 z m σ).2, (s.fl.1.2 _ (s.fl.1.2 z m σ).1 σ).2]
include s in
theorem aux_sym_152 {a b : Type} {A : Matrix a b ℂ} (h : matrixComplexDef_135 i.F A) (σ : ℂ ≃+* ℂ) : (A.map σ).map aux_sym_4629 = A.map σ :=
  Matrix.ext fun a b => (s.fl.1.2 _ (s.fl.1.2 _ (h a b) σ).1 σ).2
end aux_sym_6671.aux_sym_6929.aux_sym_5898
