import Proofs.Matrix.MatrixDetZmodIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix aux_sym_6671.AuxNs6498
open L (aux_eq_lem_10312 aux_eq_lem_11692 eq_of_matrix_lem_481 aux_eq_lem_15563)
namespace aux_sym_8729
variable {D : AuxStruct54} {C : D.AuxNs171} {d M N n : ℕ} {α β β' : aux_sym_5046 D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' x x' : aux_sym_3583 D.n ℝ} {u v : ℕ → aux_sym_5046 D.n ℤ}
def r (N : ℕ) : aux_sym_5046 n ℤ →+* aux_sym_5046 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
def aux_sym_9299 (N : ℕ) (a : aux_sym_3583 n ℤ) : aux_sym_3583 n (ZMod N) := fun i => a i
theorem aux_lem_1067 {A B : aux_sym_5046 n ℤ} : aux_sym_2711 N A B ↔ r N A = r N B :=
  (forall₂_congr fun _ _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans Matrix.ext_iff
theorem aux_iff_lem_1255 {a b : aux_sym_3583 n ℤ} : (∀ i, (N : ℤ) ∣ (a - b) i) ↔ aux_sym_9299 N a = aux_sym_9299 N b :=
  (forall_congr' fun _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans funext_iff.symm
theorem aux_eq_lem_8492 (A : aux_sym_5046 n ℤ) (a : aux_sym_3583 n ℤ) : aux_sym_9299 N (A *ᵥ a) = r N A *ᵥ aux_sym_9299 N a := funext fun i => (Int.castRingHom _).map_mulVec A a i
theorem aux_eq_zero_lem_329 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h (a.natAbs + 1) (Nat.succ_pos _)) (by rw [Int.natAbs_natCast]; omega)
theorem aux_lem_30131 {A B : aux_sym_5046 n ℤ} (h : ∀ N, 0 < N → r N A = r N B) : A = B :=
  Matrix.ext fun i j => sub_eq_zero.1 (aux_eq_zero_lem_329 fun N p => aux_lem_1067.2 (h N p) i j)
theorem aux_decl_130 (m : C.AuxNs1714 σ y y' u) : ∃ u', C.AuxNs1714 σ.symm y' y u' ∧ ∀ N, 0 < N → r N (u' N) * r N (u N) = 1 ∧ r N (u N) * r N (u' N) = 1 :=
  (C.inv _ _ _ _ m).imp fun _ h => ⟨h.1, fun N p => by
    have := aux_lem_1067.1 (h.2 N p)
    rw [map_mul, map_one] at this
    exact ⟨this, mul_eq_one_comm.1 this⟩⟩
theorem eq_of_zmod_lem_216 (m : C.AuxNs1714 σ y y' u) (p : 0 < N) {A B : aux_sym_5046 D.n (ZMod N)} (h : A * r N (u N) = B * r N (u N)) : A = B := by
  obtain ⟨u', -, i⟩ := aux_decl_130 m
  rw [← mul_one A, ← (i N p).2, ← mul_assoc, h, mul_assoc, (i N p).2, mul_one]
theorem aux_decl_44 {τ} (m : C.AuxNs1714 σ y y' u) (m' : C.AuxNs1714 τ x x' v) (p : 0 < N) (l : M ∣ N) (c : aux_sym_2711 N (u N) (v N)) : aux_sym_2711 M (u M) (v M) :=
  aux_lem_30736 (aux_lem_22748 m p l) (aux_lem_30736 (aux_sym_9260 l c) (aux_lem_4726 (aux_lem_22748 m' p l)))
theorem aux_sym_243 {e : ℕ} {A A₀ : aux_sym_5046 D.n ℤ} (a : aux_sym_3395 A = (d : ℚ) • α) (a₀ : aux_sym_3395 A₀ = (e : ℚ) • α) : (e : ℤ) • A = (d : ℤ) • A₀ :=
  aux_lem_3805 (by rw [aux_eq_lem_4995, aux_eq_lem_4995, a, a₀, smul_comm])
variable (m : C.AuxNs1714 σ y y' u) {A B : aux_sym_5046 D.n ℤ}
include m
theorem aux_eq_lem_247 (l : aux_sym_5838 u v α β) (a : aux_sym_3395 A = (d : ℚ) • α) : ∃ B, aux_sym_3395 B = (d : ℚ) • β := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  obtain ⟨X, h⟩ := aux_lem_24915.1 (aux_lem_1067.2 (eq_of_zmod_lem_216 m p (A := r e ((d : ℤ) • B₀)) (B := r e 0) (by
    rw [← map_mul, smul_mul_assoc, map_zsmul, ← aux_lem_1067.1 (l e p), ← map_zsmul, ← mul_smul_comm, ← aux_sym_243 a a₀, mul_smul_comm, ← map_mul,
      zero_mul]
    exact aux_lem_1067.1 (aux_lem_24915.2 ⟨_, (zero_add _).symm⟩))))
  exact ⟨X, aux_decl_336 (K := ℚ) p (by rw [← aux_eq_lem_4995, ← zero_add ((e : ℤ) • X), ← h, aux_eq_lem_4995, show aux_sym_3395 B₀ = _ from b₀, smul_comm])⟩
theorem aux_eq_lem_9811 (m' : C.AuxNs1714 σ x x' v) (l : aux_sym_5838 u v α β) (a : aux_sym_3395 A = (d : ℚ) • α) (b : aux_sym_3395 B = (d : ℚ) • β) (M : ℕ) (q : 0 < M) :
    r M (v M) * r M A = r M B * r M (u M) := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  have t := mul_pos q p
  have k : aux_sym_2711 (M * e) ((e : ℤ) • (v (M * e) * A)) ((e : ℤ) • (B * u (M * e))) := aux_lem_1067.2 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, aux_sym_243 a a₀, aux_sym_243 b b₀, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul, aux_lem_1067.1 (l _ t)])
  rw [aux_lem_1067.1 (aux_lem_22748 m t (dvd_mul_right M e)), aux_lem_1067.1 (aux_lem_22748 m' t (dvd_mul_right M e)), ← map_mul, ← map_mul]
  refine aux_lem_1067.1 fun i j => Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 p.ne') ?_
  have := k i j
  rwa [← smul_sub, Nat.cast_mul, mul_comm] at this
theorem aux_lem_7212 (fn : auxDef_5492) (h : aux_sym_10430 D D d α) (m' : C.AuxNs1714 σ (aux_sym_79 α y) x' v) : ∃ β, aux_sym_10430 D D d β ∧ aux_sym_5838 u v α β ∧ x' = aux_sym_79 β y' := by
  obtain ⟨p, -, -, hi, ⟨A, a⟩, A', a'⟩ := aux_iff_lem_2089.1 h
  obtain ⟨β, aux_sym_8407, l, e⟩ := fn D D C C σ α y y' x' u v h.2.1 m m'
  obtain ⟨β', aux_sym_6691, l', -⟩ := fn D D C C σ α⁻¹ _ x' y' v u hi m' (show C.AuxNs1714 σ (aux_sym_79 α⁻¹ (aux_sym_79 α y)) y' u by rwa [← aux_lem_12298, aux_eq_lem_14076 h, aux_lem_7875])
  obtain ⟨B, b⟩ := aux_eq_lem_247 m l a
  obtain ⟨B', b'⟩ := aux_eq_lem_247 m' l' a'
  have k : A' * A = (d : ℤ) • (d : ℤ) • 1 := aux_lem_3805 (by rw [aux_eq_lem_7136, aux_eq_lem_4995, aux_eq_lem_4995, a, a', smul_mul_assoc, mul_smul_comm, aux_eq_lem_14076 h, aux_sym_1308])
  have i : β' * β = 1 := aux_decl_336 (K := ℚ) p (aux_decl_336 (K := ℚ) p (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← b, ← b', ← aux_eq_lem_7136, ← aux_sym_1308, ← aux_eq_lem_4995, ← aux_eq_lem_4995]
    refine congrArg _ (aux_lem_30131 fun N q => eq_of_zmod_lem_216 m q ?_)
    rw [map_mul, mul_assoc, ← aux_eq_lem_9811 m m' l a b N q, ← mul_assoc, ← aux_eq_lem_9811 m' m l' a' b' N q, mul_assoc, ← map_mul, k]
    simp only [map_zsmul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]))
  exact ⟨β, ⟨p, aux_sym_8407, β', aux_sym_6691, i, mul_eq_one_comm.1 i, fun i j => ⟨aux_sym_10118.2 ⟨B, b⟩ i j, aux_sym_10118.2 ⟨B', b'⟩ j i⟩⟩, l, e⟩
omit m
theorem aux_sym_1588 (h : aux_sym_10430 D D d α) {a : aux_sym_3583 D.n ℚ} (c : ∀ x ∈ D.X, aux_sym_2902.aux_sym_8701 D x a) : ∀ x ∈ D.X, aux_sym_2902.aux_sym_8701 D x (α *ᵥ a) := fun x m => by
  have e : x = aux_sym_4062 α *ᵥ aux_sym_79 α⁻¹ x := show x = aux_sym_79 α (aux_sym_79 α⁻¹ x) by rw [← aux_lem_12298, aux_eq_lem_8832 h, aux_lem_7875]
  have k := c _ (aux_mem_lem_1993 (aux_lem_33225 h) m)
  rw [aux_sym_2902.aux_sym_8701, aux_eq_lem_10312, aux_eq_lem_11692, neg_eq_zero] at k ⊢
  rw [e, mulVec_mulVec, ← aux_eq_lem_15563, ← h.2.1.1, aux_eq_lem_15563, ← mulVec_mulVec, k, mulVec_zero]
theorem aux_lem_1848 (c : ℚ) {a : aux_sym_3583 D.n ℚ} (h : aux_sym_2902.aux_sym_8701 D x a) : aux_sym_2902.aux_sym_8701 D x (c • a) := by
  rw [aux_sym_2902.aux_sym_8701, show aux_sym_8218 (c • a) = (c : ℝ) • aux_sym_8218 a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, h, smul_zero]
theorem aux_eq_lem_11509 (A : aux_sym_5046 n ℤ) (a : aux_sym_3583 n ℤ) : aux_sym_7755 (A *ᵥ a) = aux_sym_3395 A *ᵥ aux_sym_7755 a := funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem den {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℚ) : ∃ e : ℕ, 0 < e ∧ ∃ A : Matrix ι κ ℤ, ∀ i j, (A i j : ℚ) = e * a i j :=
  ⟨a.den, Nat.pos_of_ne_zero a.den_ne_zero, a.num, fun i j => by
    rw [← a.num_div_den i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 a.den_ne_zero)]⟩
end aux_sym_8729
open aux_sym_8729
theorem aux_sym_8472 (fn : auxDef_5492) : auxDef_5913 := fun D C σ d α y y' u h m => by
  obtain ⟨A, a⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
  refine ⟨fun _ _ => aux_lem_7212 m fn h, fun y'' y₁ v β m' l => ?_, fun β A B w M h' a b l aux_sym_10146 c => ?_⟩
  · obtain ⟨B, b⟩ := aux_eq_lem_247 m l a
    have k := aux_eq_lem_9811 m m' l a b
    refine ⟨fun β' l' => ?_, fun x c => ?_, fun p j M e _ q c c' => ?_, fun A B a b M q => aux_lem_1067.2 (by
      rw [map_mul, map_mul, aux_eq_lem_9811 m m' l a b M q])⟩
    · obtain ⟨B', b'⟩ := aux_eq_lem_247 m l' a
      exact aux_decl_336 (K := ℚ) h.1 (by rw [← b, ← b', aux_lem_30131 fun N q => eq_of_zmod_lem_216 m q ((k N q).symm.trans (aux_eq_lem_9811 m m' l' a b' N q))])
    · obtain ⟨e, p, X, hx⟩ := den (of fun _ : Unit => x)
      have hx : aux_sym_7755 (X ()) = (e : ℚ) • x := funext (hx ())
      have : B *ᵥ X () = A *ᵥ X () := funext fun i => sub_eq_zero.1 (aux_eq_zero_lem_329 fun N q => aux_iff_lem_1255.2 ?_ i)
      · refine aux_decl_336 (K := ℚ) p (aux_decl_336 (K := ℚ) h.1 ?_)
        rw [← mulVec_smul β, ← mulVec_smul α, ← smul_mulVec, ← smul_mulVec, ← hx, ← a, ← b, ← aux_eq_lem_11509, ← aux_eq_lem_11509, this]
      have aux_sym_5336 := aux_iff_lem_1255.1 (((C.wf _ _ _ _ m).2.2.2.2 N q (X ())).2 fun z t => hx ▸ aux_lem_1848 e (c z t))
      have aux_sym_5555 := aux_iff_lem_1255.1 (((C.wf _ _ _ _ m').2.2.2.2 N q (A *ᵥ X ())).2 fun z t => by
        rw [aux_eq_lem_11509, a, hx, smul_mulVec, mulVec_smul]
        exact aux_lem_1848 _ (aux_lem_1848 _ (aux_sym_1588 h c z t)))
      rw [← aux_sym_5555, aux_eq_lem_8492, aux_eq_lem_8492, aux_eq_lem_8492, mulVec_mulVec, k N q, ← mulVec_mulVec, ← aux_eq_lem_8492 (u N), aux_sym_5336]
    · have := k M q
      rw [aux_lem_1067.1 c, aux_lem_1067.1 c', map_one, one_mul, mul_one] at this
      obtain ⟨X, t⟩ := aux_lem_24915.1 (aux_lem_1067.2 this.symm)
      exact ⟨j, X, by rw [← Nat.cast_pow, ← e, smul_sub, ← a, ← b, t, aux_eq_lem_3650, aux_eq_lem_4995, add_sub_cancel_left]⟩
  · obtain ⟨x', v, m', -⟩ := aux_exists_lem_121 m three_pos dvd_rfl (aux_mem_lem_1993 h (C.wf _ _ _ _ m).1)
    obtain ⟨β₁, h₁, l₁, rfl⟩ := aux_lem_7212 m fn h m'
    obtain ⟨B₁, b₁⟩ := aux_eq_lem_247 m l₁ a
    obtain ⟨v', mv, i⟩ := aux_decl_130 m'
    have t := mul_pos l.1 (pow_pos h.1 2)
    obtain ⟨G, g, cG⟩ := aux_decl_310 (M := M) (W := w * v' (M * d ^ 2)) h₁ b b₁ (aux_lem_1067.2 (eq_of_zmod_lem_216 m t (by
      rw [← map_mul, ← aux_lem_1067.1 c, map_mul, map_mul, map_mul, mul_assoc, ← aux_eq_lem_9811 m m' l₁ a b₁ _ t, mul_assoc, ← mul_assoc (r _ (v' _)),
        (i _ t).1, one_mul])))
    obtain ⟨γ, aux_sym_8244, rfl⟩ := aux_lem_24660 (M := 3) (aux_lem_5129 h' (aux_lem_33225 h₁)) g (aux_lem_30736 (aux_sym_9260 l.2 cG) (one_mul (1 : aux_sym_5046 D.n ℤ) ▸ aux_lem_7282 aux_sym_10146
      (aux_lem_30736 (aux_lem_4726 (aux_lem_22748 mv t (l.2.mul_right _))) (C.wf _ _ _ _ mv).2.2.1)))
    have e : aux_sym_3395 γ.1 * β₁ = β := by rw [g, mul_assoc, aux_eq_lem_14076 h₁, mul_one]
    refine ⟨fun N => γ.1 * v N, ?_, ⟨d, A, B, h.1, a, b, fun N q => aux_lem_1067.2 ?_⟩, aux_lem_1067.2 ?_⟩
    · rw [← e, aux_lem_12298, aux_eq_lem_2869]
      exact aux_lem_331 m' aux_sym_8244
    · rw [map_mul, map_mul, mul_assoc, aux_eq_lem_9811 m m' l₁ a b₁ N q, ← mul_assoc, ← map_mul, ← map_mul,
        show γ.1 * B₁ = B from aux_lem_3805 (by rw [aux_eq_lem_7136, b₁, b, mul_smul_comm, e])]
    · rw [map_mul, aux_lem_1067.1 cG, map_mul, ← aux_lem_1067.1 (aux_lem_22748 mv t (dvd_mul_right _ _)), mul_assoc, (i M l.1).1, mul_one]
end aux_sym_6671.aux_sym_2206
