import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs5258
open Matrix

theorem aux_sym_10904 {G : Type} [AddCommGroup G] (A B : AddSubgroup G) (X : ℕ)
    (h : ∀ g ∈ A, ∃ N, 0 < N ∧ N ≤ X ∧ N • g ∈ B) : ∃ N, 0 < N ∧ N ≤ X ∧ ∀ g ∈ A, N • g ∈ B := by
  let Q := A.map (QuotientAddGroup.mk' B)
  have k : ∀ q : Q, ∃ N, 0 < N ∧ N ≤ X ∧ N • q = 0 := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨N, p, l, m⟩ := h g hg
    refine ⟨N, p, l, Subtype.ext ?_⟩
    have : (QuotientAddGroup.mk' B) (N • g) = 0 := (QuotientAddGroup.eq_zero_iff _).2 m
    rw [map_nsmul] at this
    exact this
  have e : AddMonoid.ExponentExists Q := ⟨X.factorial, X.factorial_pos, fun q => by
    obtain ⟨N, p, l, m⟩ := k q
    obtain ⟨c, hc⟩ := Nat.dvd_factorial p l
    rw [hc, mul_comm, mul_smul, m, smul_zero]⟩
  obtain ⟨q, hq⟩ := AddMonoid.exists_addOrderOf_eq_exponent e
  obtain ⟨N, p, l, m⟩ := k q
  refine ⟨AddMonoid.exponent Q, e.exponent_pos, ?_, fun g hg => ?_⟩
  · rw [← hq]; exact (addOrderOf_le_of_nsmul_eq_zero p m).trans l
  · have := congrArg Subtype.val (AddMonoid.exponent_nsmul_eq_zero (⟨_, g, hg, rfl⟩ : Q))
    have t : (QuotientAddGroup.mk' B) (AddMonoid.exponent Q • g) = 0 := by rw [map_nsmul]; exact this
    exact (QuotientAddGroup.eq_zero_iff _).1 t

theorem aux_sym_4795 {M : Type} [AddCommGroup M] (U : AddSubgroup M) (sat : ∀ (m : ℕ) a, 0 < m → m • a ∈ U → a ∈ U)
    (P : ℕ+ → AddSubgroup M) (lift : ∀ n m f, f ∈ P n → (m : ℕ) • f ∈ P (n * m)) (X : ℕ)
    (h : ∀ n, ∀ f ∈ P n, ∃ N, 0 < N ∧ N ≤ X ∧ ∃ c, N • f - (n : ℕ) • c ∈ U) :
    ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n, ∀ f ∈ P n, ∃ c, N • f - (n : ℕ) • c ∈ U := by
  by_contra k
  push Not at k
  choose! n f hf hn using k
  let B : ℕ+ → AddSubgroup M := fun n =>
    { carrier := {f | ∃ c, f - (n : ℕ) • c ∈ U}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        refine ⟨c + d, ?_⟩
        convert U.add_mem hc hd using 1
        rw [smul_add]; abel
      neg_mem' := by
        rintro a ⟨c, hc⟩
        refine ⟨-c, ?_⟩
        convert U.neg_mem hc using 1
        rw [smul_neg]; abel }
  obtain ⟨N, p, l, m⟩ := aux_sym_10904 (P (∏ N ∈ Finset.range (X + 1), n N)) (B _) X (h _)
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem n (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  rw [ht] at m
  obtain ⟨c, hc⟩ := m _ (lift _ t _ (hf N p l))
  refine hn N p l c (sat t _ t.2 ?_)
  convert hc using 1
  rw [smul_sub, smul_comm, PNat.mul_coe, mul_comm, mul_smul]

variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def ev (n : ℕ+) : aux_sym_6885 →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp aux_sym_6885.subtype

theorem zmod_iff_of_matrix_lem_3 (n : ℕ+) (f : Matrix κ ι ℤ) (u : Matrix ι ι aux_sym_6885) (u' : Matrix κ κ aux_sym_6885) :
    aux_sym_364 (ZMod n) f * aux_sym_3555 n u = aux_sym_3555 n u' * aux_sym_364 (ZMod n) f ↔ ∀ i j, ((aux_sym_364 aux_sym_6885 f * u - u' * aux_sym_364 aux_sym_6885 f) i j).1 n = 0 := by
  have a : aux_sym_364 (ZMod n) f = (aux_sym_364 aux_sym_6885 f).map (ev n) := by ext; simp
  have b : aux_sym_364 (ZMod n) f * aux_sym_3555 n u - aux_sym_3555 n u' * aux_sym_364 (ZMod n) f = (aux_sym_364 aux_sym_6885 f * u - u' * aux_sym_364 aux_sym_6885 f).map (ev n) := by
    rw [Matrix.map_sub _ (map_sub (ev n)), Matrix.map_mul, Matrix.map_mul, a]; rfl
  rw [← sub_eq_zero, b, ← Matrix.ext_iff]
  rfl

theorem aux_lem_22779 {R : Type} [Ring R] (m : ℕ) (a : Matrix κ ι ℤ) : aux_sym_364 R (m • a) = m • aux_sym_364 R a := by
  ext; simp

theorem eq_of_matrix_lem_853 {R : Type} [Ring R] (a : Matrix ι ι ℤ) (b : Matrix ι κ ℤ) (c : Matrix κ ι ℤ) (d : Matrix κ κ ℤ) :
    aux_sym_364 R (fromBlocks a b c d) = fromBlocks (aux_sym_364 R a) (aux_sym_364 R b) (aux_sym_364 R c) (aux_sym_364 R d) := fromBlocks_map _ _ _ _ _

def aux_decl_23 (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) (n : ℕ+) : AddSubgroup (Matrix κ ι ℤ) where
  carrier := {f | ∀ s, aux_sym_364 (ZMod n) f * aux_sym_3555 n (L.ρ s) = aux_sym_3555 n (L'.ρ s) * aux_sym_364 (ZMod n) f}
  zero_mem' := by simp [aux_sym_364]
  add_mem' h k s := by rw [eq_of_matrix_lem_185, Matrix.add_mul, Matrix.mul_add, h s, k s]
  neg_mem' h s := by rw [eq_of_matrix_lem_858, Matrix.neg_mul, Matrix.mul_neg, h s]

theorem lift (aux_sym_5944 : aux_sym_655) (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) (n m : ℕ+) (f : Matrix κ ι ℤ) (h : f ∈ aux_decl_23 L L' n) :
    (m : ℕ) • f ∈ aux_decl_23 L L' (n * m) := fun s => by
  rw [zmod_iff_of_matrix_lem_3]
  intro i j
  obtain ⟨y, hy⟩ := (aux_sym_5944.2.2.1 n _).1 ((zmod_iff_of_matrix_lem_3 n f _ _).1 (h s) i j)
  refine (aux_sym_5944.2.2.1 (n * m) _).2 ⟨y, ?_⟩
  rw [aux_lem_22779, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.smul_apply, hy, PNat.mul_coe, mul_comm, mul_smul]

theorem aux_mem_lem_20 (L : aux_sym_10109 Γ ι) {a b : Matrix ι ι ℤ} (h : a ∈ Hom L L ⊤) (k : b ∈ Hom L L ⊤) : a * b ∈ Hom L L ⊤ :=
  ⟨by rw [aux_sym_1428, Matrix.mul_assoc, k.1, ← Matrix.mul_assoc, h.1, Matrix.mul_assoc], fun s m => by
    rw [aux_sym_1428, Matrix.mul_assoc, k.2 s m, ← Matrix.mul_assoc, h.2 s m, Matrix.mul_assoc]⟩

theorem aux_mem_lem_180 (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) : fromBlocks 1 0 0 0 ∈ Hom (L.aux_sym_39 L') (L.aux_sym_39 L') ⊤ :=
  ⟨by simp [eq_of_matrix_lem_853, aux_sym_10109.aux_sym_39, fromBlocks_multiply, aux_sym_364], fun s _ => by
    simp [eq_of_matrix_lem_853, aux_sym_10109.aux_sym_39, fromBlocks_multiply, aux_sym_364]⟩

theorem aux_mem_lem_1263 (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) : fromBlocks 0 0 0 1 ∈ Hom (L.aux_sym_39 L') (L.aux_sym_39 L') ⊤ :=
  ⟨by simp [eq_of_matrix_lem_853, aux_sym_10109.aux_sym_39, fromBlocks_multiply, aux_sym_364], fun s _ => by
    simp [eq_of_matrix_lem_853, aux_sym_10109.aux_sym_39, fromBlocks_multiply, aux_sym_364]⟩

theorem aux_mem_lem_1745 (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) {a : Matrix ι ι ℤ} {b : Matrix ι κ ℤ} {c : Matrix κ ι ℤ}
    {d : Matrix κ κ ℤ} (h : fromBlocks a b c d ∈ Hom (L.aux_sym_39 L') (L.aux_sym_39 L') ⊤) : c ∈ Hom L L' ⊤ := by
  refine ⟨?_, fun s m => ?_⟩
  · have := h.1
    rw [eq_of_matrix_lem_853] at this
    simp only [aux_sym_10109.aux_sym_39, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at this
    exact this.2.2.1
  · have := h.2 s m
    rw [eq_of_matrix_lem_853] at this
    simp only [aux_sym_10109.aux_sym_39, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, MonoidHom.coe_mk, OneHom.coe_mk] at this
    exact this.2.2.1

def aux_sym_8744 {n : ℕ+} (φ : Matrix κ ι (ZMod n)) : AddSubgroup (ι ⊕ κ → ZMod n) where
  carrier := {p | p ∘ Sum.inr = φ *ᵥ (p ∘ Sum.inl)}
  zero_mem' := by
    show (0 : κ → ZMod n) = φ *ᵥ 0
    rw [mulVec_zero]
  add_mem' {p q} h k := by
    show p ∘ Sum.inr + q ∘ Sum.inr = φ *ᵥ (p ∘ Sum.inl + q ∘ Sum.inl)
    rw [mulVec_add]; exact congrArg₂ _ h k
  neg_mem' {p} h := by
    show -(p ∘ Sum.inr) = φ *ᵥ (-(p ∘ Sum.inl))
    rw [mulVec_neg]; exact congrArg _ h

theorem zmod_mem_of_matrix_lem_2 (n : ℕ+) (f : Matrix κ ι ℤ) (v : ι → ℤ) :
    (fun i => ((Sum.elim v (f *ᵥ v) i : ℤ) : ZMod n)) ∈ aux_sym_8744 (aux_sym_364 (ZMod n) f) := by
  show _ = _
  ext i
  simp [mulVec, dotProduct]

theorem aux_sym_217 (L : aux_sym_10109 Γ ι) (L' : aux_sym_10109 Γ κ) (X : ℕ) (sat : aux_sym_305 (Hom L L' ⊤))
    (nd : ∀ y ∈ Hom (L.aux_sym_39 L') (L.aux_sym_39 L') ⊤, (∀ z ∈ Hom (L.aux_sym_39 L') (L.aux_sym_39 L') ⊤, (y * z).trace = 0) → y = 0)
    (aux_sym_7835 : AuxNs4428 (L.aux_sym_39 L') ⊤ X) (n : ℕ+) (f : Matrix κ ι ℤ) (hf : f ∈ aux_decl_23 L L' n) :
    ∃ N, 0 < N ∧ N ≤ X ∧ ∃ c, N • f - (n : ℕ) • c ∈ Hom L L' ⊤ := by
  have st : Stab (L.aux_sym_39 L') n (aux_sym_8744 (aux_sym_364 (ZMod n) f)) := by
    intro s p hp
    have e : aux_sym_3555 n ((L.aux_sym_39 L').ρ s) = fromBlocks (aux_sym_3555 n (L.ρ s)) 0 0 (aux_sym_3555 n (L'.ρ s)) := by
      ext (i | i) (j | j) <;> rfl
    have hp' : p ∘ Sum.inr = aux_sym_364 (ZMod n) f *ᵥ (p ∘ Sum.inl) := hp
    show _ = _
    rw [e, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_mulVec, add_zero, zero_add,
      hp', mulVec_mulVec, mulVec_mulVec, hf s]
  obtain ⟨N, p, l, k⟩ := aux_sym_7835 n _ st
  obtain ⟨y, hy, aux_sym_10871, ty⟩ := k ((n : ℕ) • fromBlocks 1 0 f 0) fun m _ =>
    ⟨_, zmod_mem_of_matrix_lem_2 n f (m ∘ Sum.inl), by
      rw [smul_mulVec, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_mulVec, add_zero, add_zero]⟩
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, y = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks y).symm⟩
  have h2 := nd _ (aux_mem_lem_20 _ hy (aux_mem_lem_1263 L L')) fun z hz => by
    have := ty _ (aux_mem_lem_20 _ (aux_mem_lem_1263 L L') hz)
    rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul] at this
    have e : fromBlocks (1 : Matrix ι ι ℤ) 0 f 0 * fromBlocks (0 : Matrix ι ι ℤ) 0 0 (1 : Matrix κ κ ℤ) = 0 := by
      simp [fromBlocks_multiply]
    rw [e, smul_zero, smul_zero, zero_sub, Matrix.neg_mul, trace_neg, neg_eq_zero] at this
    exact this
  have h1 := nd _ (sub_mem (nsmul_mem (nsmul_mem (aux_mem_lem_180 L L') n) N) (aux_mem_lem_20 _ (aux_mem_lem_180 L L') hy)) fun z hz => by
    have := ty _ (aux_mem_lem_20 _ hz (aux_mem_lem_180 L L'))
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul] at this
    have e : fromBlocks (1 : Matrix ι ι ℤ) 0 0 (0 : Matrix κ κ ℤ) * fromBlocks (1 : Matrix ι ι ℤ) 0 f 0 =
        fromBlocks (1 : Matrix ι ι ℤ) 0 0 (0 : Matrix κ κ ℤ) := by
      simp [fromBlocks_multiply]
    rw [e] at this
    exact this
  rw [sub_eq_zero] at h1
  rw [← fromBlocks_zero] at h2
  simp only [fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_one, Matrix.one_mul] at h1 h2
  obtain ⟨rfl, -⟩ := h1
  obtain ⟨-, rfl, -, rfl⟩ := h2
  have col : ∀ j : ι, ∃ w : κ → ℤ, ∀ i, c i j = (n : ℕ) * ((N : ℤ) * f i j - (n : ℕ) * w i) := by
    intro j
    obtain ⟨m, hm, em⟩ := aux_sym_10871 _ (zmod_mem_of_matrix_lem_2 n f (Pi.single j 1))
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, zero_mulVec, zero_mulVec, add_zero, add_zero, smul_mulVec,
      smul_mulVec, one_mulVec] at em
    have n0 : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.2.ne'
    have m1 : ∀ i, m (Sum.inl i) = N * (Pi.single j 1 : ι → ℤ) i := fun i => by
      have : N • (n : ℕ) • (Pi.single j 1 : ι → ℤ) i = (n : ℕ) • m (Sum.inl i) := congrFun em (Sum.inl i)
      rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at this
      apply mul_left_cancel₀ n0
      linear_combination -this
    have aux_sym_1112 : ∀ i, c i j = (n : ℕ) * m (Sum.inr i) := fun i => by
      have := congrFun em (Sum.inr i)
      simpa [mulVec_single_one] using this
    have aux_sym_9946 : ∀ i, ∃ w : ℤ, (N : ℤ) * f i j - m (Sum.inr i) = (n : ℕ) * w := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 ?_
      have : (m (Sum.inr i) : ZMod n) = ∑ t, (f i t : ZMod n) * (m (Sum.inl t) : ZMod n) := congrFun hm i
      rw [Finset.sum_eq_single j (fun t _ ht => by simp [m1, ht]) (by simp), m1] at this
      push_cast
      rw [this]; simp [mul_comm]
    choose w hw using aux_sym_9946
    exact ⟨w, fun i => by rw [aux_sym_1112, ← hw]; ring⟩
  choose w hw using col
  refine ⟨N, p, l, of fun i j => w j i, sat n _ n.2 ?_⟩
  convert aux_mem_lem_1745 L L' hy using 1
  ext i j
  simp [hw]

end aux_sym_9716.P.AuxNs5258

open aux_sym_9716.P.AuxNs5258 Matrix in
theorem aux_sym_9716.P.aux_sym_5337 (aux_sym_5944 : aux_sym_9716.aux_sym_655) (hI : aux_sym_9716.aux_sym_8266) (hA : aux_sym_9716.auxDef_3765) : aux_sym_9716.auxDef_295 := by
  intro Γ ι κ _ _ _ _ _ L L' χ X ⟨E, hE⟩ ⟨E', h_step_42058⟩ aux_sym_7835
  have I := hI Γ ι κ L L'
  obtain ⟨N, p, l, k⟩ := aux_sym_4795 (aux_sym_9716.Hom L L' ⊤) (I.1 ⊤) (aux_decl_23 L L') (lift aux_sym_5944 L L') X
    (aux_sym_217 L L' X (I.1 ⊤) (hA _ _ (L.aux_sym_39 L') χ _ ⊤ (I.2.2.2.2 χ E E' hE h_step_42058)).2 aux_sym_7835)
  refine ⟨N, p, l, fun n φ h => ?_⟩
  have e : aux_sym_9716.aux_sym_364 (ZMod n) (φ.map fun x => (x.val : ℤ)) = φ := by ext; simp
  obtain ⟨c, hc⟩ := k n (φ.map fun x => (x.val : ℤ)) fun s => by rw [e]; exact h s
  refine ⟨_, hc, ?_⟩
  ext i j
  simp
