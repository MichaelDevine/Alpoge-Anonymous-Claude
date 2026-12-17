import Proofs.MvPolynomial.MvpolyMatrixFinrankEqZero2
import Proofs.Galois.GaloisIntermediateFieldNumberField58
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_9078.aux_sym_3096
open Top (AuxNs781 AuxNs3660)
variable {D D' D'' : AuxStruct54} {U V W Z : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ} {N N' : ℕ} {t : aux_sym_3583 D.n ℤ}

theorem aux_sym_4795 {ι : Type} {s : Set ι} (h : s.Finite) {P : ι → ℕ → Prop} (k : ∀ a ∈ s, ∃ c, P a c) : ∃ c, ∀ a ∈ s, ∃ c' ≤ c, P a c' := by
  choose! f hf using k
  exact (h.image f).bddAbove.imp fun c b a u => ⟨_, b ⟨a, u, rfl⟩, hf a u⟩
theorem aux_eq_lem_14276 (a : aux_sym_3583 D.n ℤ) : aux_sym_7755 (N • a) = (N : ℚ) • aux_sym_7755 a := funext fun i => by simp [aux_sym_7755]
theorem aux_lem_296 (h : D.AuxNs313 U N) (p : 0 < N') : D.AuxNs313 U (N' * N) := ⟨Nat.mul_pos p h.1, fun a => (h.2 a).elim fun b u =>
  ⟨N' • b, aux_eq_lem_14276 b ▸ U.smul_mem _ u.1, fun x v => by
    rw [aux_eq_lem_14276, Nat.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, u.2 x v, smul_zero]⟩⟩
theorem aux_lem_26717 (h : D.AuxNs313 U N) (h' : D.AuxNs313 V N) (d : D.aux_sym_1508 U = U) (c : V ≤ D.aux_sym_5619 U) : D.AuxNs313 (U ⊔ V) N := ⟨h.1, fun a => by
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := h.2 a
  obtain ⟨b', c1, c2⟩ := h'.2 a
  have o : ∀ u ∈ U, ∀ v ∈ V, u ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ v = 0 := fun u p v q => Rat.cast_eq_zero.1 ((aux_sym_122.aux_eq_lem_5730 u v).symm.trans
    (aux_sym_8566.aux_eq_zero_lem_2033 d _ (aux_sym_7515 p) _ (aux_sym_7515 (c q))))
  have e : aux_sym_7755 (b + b') = aux_sym_7755 b + aux_sym_7755 b' := funext fun _ => Int.cast_add _ _
  refine ⟨b + b', e ▸ Submodule.add_mem_sup aux_sym_8407 c1, fun x m => ?_⟩
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  have := aux_eq_lem_3627 (L := D.L) u (aux_sym_7755 b')
  simp only [e, sub_dotProduct, add_dotProduct, mulVec_add, dotProduct_add] at aux_sym_6691 c2 ⊢
  linarith [aux_sym_6691 u p, c2 v q, o _ aux_sym_8407 v q, o u p _ c1]⟩
theorem aux_eq_zero_lem_1147 {ω : aux_sym_5046 D.n ℚ} (h : ω ∈ aux_decl_138 D.L ℚ) {a z : aux_sym_3583 D.n ℚ} (u : ad D.L ℚ a *ᵥ z = 0) : ad D.L ℚ a *ᵥ ω *ᵥ z = 0 := by
  rw [mulVec_mulVec, ← aux_sym_3892.1 h, ← mulVec_mulVec, u, mulVec_zero]
theorem aux_lem_25008 (h : U ≤ D.aux_sym_5619 V) : aux_sym_251 D U ≤ D.aux_sym_5619 V := aux_sym_2810.2 fun _ u _ v => aux_iff_lem_1823.2 fun b w => aux_eq_zero_lem_1147 u (aux_iff_lem_1823.1 (h v) b w)
theorem aux_lem_5183 : D.aux_sym_5619 (aux_sym_251 D U) = D.aux_sym_5619 U := le_antisymm (aux_le_lem_1761 (aux_le_lem_5559.trans (aux_le_lem_1761 le_rfl))) (aux_le_lem_1761 (aux_lem_25008 (aux_le_lem_1761 le_rfl)))
theorem aux_eq_lem_10946 : aux_sym_6519 D U ⊥ = D.aux_sym_5619 U := rfl
theorem aux_le_lem_180 (f : AuxNs781 D W) (o : D.aux_sym_5787 W x) (o' : D.aux_sym_5787 Z x) {A : Set (aux_sym_3583 D.n ℚ)} (l : A ⊆ W)
    (z : ∀ v, v ∈ Z ↔ ∀ a ∈ A, ad D.L ℚ a *ᵥ v = 0) : Z ≤ aux_sym_251 D (Z ⊓ W) := fun v m => by
  have c : ∀ ω ∈ aux_decl_138 D.L ℚ, ∀ v ∈ Z, ω *ᵥ v ∈ Z := fun ω u v m => (z _).2 fun a k => aux_eq_zero_lem_1147 u ((z v).1 m a k)
  obtain ⟨v', v1, v2⟩ := eq_zero_of_submodule_lem_9 _ (fun _ => aux_sym_122.aux_sym_5360 (aux_lem_12019 (aux_lem_24833 o' o))) v
  have v3 : v - v' ∈ Z := sub_mem m ((aux_sym_2810 (U := Z ⊓ W)).2 (fun ω u a k => c ω u a k.1) v1)
  refine sub_eq_zero.1 (aux_sym_122.aux_sym_5360 (aux_sym_8566.aux_lem_1043 o.1) trivial fun b k => (toBilin'_apply' _ _ _).symm.trans ((f.2.trans
    ((Submodule.span_le (p := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℚ) (v - v')))).2 ?_)) k)) ▸ v1
  rintro _ ⟨ω, u, b, k, rfl⟩
  replace u := aux_sym_3892.2 u
  obtain ⟨r, r1, r2⟩ := eq_zero_of_submodule_lem_9 W (fun _ => aux_sym_122.aux_sym_5360 o) (ω *ᵥ (v - v'))
  simp only [sub_dotProduct _ r, sub_eq_zero] at r2
  obtain rfl : r = 0 := aux_sym_122.aux_sym_5360 (aux_lem_24833 o' o) ⟨(z r).2 fun a m => aux_sym_122.aux_sym_5360 o (o.2.1 a (l m) r r1) fun d n => by
    rw [aux_eq_lem_8861, ← r2 _ (o.2.1 a (l m) d n), ← aux_eq_lem_8861, (z _).1 (c ω u _ v3) a m, zero_dotProduct], r1⟩ fun d n => by
      rw [← r2 d n.2, aux_eq_lem_11030 u, v2 _ (aux_mem_lem_2557 u d (aux_le_lem_5559 n))]
  exact (toBilin'_apply' _ _ _).trans ((aux_eq_lem_11030 u _ _).symm.trans ((r2 b k).trans (zero_dotProduct _)))
theorem aux_le_lem_5757 (d : D.aux_sym_1508 U = U) (l : U ≤ D.aux_decl_364 y) (hy : y ∈ D.X) (o : D.aux_sym_5787 (D.aux_sym_5619 U) x) (w : x - y ∈ aux_sym_4713 (D.aux_sym_5619 U))
    (p : aux_sym_2902.AuxNs2409 D (D.aux_sym_5619 U) t x) (g : ∀ a ∈ aux_sym_6077 D U t, ∀ b, ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) : U ≤ D.aux_decl_364 x := by
  have m := aux_lem_32166 o.1
  have n := fun a u => aux_iff_lem_523.1 (aux_le_lem_7911 (aux_lem_2987 o) (x := a) u)
  have k : ∀ u ∈ U, ∃ c ∈ aux_sym_6077 D U t, u - c ∈ D.aux_decl_364 x := fun u v => by
    obtain ⟨a, a1, c, c1, rfl⟩ := Submodule.mem_sup.1 (aux_le_lem_7911 (V := D.aux_decl_364 x ⊔ D.aux_sym_5619 U) ⟨hy, fun a u b w => by
      obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
      obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
      rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_eq_lem_10312 a' b, add_assoc]
      exact Submodule.add_mem_sup (m.2.1 a p b q) (add_mem (n a p b' q') (add_mem (neg_mem (n b q a' p')) (o.2.1 a' p' b' q'))),
      sub_sub_cancel x y ▸ aux_eq_lem_6613.ge (sub_mem (Submodule.mem_sup_left m.2.2) (Submodule.mem_sup_right w))⟩ (l v))
    refine ⟨c, ⟨c1, (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 ?_)⟩, by rwa [add_sub_cancel_right]⟩
    have := aux_iff_lem_1823.1 p.1 _ v
    rwa [aux_sym_5935, add_mulVec, aux_iff_lem_1823.1 ((aux_sym_6501.aux_iff_lem_372 o.1).2 (aux_sym_463.aux_lem_313 p)) a a1, zero_add] at this
  refine d.ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨u, v, u', v', rfl⟩
  obtain ⟨c, c1, c2⟩ := k u v
  obtain ⟨c', aux_sym_10146, aux_sym_10046⟩ := k u' v'
  have := m.2.1 _ c2 _ aux_sym_10046
  rwa [aux_sym_6328, sub_mulVec, mulVec_sub, mulVec_sub, aux_iff_lem_1823.1 aux_sym_10146.1 u v, aux_eq_lem_10312 c u', aux_iff_lem_1823.1 c1.1 u' v', g c c1 c' aux_sym_10146.2, neg_zero,
    sub_zero, sub_zero, sub_zero] at this
theorem aux_sym_10436 (h : x ∈ D.X) {X : ℕ} (s : AuxNs4273 W X) (k : ∀ a ∈ W, aux_sym_8701 D x a) : ∃ t : aux_sym_3583 D.n ℤ, (∀ i, |t i| ≤ (D.n * (D.n * X) : ℕ)) ∧
    aux_sym_7755 t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ aux_sym_7755 t = 0 → ∀ b, ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := exists_linearIndependent ℚ {x ∈ W | ∃ a, x = aux_sym_7755 a ∧ ∀ i, |a i| ≤ X}
  haveI := aux_sym_5404.finite
  haveI := Fintype.ofFinite b
  obtain ⟨c, c1, c2⟩ := gen h (s := ((↑) : b → _)) ((congrArg _ Subtype.range_coe).trans (aux_sym_6691.trans (le_antisymm
    (Submodule.span_le.2 fun _ => And.left) s))) k
  choose a a1 a2 using fun v : b => (aux_sym_8407 v.2).2
  refine ⟨∑ v, (c v : ℤ) • a v, fun i => ?_, c2 _ (funext fun i => by simp [a1, aux_sym_7755])⟩
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * X : ℕ) : ℤ) fun v _ => ?_).trans ?_)
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Int.ofNat_le.2 (c1 v)) (a2 v i) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (aux_sym_5404.fintype_card_le_finrank.trans_eq (by simp))
theorem aux_le_lem_4626 (aux_sym_2767 : auxDef_1901) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_10448 : aux_sym_5618) (p0 : normDef_19) (t1 : AuxNs475) (D : AuxStruct54) (P : aux_sym_5527 D.n) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ y U W (B : ℕ), 2 ≤ B → D.aux_sym_22 P c y → y ∈ aux_sym_4713 W → AuxNs781 D W → U ≤ W → AuxNs5436 D U y → (∃ N ≤ B, D.AuxNs313 (aux_sym_251 D U) N) →
      (∃ N ≤ B, D.AuxNs313 W N) → ∃ t x, x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y ∧ x ∈ aux_sym_4713 W ∧ aux_sym_11009 D x U t (B ^ k) ∧ |aux_sym_2902.aux_decl_12 D t t| ≤ (B ^ k : ℕ) := by
  obtain ⟨C, hC⟩ := aux_sym_463.aux_sym_1650 aux_sym_2767 P hc
  obtain ⟨a, aux_sym_10448⟩ := aux_sym_10448 D
  obtain ⟨t₀, p0⟩ := p0 D
  obtain ⟨K, hK⟩ := aux_sym_6501.aux_sym_9357 D 1
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have s2 : ∀ {A V X}, AuxNs4273 A X → AuxNs4273 V X → AuxNs4273 (D.aux_sym_5619 A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((aux_sym_10448 _ _ (aux_sym_5562.mono
    ((aux_sym_10448 _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (aux_sym_5562.mono h' le_add_self)).1
  obtain ⟨c₁, aux_sym_8407⟩ : aux_sym_5800 fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a := by pb
  obtain ⟨c₂, aux_sym_6691⟩ : aux_sym_5800 fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁ := by pb
  obtain ⟨c₃, aux_sym_5404⟩ : aux_sym_5800 fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a) := by pb
  obtain ⟨k, aux_sym_9087⟩ : aux_sym_5800 fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B := by pb
  refine ⟨k, fun y U W B b r m f l ex ⟨N, n1, aux_sym_6544⟩ ⟨N', aux_sym_1186, aux_sym_9071⟩ => ?_⟩
  have aux_sym_9003 := aux_lem_4423 (U := W) ⟨r.1, f.1, m⟩
  have aux_sym_6212 := (aux_sym_10256 D U y ex.1.1).2.2.2.1
  have aux_sym_2337 := aux_lem_24833 aux_sym_6212 aux_sym_9003
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have aux_sym_7098 : AuxNs4273 (D.aux_sym_5619 U ⊓ W) (B ^ c₁) := aux_sym_5562.mono (aux_lem_5183 (U := U) ▸ s2 (aux_sym_5562.mono (hC _ y N r (aux_lem_12019 ex.1.1) aux_sym_6544).1 (sq n1))
    (aux_sym_5562.mono (hC _ y N' r aux_sym_9003 aux_sym_9071).1 (sq aux_sym_1186))) (aux_sym_8407 B b)
  obtain ⟨M, m1, aux_sym_1112⟩ := (aux_sym_10448 _ _ aux_sym_7098).1 y aux_sym_2337
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r aux_sym_2337 aux_sym_1112
  obtain ⟨x, x1, aux_sym_9368⟩ := t1 D t₀ _ y M v p0 aux_sym_2337 v1
  have aux_sym_9858 : AuxNs4273 (.span ℚ {aux_sym_7755 (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (aux_sym_6501.aux_le_lem_5930 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (aux_sym_6691 B b)))⟩)
  have h1 : ∀ a ∈ D.aux_sym_5619 (.span ℚ {aux_sym_7755 (v *ᵥ t₀)}) ⊓ (D.aux_sym_5619 U ⊓ W), aux_sym_8701 D x a := fun a u => aux_sym_9368.2 a u.2 (aux_sym_6501.submodule_iff_lem_14.1 u.1)
  obtain ⟨t, g1, g2, aux_sym_8244⟩ := aux_sym_10436 x1.1 (s2 aux_sym_9858 (aux_sym_5562.mono aux_sym_7098 (le_add_self.trans (aux_sym_6691 B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (aux_sym_5404 B b))
  have aux_sym_9616 : x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y := ⟨x1.1, (aux_eq_lem_7561.le x1.2).1⟩
  have aux_sym_647 : x ∈ aux_sym_4713 W := sub_add_cancel x y ▸ add_mem (aux_eq_lem_7561.le x1.2).2 m
  have aux_sym_3929 := aux_sym_8566.linear_map_mem_lem_7 (h1 _ g2)
  have al : ∀ {a b : aux_sym_3583 D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 h)
  have aux_sym_10718 : aux_sym_6077 D U t ≤ D.aux_sym_5619 (LinearMap.ker (ad D.L ℚ (aux_sym_7755 t)).mulVecLin) := (aux_le_lem_180 f (aux_lem_4423 ⟨x1.1, f.1, aux_sym_647⟩)
    (aux_lem_24833 (aux_lem_1286 aux_sym_6212 aux_sym_9616) (aux_lem_4423 ⟨x1.1, aux_sym_8566.linear_map_lem_18 _, aux_sym_3929⟩)) (A := insert (aux_sym_7755 t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, aux_iff_lem_1823.1 u.1⟩, fun k => ⟨aux_iff_lem_1823.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (aux_lem_25008 fun a u => aux_iff_lem_1823.2 fun d w => al
        (aux_sym_8244 a ⟨aux_sym_6501.submodule_iff_lem_14.2 (al (aux_sym_8244 _ ⟨aux_sym_6501.submodule_iff_lem_14.2 (aux_sym_6513 _), aux_sym_9368.1⟩ (al (aux_sym_6501.submodule_iff_lem_14.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have aux_sym_1654 : aux_sym_2902.AuxNs2409 D (D.aux_sym_5619 U) t x := ⟨g2.2.1, fun a u w => aux_iff_lem_1689.1 (aux_sym_7515 (aux_sym_10718 ⟨u, al w⟩)) x aux_sym_3929⟩
  have aux_sym_4651 : ∀ a ∈ aux_sym_6077 D U t, ∀ b, ad D.L ℚ (aux_sym_7755 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (aux_iff_lem_1823.1 (aux_sym_10718 u) d w)
  have aux_sym_421 := (aux_lem_14204 aux_sym_9616).aux_sym_3986 ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at aux_sym_421
  have aux_sym_9160 := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at aux_sym_9160
  exact ⟨t, x, aux_sym_9616, aux_sym_647, ⟨⟨aux_sym_421 (aux_le_lem_5757 ((aux_sym_5655 D U y).2 ex.1).2.1 ex.2.1 r.1 (aux_lem_1286 aux_sym_6212 aux_sym_9616) aux_sym_9616.2 aux_sym_1654 aux_sym_4651), N, n1.trans
    (le_add_self.trans (aux_sym_9087 B b)), aux_sym_6544⟩, aux_sym_1654, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (aux_sym_9087 B b))),
    aux_sym_4651⟩, aux_sym_9160.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (aux_sym_9087 B b)))⟩
theorem aux_lem_4254 {α : aux_sym_3340 D D'} {β : aux_sym_3340 D' D''} (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun a => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc], fun y u =>
    show aux_sym_4062 (β * α) *ᵥ y ∈ D''.X by rw [aux_eq_lem_15563, ← mulVec_mulVec]; exact h'.2 _ (h.2 y u)⟩
theorem aux_lem_692 (γ : aux_sym_5527 D.n) (a : aux_sym_3583 D.n ℚ) : aux_sym_5088 γ⁻¹ *ᵥ aux_sym_5088 γ *ᵥ a = a :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (aux_eq_lem_10532 γ).2).trans (one_mulVec a))
theorem aux_sym_10754 {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) (s : AuxNs3660 D W) (o : D.Sub (W.map (aux_sym_5088 γ).mulVecLin)) :
    AuxNs3660 D (W.map (aux_sym_5088 γ).mulVecLin) := by
  refine ⟨⟨o, fun v _ => ?_⟩,
    (Submodule.equivMapOfInjective (aux_sym_5088 γ).mulVecLin (Function.LeftInverse.injective (g := (aux_sym_5088 γ⁻¹).mulVec) (aux_lem_692 γ))
      W).finrank_eq ▸ s.2⟩
  rw [← aux_lem_692 γ⁻¹ v, inv_inv, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ (s.1.2 trivial)
  rintro _ ⟨ω, u, a, m, rfl⟩
  refine Submodule.subset_span ⟨aux_sym_7426 ℚ γ * ω * aux_sym_7426 ℚ γ⁻¹, fun z => ?_, _, ⟨a, m, rfl⟩, ?_⟩
  · rw [← aux_lem_692 γ⁻¹ z, inv_inv, show ad D.L ℚ (aux_sym_5088 γ *ᵥ _) = _ from aux_eq_lem_8366 h _]
    have := u (aux_sym_5088 γ⁻¹ *ᵥ z)
    have e := (aux_eq_lem_10532 (R := ℚ) γ).2
    generalize ad D.L ℚ _ = A at this
    linear_combination (norm := noncomm_ring) aux_sym_7426 ℚ γ * (ω * e * A - A * e * ω + this) * aux_sym_7426 ℚ γ⁻¹
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (aux_sym_5088 γ *ᵥ ω *ᵥ ·) (aux_lem_692 γ a).symm
theorem aux_lem_30694 {C : D.AuxNs171} {k η} {γ : aux_sym_5527 D.n} (g : γ ∈ D.aux_sym_5807 3) (u : y ∈ D.X) (v : aux_sym_47 γ y ∈ D.X) (h : C.AuxNs211 k y η) :
    C.AuxNs211 k (aux_sym_47 γ y) η := by
  obtain ⟨r, aux_sym_6612, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y u _ v).2 ⟨γ, g, rfl⟩
  obtain ⟨h0, s, s0, h⟩ := h
  exact ⟨h0, s / r, div_ne_zero s0 aux_sym_6612, fun i => by rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ aux_sym_6612]; exact h i⟩

end aux_sym_6671.aux_sym_2639.R
