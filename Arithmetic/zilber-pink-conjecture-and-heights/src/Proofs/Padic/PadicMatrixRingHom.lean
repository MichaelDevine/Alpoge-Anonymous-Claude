import Proofs.NumberField.NumberFieldPadicMatrixEq4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs5756
open Matrix Finset AuxNs2578 AuxNs5426
open E (AuxStruct297)
open W (aux_sym_816)

section
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
theorem of_matrix_lem_337 {ι κ : Type} {A : Matrix ι κ K} (h : aux_sym_8736 v r A) (l : r ≤ r') : aux_sym_8736 v r' A := fun i j => (h i j).trans l
theorem of_matrix_lem_243 {ι κ : Type} {A : Matrix ι κ K} (h : aux_sym_8736 v r A) : aux_sym_8736 v r (-A) := fun i j => (v.ν.map_neg _).trans_le (h i j)
theorem of_matrix_lem_373 {ι κ : Type} (A : Matrix ι κ ℤ) : aux_sym_8736 v 1 (aux_sym_7081 K A) := fun _ _ =>
  v.aux_sym_2268.apply_intCast_le_one (by simp) v.ν.map_one v.ν.map_neg
theorem aux_iff_lem_1094 (p : 0 ≤ r) : g ∈ aux_sym_10459 L v r ↔ g ∈ G L K ∧ aux_sym_5701 v 1 g ∧ aux_sym_8736 v r (g.1 - 1) := by
  refine ⟨fun h => ⟨h.1, ⟨h.2.1.1, h.2.2.1⟩, abs_of_nonneg p ▸ h.2.1.2⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨b.1, (abs_of_nonneg p).symm ▸ c⟩, b.2, ?_⟩⟩
  change aux_sym_8736 v _ (g⁻¹.1 - 1)
  rw [abs_of_nonneg p, show g⁻¹.1 - 1 = -(g⁻¹.1 * (g.1 - 1)) by rw [mul_sub, Units.inv_mul, mul_one, neg_sub]]
  exact of_matrix_lem_243 (one_mul r ▸ b.2.mul c one_pos.le p)
theorem aux_le_lem_5754 (p : 0 ≤ r) (l : r ≤ r') : aux_sym_10459 L v r ≤ aux_sym_10459 L v r' := fun _ h =>
  let ⟨a, b, c⟩ := (aux_iff_lem_1094 p).1 h; (aux_iff_lem_1094 (p.trans l)).2 ⟨a, b, of_matrix_lem_337 c l⟩
theorem aux_lem_9406 (h : aux_sym_5701 v r g) (h' : aux_sym_5701 v r' k) (p : 0 ≤ r) (p' : 0 ≤ r') : aux_sym_5701 v (r * r') (g * k) :=
  ⟨h.1.mul h'.1 p p', by rw [_root_.mul_inv_rev, mul_comm r]; exact h'.2.mul h.2 p' p⟩
theorem aux_mem_lem_81 (hg : g ∈ G L K) (h : aux_sym_5701 v b g) (m : k ∈ aux_sym_10459 L v r) (aux_sym_3389 : 0 ≤ b) (p : 0 ≤ r) (l : b * r * b ≤ 1) :
    g⁻¹ * k * g ∈ aux_sym_10459 L v (b * r * b) := by
  have f : ∀ k ∈ aux_sym_10459 L v r, aux_sym_8736 v (b * r * b) ((g⁻¹ * k * g).1 - 1) := fun k m => by
    rw [show (g⁻¹ * k * g).1 - 1 = g⁻¹.1 * (k.1 - 1) * g.1 by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]]
    exact (h.2.mul ((aux_iff_lem_1094 p).1 m).2.2 aux_sym_3389 p).mul h.1 (mul_nonneg aux_sym_3389 p) aux_sym_3389
  have f' : ∀ k ∈ aux_sym_10459 L v r, aux_sym_8736 v 1 (g⁻¹ * k * g).1 := fun k m => by simpa using (of_matrix_lem_337 (f k m) l).add aux_lem_25994
  exact (aux_iff_lem_1094 (by positivity)).2 ⟨mul_mem (mul_mem (inv_mem hg) m.1) hg, ⟨f' k m, by
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using f' _ (inv_mem m)⟩, f k m⟩
end
theorem aux_sym_2842 {D : AuxStruct54} {M : ℕ} {δ w : aux_sym_5566 D.n} (g : AuxStruct292 D M δ w) (l : aux_sym_7730) {k η : aux_sym_9710 D.n l} (hk : k ∈ g.P l)
    (h : η ∈ aux_sym_10459 D.L (aux_sym_10744 l) ‖((M ^ 3 : ℕ) : ℚ_[l])‖) : (k * g.t l)⁻¹ * η * (k * g.t l) ∈ g.K' l := by
  obtain ⟨-, a, b, c, d⟩ := (g.lo l).aux_sym_5807
  obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := (aux_iff_lem_1094 (norm_nonneg _)).1 (a hk)
  have p : (0 : ℝ) < l.1 ^ M.factorization l := pow_pos (one_pos.trans (aux_decl_269 l)) _
  have e : 1 * l.1 ^ M.factorization l * ‖((M ^ 3 : ℕ) : ℚ_[l])‖ * (1 * l.1 ^ M.factorization l) =
      ((l.1 : ℝ) ^ M.factorization l)⁻¹ := by
    rw [Nat.cast_pow, norm_pow, aux_sym_2804 l g.pos.2.1]; field_simp
  exact b (e ▸ aux_mem_lem_81 (mul_mem aux_sym_5336 c) (aux_lem_9406 aux_sym_5555 d one_pos.le p.le) h (by positivity) (norm_nonneg _)
    (e ▸ inv_le_one_of_one_le₀ (one_le_pow₀ (aux_decl_269 l).le)))
section
variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q)
theorem aux_eq_lem_62 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (k : aux_sym_5046 D.n R) : (b.ext R k).map f = b.ext R' (k.map f) := by
  ext; simp [aux_sym_7990.ext, aux_sym_7081, Matrix.sum_apply, mul_apply]
theorem aux_lem_17352 {K : Type} [Field K] {v : Val K} {r : ℝ} {k : aux_sym_5046 D.n K} (h : aux_sym_8736 v r k) (p : 0 ≤ r) : aux_sym_8736 v r (b.ext K k) := fun i j => by
  rw [aux_sym_7990.ext, Matrix.sum_apply]
  exact aux_le_lem_93 _ p fun a _ => by simpa using ((of_matrix_lem_373 _).mul h one_pos.le p).mul (of_matrix_lem_373 (b.X a)) (by simpa) one_pos.le i j
theorem aux_mem_lem_553 {K : Type} [Field K] {v : Val K} {r : ℝ} {Φ : G D.L K →* G D₁.L K} (h : ∀ k, (Φ k).1.1 = b.ext K k.1.1) (p : 0 ≤ r)
    (k : G D.L K) (m : k.1 ∈ aux_sym_10459 D.L v r) : (Φ k).1 ∈ aux_sym_10459 D₁.L v r := by
  obtain ⟨-, a, c⟩ := (aux_iff_lem_1094 p).1 m
  refine (aux_iff_lem_1094 p).2 ⟨(Φ k).2, ⟨h k ▸ aux_lem_17352 b a.1 one_pos.le, ?_⟩, ?_⟩
  · rw [← InvMemClass.coe_inv, ← map_inv, h]; exact aux_lem_17352 b a.2 one_pos.le
  · have := h 1
    rw [map_one] at this
    rw [h, show (1 : aux_sym_5046 D₁.n K) = b.ext K 1 from this, aux_sym_7990.ext, aux_sym_7990.ext, ← sum_sub_distrib]
    simpa only [aux_sym_7990.ext, Matrix.mul_sub, Matrix.sub_mul] using aux_lem_17352 b c p
theorem eq_of_complex_lem_18 (aux_sym_2094 : coprimeNormDef) (ex : auxDef_10730) (e : ε ∈ aux_sym_5619 D.L ℂ) {g : aux_sym_5566 D.n} (h : g ∈ Q D) : ∃ g₁ ∈ Q D₁,
    g₁.1 * aux_sym_7081 ℚ b.ι = aux_sym_7081 ℚ b.ι * g.1 ∧ ∀ l : aux_sym_7730, (aux_sym_8265 l g₁).1 = b.ext _ (aux_sym_8265 l g).1 ∧ (aux_sym_8265 l g₁)⁻¹.1 = b.ext _ (aux_sym_8265 l g)⁻¹.1 := by
  obtain ⟨Φ, hΦ⟩ := (ex _ _ _ _ _ b e).1 ℚ (Rat.castHom ℂ)
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ (l : aux_sym_7730) a, (aux_sym_8265 l (Φ a).1).1 = b.ext _ (aux_sym_8265 l a.1).1 := fun l a =>
    (congrArg (·.map (Rat.castHom ℚ_[l])) (hΦ a).1).trans (aux_eq_lem_62 b _ _)
  refine ⟨Φ ⟨g, h.1⟩, ((aux_sym_2094 D₁).1 _ (Φ _).2).2.2 ⟨_, b.aux_sym_10091.2.2.1.2.2.2.1 _ aux_sym_3129, ?_⟩, (hΦ _).2.1, fun l => ⟨k l _, ?_⟩⟩
  · have := b.aux_sym_10091.2.2.1.2.2.2.1 _ ((((aux_sym_2094 D).1 g h.1).2.1.1 h).2.2.2 _ aux_sym_3129)
    change aux_sym_4062 _ *ᵥ aux_sym_4062 _ *ᵥ _ ∈ _ at this ⊢
    rwa [mulVec_mulVec, ← L.aux_eq_lem_15563, (hΦ _).2.1, L.aux_eq_lem_15563, ← mulVec_mulVec]
  · rw [← map_inv, ← map_inv, ← InvMemClass.coe_inv, ← map_inv]; exact k l _
end
theorem aux_sym_204 {Γ H : Type} [Group Γ] [Group H] (ϱ : Γ →* H) (S : Subgroup H) (s : Finset H) (h : ∀ g, ∃ a ∈ s, a⁻¹ * ϱ g ∈ S) :
    (S.comap ϱ).index ≠ 0 ∧ (S.comap ϱ).index ≤ s.card := by
  choose a a1 a2 using h
  have f : Function.Injective fun x : Γ ⧸ S.comap ϱ => (⟨a x.out, a1 _⟩ : s) := fun x y e => by
    have := mul_mem (inv_mem (a2 x.out)) ((show a x.out = a y.out from Subtype.ext_iff.1 e) ▸ a2 y.out : (a x.out)⁻¹ * ϱ y.out ∈ S)
    rw [← x.out_eq, ← y.out_eq]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using this)
  have := Finite.of_injective _ f
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans_eq (by simp)⟩
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q c₁ C C' q₁ : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s}
theorem aux_le_lem_649 (κ : AuxNs6178 τ c₁ C C' q₁) {l : aux_sym_7730} (m : l ∉ τ.𝓛) : κ.M.factorization l ≤ C' * q₁.factorization l := by
  have : (l.1 ^ κ.M.factorization l).Coprime (τ.N ^ 2) := Nat.Coprime.pow _ _ (Nat.Coprime.prod_right fun a h =>
    Nat.Coprime.pow_right _ ((Nat.coprime_primes l.2 a.2).2 fun e => m (Subtype.ext e ▸ h)))
  simpa using (l.2.pow_dvd_iff_le_factorization (pow_pos κ.b.aux_sym_10091.2.1 _).ne').1
    (this.dvd_of_dvd_mul_right ((Nat.ordProj_dvd _ _).trans κ.num.2.2.2.2))
theorem aux_sym_9024 (κ : AuxNs6178 τ c₁ C C' q₁) : D.n ≤ c₁ :=
  (κ.b.aux_sym_10091.2.2.1.2.1.ge.trans (rank_le_height _)).trans ((Nat.le_add_right _ _).trans κ.num.2.1)

theorem aux_sym_10715 (lim : AuxNs5132) (aux_sym_2053 : auxDef_12615) (aux_sym_4293 : auxDef_8984) (ex : auxDef_10730) (aux_sym_2094 : coprimeNormDef) (aux_sym_6357 : cardDef_110) : subgroupZmodFinsetDef := by
  intro C₃ c c₁
  obtain ⟨C₀, aux_sym_2053⟩ := aux_sym_2053 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, aux_sym_2053⟩ := aux_sym_2053 C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace aux_sym_2053 := aux_sym_2053 D D' i q s τ q₁ κ
  have h_step_52731 := s.aux_sym_5284.1.fa.2.2.1
  choose Φ hΦ using fun l : aux_sym_7730 => (ex _ _ _ _ _ κ.b h_step_52731).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : aux_sym_5046 D.n ℤ, A.map Int.cast = X ∧ ∀ l : aux_sym_7730, ∃ k, aux_sym_5701 (aux_sym_10744 l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    aux_sym_8736 (aux_sym_10744 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - aux_sym_7081 _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨aux_lem_25994, aux_lem_25994⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [aux_sym_7081]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := a l
    obtain ⟨k', k1', aux_sym_1630, h_step_43483⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ aux_lem_9406 aux_sym_5336 k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem aux_sym_5555 aux_sym_1630, ?_⟩
    rw [show (k * k').1.1 - aux_sym_7081 _ (A * B) = k.1.1 * (k'.1.1 - aux_sym_7081 _ B) + (k.1.1 - aux_sym_7081 _ A) * aux_sym_7081 _ B by
      rw [show aux_sym_7081 ℚ_[l] (A * B) = aux_sym_7081 _ A * aux_sym_7081 _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact aux_sym_8736.add (by simpa only [one_mul] using aux_sym_5336.1.mul h_step_43483 one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using aux_sym_3657.mul (of_matrix_lem_373 B) (norm_nonneg _) one_pos.le)
  · rintro R r2 aux_sym_8663 γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨aux_sym_883, aux_sym_8570⟩ := (((aux_sym_2094 D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, aux_sym_8244⟩ := eq_of_complex_lem_18 κ.b aux_sym_2094 ex h_step_52731 aux_sym_883
    obtain ⟨y, hy, γ, hγ, e⟩ := aux_sym_8663 (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := a l
      obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := (aux_iff_lem_1094 (norm_nonneg _)).1 (aux_sym_8570 l)
      have aux_sym_2634 : aux_sym_8736 (aux_sym_10744 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (aux_sym_7081 _ A - (aux_sym_8265 l (aux_sym_9587 γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := aux_sym_2842 κ.g l (mul_mem (inv_mem aux_sym_5555) p₀) (aux_mem_lem_553 κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, aux_sym_7014⟩⁻¹ * k)
        ((aux_iff_lem_1094 (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ aux_lem_9406 ⟨aux_sym_619.2, aux_sym_619.1⟩ aux_sym_5336 one_pos.le one_pos.le, by
          have := aux_sym_619.2.mul (aux_sym_3657.add aux_sym_2634) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, aux_sym_7014⟩).1 = aux_sym_8265 l γ₁ from Units.ext ((hΦ l _).1.trans (aux_sym_8244 l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem aux_sym_5555) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (aux_sym_9587 γ₀).1 = (aux_sym_9587 γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ aux_sym_5381 h
  choose ϱ li _ using fun l : aux_sym_7730 => lim D Γ ρ l (τ.v l) aux_sym_5381
  have aux_sym_6806 : ∀ (l : aux_sym_7730) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (aux_sym_10459 D.L (aux_sym_10744 l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := aux_sym_4293 _ D.L l 0 j
    have := aux_sym_204 (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((aux_iff_lem_1094 (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (aux_sym_9024 κ) 2)
  classical
  have key : ∀ l : aux_sym_7730, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := aux_sym_6806 l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        aux_sym_2053 l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := aux_sym_6806 l (3 * κ.M.factorization l) (by nlinarith only [aux_le_lem_649 κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        aux_mem_lem_553 κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have aux_sym_3759 : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, aux_sym_3308⟩ := aux_sym_6357 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((aux_sym_32 (aux_sym_1813 le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.aux_sym_10091.2.1 _) (prod_mem_of_finset_lem_20 _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (aux_sym_3308 _ aux_sym_3759).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (aux_sym_3308 _ aux_sym_3759).2).trans (Nat.le_mul_of_pos_left _ κ.b.aux_sym_10091.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, aux_sym_3759.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((aux_iff_lem_1094 (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨aux_lem_25994, aux_lem_25994⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, aux_sym_2804 l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact aux_lem_25994.add (of_matrix_lem_243 (of_matrix_lem_373 _))

end aux_sym_6671.aux_sym_6929.AuxNs5756
