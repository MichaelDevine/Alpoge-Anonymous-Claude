import Proofs.Matrix.MatrixSubmoduleLinearMap82

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.M
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.E aux_sym_6671.E.AuxNs4262

theorem aux_lem_33483 {D : AuxStruct54} {r M : ℕ} {τ : aux_sym_5046 D.n ℚ} (h : τ ∈ aux_sym_3254 D r M) : D.AuxNs199 D τ := h.2.1.elim fun _ d =>
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h.1⟩
def AuxNs297 {V : Type} [AddCommGroup V] (b : V → V → V) (Z : Fin 3 → Fin 3 → V) : Prop := ∀ i j, i ≠ j →
  b (Z i j) (b (Z i j) (Z j i)) = -(Z i j + Z i j) ∧ ∀ k, k ≠ i → k ≠ j → b (Z i j) (Z j k) = Z i k ∧ b (Z i j) (Z i k) = 0 ∧ b (Z i j) (Z k j) = 0
structure aux_sym_6445 (D : AuxStruct54) {K : Type} [Field K] (Z : Fin 3 → Fin 3 → aux_sym_3583 D.n K) : Prop where
  rel : AuxNs297 (ad D.L K · *ᵥ ·) Z
  all : ∀ W : Submodule K (aux_sym_3583 D.n K), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L K b *ᵥ w ∈ W) → W = ⊤
theorem aux_sym_6445.aux_sym_209 {D : AuxStruct54} {K : Type} [Field K] [CharZero K] {Z : Fin 3 → Fin 3 → aux_sym_3583 D.n K} (h : aux_sym_6445 D Z) {i j} (d : i ≠ j) :
    IsNilpotent (ad D.L K (Z i j)) := aux_lem_2907 (h := ad D.L K (Z i j) *ᵥ Z j i) two_ne_zero (aux_iff_lem_1556.2 (by
  rw [aux_eq_lem_10312, show ad D.L K (Z i j) *ᵥ _ = _ from (h.rel i j d).1, neg_neg, Int.cast_ofNat, two_smul]))
theorem aux_lem_10200 (tau : primeCoprimeDef_5) (aux_sym_3463 : auxDef_191) (D : AuxStruct54) (r : ℕ) [hr : Fact r.Prime] {Z} (S : Subgroup (GL (Fin D.n) ℚ_[r])) (sp : W.auxDef_194 D)
    (aux_sym_1252 : 3 < r) (aux_sym_7098 : aux_sym_6445 D Z) (cl : IsClosed (S : Set (GL (Fin D.n) ℚ_[r]))) (h1 : ∀ i j (d : i ≠ j) t, aux_sym_8594 (aux_sym_7098.aux_sym_209 d) t ∈ S)
    (h2 : ∀ s ∈ S, ∀ Y (n : IsNilpotent (ad D.L _ Y)), Tendsto (fun m : ℕ => s ^ m * aux_sym_8594 n 1 * (s ^ m)⁻¹) atTop (𝓝 1) → aux_sym_8594 n 1 ∈ S) :
    (∃ j, ∀ γ ∈ D.aux_sym_5807 (3 * r ^ j), ∃ g ∈ S, g.1 = aux_sym_274 (aux_sym_3395 γ)) ∧ W.aux_sym_11009 D ⊆ closure (W.aux_sym_1372 '' {α ∈ aux_sym_3254 D r 3 | ∃ g ∈ S, g.1 = aux_sym_274 α}) := by
  have e2 := (aux_sym_7098.rel 0 1 (by decide)).1
  have f2 := (aux_sym_7098.rel 1 0 (by decide)).1
  simp only [← two_smul ℚ_[r]] at e2 f2
  have hh := (aux_eq_lem_5927 (L := D.L) (Z 0 1) (Z 1 0)).symm
  rw [aux_eq_lem_10312 (Z 1 0) (Z 0 1), mulVec_neg, ← aux_eq_lem_10312] at f2
  generalize ad D.L ℚ_[r] (Z 0 1) *ᵥ Z 1 0 = h at e2 f2 hh
  rw [aux_eq_lem_10312, neg_inj] at e2
  obtain ⟨t, hA⟩ := (aux_lem_24568 ℚ_[r] D.n _ _ _ (aux_sym_7098.aux_sym_209 (by decide)) (aux_sym_7098.aux_sym_209 (by decide)) hh).2 (by rw [← aux_eq_lem_5927, e2, aux_sym_8511]) (by rw [← aux_eq_lem_5927, f2, aux_eq_lem_14178, aux_sym_8511])
  have aux_sym_6227 : Z 0 1 ∈ aux_sym_7418 (ad D.L _ h) 2 := aux_iff_lem_1556.2 (by simpa using e2)
  have ex : ∀ u : ℚ_[r], u ≠ 0 → ∃ s ∈ S, aux_sym_10576 D.L s.1 ∧ ∀ k, ∀ w ∈ aux_sym_7418 (ad D.L _ h) k, s.1 *ᵥ w = u ^ k • w := fun u u0 => by
    have a := h1 0 1 (by decide)
    have b := h1 1 0 (by decide)
    obtain ⟨s, s1, s2⟩ := eq_of_i_sup_lem t u0
    have key : ∀ g : aux_sym_5046 D.n ℚ_[r], (∀ k, ∀ w ∈ aux_sym_7418 (ad D.L _ h) k, g *ᵥ w = u ^ k • w) →
        aux_sym_10576 D.L g ∧ ∀ k, ∀ w ∈ aux_sym_7418 (ad D.L _ h) k, g *ᵥ w = u ^ k • w := fun g e =>
      ⟨(eq_of_i_sup_lem_3 t fun k w m => (s2 k w m).trans (e k w m).symm : s = g) ▸ s1, e⟩
    exact ⟨_, mul_mem (mul_mem (mul_mem (a u) (b (-u⁻¹))) (a u)) (mul_mem (mul_mem (a (-1)) (b 1)) (a (-1))), key _ fun k w m => by
      simpa only [Units.val_mul, aux_sym_8594, aux_sym_10624, aux_sym_8511, neg_one_smul, one_smul, aux_eq_lem_14178] using hA u k w u0 (aux_iff_lem_1556.1 m)⟩
  have aux_sym_9569 : ∀ {s : aux_sym_5046 D.n ℚ_[r]} {u : ℚ_[r]} {w}, s *ᵥ w = u • w → ∀ i : ℕ, s ^ i *ᵥ w = u ^ i • w := fun {s u w} e i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ s, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  have hN : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ aux_sym_7418 (ad D.L _ h) m}, IsNilpotent (ad D.L _ Y) ∧
      ∀ c : ℚ_[r], aux_sym_10624 D (c • Y) ∈ S.toSubmonoid.map (Units.coeHom _) := fun Y ⟨m, m0, w⟩ => ⟨aux_lem_2907 m0 w, fun c => by
    have n := aux_lem_19652 (aux_lem_2907 m0 w) c
    obtain ⟨s, s0, s1, s2⟩ := ex (r ^ m) (zpow_ne_zero _ aux_sym_7933)
    refine ⟨aux_sym_8594 n 1, h2 s s0 _ n ((continuous_eq_lem_7 n).2 ▸ (((continuous_eq_lem_7 n).1.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ((r : ℚ_[r]) ^ m) ^ m) (by
        rw [← _root_.zpow_mul, norm_zpow]; exact zpow_lt_one₀ aux_sym_6612 aux_decl_167 (mul_self_pos.2 m0)))).congr fun i =>
          eq_mul_inv_of_mul_eq (Units.ext (aux_sym_1933 ?_ (aux_lem_19652 n 1) (aux_lem_19652 n _)).symm)), congrArg (aux_sym_10624 D) (one_smul _ _)⟩
    rw [one_smul, ← aux_sym_9569 (s2 m _ (Submodule.smul_mem _ c w)), Units.val_pow_eq_pow_val]
    exact aux_lem_987 s1 i _⟩
  obtain ⟨ε, e0, h_step_45722⟩ := aux_sym_10587 D r _ _ hN (eq_of_submodule_i_sup_lem t aux_sym_6227 aux_sym_7098.all)
  have aux_sym_10648 : ∀ g, Lie.AuxNs120 D.L g → aux_sym_7106 ε g 1 → ∃ u ∈ S, u.1 = g := fun g aux_sym_4870 d => ⟨aux_sym_4870.1.unit, cl.closure_subset
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (h_step_45722 g aux_sym_4870 d)), rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ γ ∈ D.aux_sym_5807 (3 * r ^ j), ∃ g ∈ S, g.1 = aux_sym_274 (aux_sym_3395 γ) := (aux_decl_442 (l := r) 1 e0).exists.imp fun j d γ m => by
    obtain ⟨b, c⟩ := ((aux_lem_8125 D _).1 γ).1 m
    rw [show aux_sym_274 (aux_sym_3395 γ) = aux_sym_7426 ℚ_[r] γ from PadicMatrixNs.aux_eq_lem_14678 γ]
    refine aux_sym_10648 _ ⟨IsUnit.of_mul_eq_one _ (aux_eq_lem_10532 γ).1, aux_eq_lem_13218 b⟩ fun p q => lt_of_le_of_lt ?_ d
    obtain ⟨k, e⟩ := c p q
    rw [show (aux_sym_7426 ℚ_[r] γ - 1) p q = (r : ℚ_[r]) ^ j * (3 * k : ℤ) from
      (congrFun₂ ((map_sub (Int.castRingHom ℚ_[r]).mapMatrix γ.1 1).trans (by rw [map_one]; rfl)) p q).symm.trans
        ((congrArg Int.cast e).trans (by push_cast; ring)), norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (Padic.norm_int_le_one _) (by positivity)
  refine ⟨⟨j, hj⟩, ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := ex r aux_sym_7933
  obtain ⟨a, c1, aux_sym_10146⟩ := aux_decl_305 (K := ℚ_[r]) D.mem h
  obtain ⟨τ, h_step_54365, i, v, v', i0, fx, aux_sym_7835, h_step_34967, aux_sym_3308, aux_sym_1620, e1, cm⟩ := tau D r 3 s.1 a three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 aux_sym_1252.ne)
    ⟨s.isUnit, s1⟩ c1 (fun b m => ⟨(aux_sym_10146 b m).1.elim fun k e => by simpa using s2 0 b (mem_of_i_sup_lem_2 t k e), (aux_sym_10146 b m).2⟩) _ (lt_min e0 one_pos)
  obtain ⟨v, mv, rfl⟩ := aux_sym_10648 v aux_sym_7835 fun p q => (aux_sym_3308 p q).trans_le (min_le_left _ _)
  obtain ⟨-, -, aux_sym_8261, -⟩ := aux_lem_8628 ((aux_sym_580 one_pos).2 fun p q => (aux_sym_1620 p q).trans_le (min_le_right _ _))
  obtain ⟨v', h_step_56152, rfl⟩ := aux_sym_10648 v' h_step_34967 fun p q => (aux_sym_1620 p q).trans_le (min_le_left _ _)
  replace e1 : (v * (s ^ i * v') * v⁻¹).1 = aux_sym_274 τ := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, e1, mul_assoc]; rfl
  refine (aux_sym_3463 D (3 * r ^ j) τ sp (mul_pos three_pos (pow_pos hr.1.pos j)) (aux_lem_33483 h_step_54365) fx fun fin => ?_).trans
    (closure_mono (Set.image_mono fun α m => ?_))
  · obtain ⟨N, aux_sym_3759, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
    have : (v * (s ^ i * v') * v⁻¹) ^ N = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, e1]
      exact (map_pow (Rat.castHom ℚ_[r]).mapMatrix τ N).symm.trans (by rw [e, map_one]; rfl))
    have c : Commute (s ^ i) v' := Commute.pow_left (Units.ext cm) i
    rw [conj_pow, conj_eq_one_iff, c.eq, c.symm.mul_pow, ← pow_mul] at this
    have k : v'.1 ^ N * s.1 ^ (i * N) = 1 := congrArg Units.val this
    have z : ‖(of fun p _ => Z 0 1 p : aux_sym_5046 D.n ℚ_[r])‖ ≤ ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ * ‖(of fun p _ => Z 0 1 p : aux_sym_5046 D.n ℚ_[r])‖ := by
      rw [← norm_smul, ← show s.1 ^ (i * N) * of (fun p _ => Z 0 1 p) = ((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N) • of fun p _ => Z 0 1 p from
        Matrix.ext fun p _ => congrFun (aux_sym_9569 (s2 2 _ aux_sym_6227) (i * N)) p]
      refine (congrArg norm (by rw [← mul_assoc, k, one_mul])).trans_le (aux_sym_1545 (g := v'.1 ^ N) ?_ _)
      exact (norm_pow_le' _ aux_sym_3759).trans (pow_le_one₀ (norm_nonneg _) aux_sym_8261)
    have l1 : ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ < 1 := by
      rw [norm_pow, norm_zpow]; exact pow_lt_one₀ (by positivity) (zpow_lt_one₀ aux_sym_6612 aux_decl_167 two_pos) (mul_pos i0 aux_sym_3759).ne'
    have z0 : (of fun p _ => Z 0 1 p : aux_sym_5046 D.n ℚ_[r]) = 0 := norm_le_zero_iff.1 (by_contra fun n => by nlinarith)
    have := aux_sym_7098.all ⊥ (_root_.funext fun p => congrFun₂ z0 p p) fun b w m => by rw [show w = 0 from m, mulVec_zero]; rfl
    exact sp.1 (_root_.funext fun p => absurd (congrFun (this.ge (x := 1) trivial) p) one_ne_zero)
  obtain ⟨⟨β, b, e⟩, g, c, d⟩ := (Submonoid.closure_le (S := (aux_decl_215 r D 3 ⊓ S.toSubmonoid.map (Units.coeHom _)).comap (aux_decl_38 ℚ_[r]))).2 (by
    rintro _ (rfl | ⟨γ, g, rfl⟩)
    · exact ⟨⟨_, h_step_54365, rfl⟩, _, S.mul_mem (S.mul_mem mv (S.mul_mem (S.pow_mem s0 i) h_step_56152)) (S.inv_mem mv), e1⟩
    · exact ⟨⟨_, aux_mem_lem_1615 hr.1.pos (aux_sym_10111 (dvd_mul_right 3 _) g), rfl⟩, hj γ g⟩) m
  exact ⟨Matrix.map_injective (Rat.cast_injective (α := ℚ_[r])) e ▸ b, g, c, d⟩

end aux_sym_6671.aux_sym_10278.M
