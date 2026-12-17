import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs5903
open Matrix Finset AuxNs2578 AuxNs5426 AuxNs5756 AuxNs6250 aux_sym_6671.L
open aux_sym_10278 (aux_sym_9701 aux_sym_8639)
open W (aux_sym_816 aux_sym_1372)
open aux_sym_7836 (aux_sym_10647)

theorem aux_le_lem_1121 {ι : Type} (S : Finset ι) (r : ι → ι → Prop) (aux_sym_4960 : ∀ a b, r a b → r b a) {Δ : ℕ}
    (h : ∀ b ∈ S, ∀ T ⊆ S, (∀ a ∈ T, r a b) → T.card ≤ Δ) :
    ∃ T ⊆ S, S.card ≤ T.card * (Δ + 1) ∧ ∀ a ∈ T, ∀ b ∈ T, r a b → a = b := by
  classical
  obtain ⟨T, m, k⟩ := exists_max_image (S.powerset.filter fun T => ∀ a ∈ T, ∀ b ∈ T, r a b → a = b) card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at m k
  obtain ⟨m, i⟩ := m
  refine ⟨T, m, (card_le_card fun a ha => by_contra fun d => ?_).trans (card_biUnion_le_card_mul T
    (fun b => insert b (S.filter (r · b))) _ fun b hb => (card_insert_le _ _).trans (Nat.succ_le_succ
      (h b (m hb) _ (filter_subset _ _) fun a m => (mem_filter.1 m).2))), i⟩
  simp only [mem_biUnion, mem_insert, mem_filter, ha, true_and, not_exists, not_and, not_or] at d
  have := k (insert a T) ⟨insert_subset ha m, by
    simp only [mem_insert, forall_eq_or_imp]
    exact ⟨⟨fun _ => trivial, fun b m p => ((d b m).2 p).elim⟩, fun b m => ⟨fun p => ((d b m).2 (aux_sym_4960 _ _ p)).elim, i b m⟩⟩⟩
  rw [card_insert_of_notMem fun m => (d a m).1 rfl] at this
  omega
theorem aux_lem_18931 (a b : ℕ) : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := Nat.divisors_mul a b ▸ card_mul_le
theorem aux_eq_lem_8987 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : aux_sym_3583 c ℝ) : aux_sym_816 (α * β) y = aux_sym_816 α (aux_sym_816 β y) :=
  (congrArg (· *ᵥ y) (aux_eq_lem_15563 _ _)).trans (mulVec_mulVec _ _ _).symm
theorem aux_eq_lem_9037 {n : ℕ} (g : aux_sym_5566 n) (y : aux_sym_3583 n ℝ) : aux_sym_816 g.1 (aux_sym_816 g⁻¹.1 y) = y := by
  rw [← aux_eq_lem_8987, g.mul_inv]; exact (congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y)
theorem aux_eq_lem_9582 {n : ℕ} (γ : aux_sym_5527 n) (y : aux_sym_3583 n ℝ) : aux_sym_816 (aux_sym_9587 γ).1 y = aux_sym_47 γ y := congrArg (· *ᵥ y) (ext fun _ _ => Rat.cast_intCast _)
theorem aux_eq_lem_9720 {D : AuxStruct54} {g : aux_sym_5566 D.n} (h : g ∈ G D.L ℚ) (y v : aux_sym_3583 D.n ℝ) : aux_sym_8639 D (aux_sym_816 g.1 y) (aux_sym_816 g.1 v) = aux_sym_8639 D y v := by
  have i : aux_sym_4062 g.1 * aux_sym_4062 g⁻¹.1 = 1 := by rw [← aux_eq_lem_15563, g.mul_inv, aux_eq_lem_4667]
  have k : aux_sym_10576 D.L (aux_sym_4062 g.1) := fun a => (aux_lem_31391 (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft ℝ (aux_sym_4062 g.1) ∘ₗ aux_sym_5248 D.L ℝ)
    (LinearMap.mulRight ℝ (aux_sym_4062 g.1) ∘ₗ aux_sym_5248 D.L ℝ ∘ₗ (aux_sym_4062 g.1).mulVecLin))).2 (fun b _ => by
      change aux_sym_4062 g.1 * ad D.L ℝ (aux_sym_8218 b) = ad D.L ℝ (aux_sym_4062 g.1 *ᵥ aux_sym_8218 b) * aux_sym_4062 g.1
      rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, ← aux_eq_lem_15563, show aux_sym_10576 D.L g.1 from h.1.1]) aux_lem_29828
  change (aux_sym_4062 g.1 *ᵥ v) ⬝ᵥ -(_ * aux_sym_2332 D.L (aux_sym_4062 g.1 *ᵥ y)) *ᵥ aux_sym_4062 g.1 *ᵥ v = v ⬝ᵥ -(_ * aux_sym_2332 D.L y) *ᵥ v
  rw [k.aux_sym_2332 i, mulVec_mulVec, neg_mul, mul_assoc, mul_assoc, mul_eq_one_comm.1 i, mul_one, ← vecMul_transpose, ← dotProduct_mulVec,
    mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, k.aux_sym_9261 i]
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q c₁ C C' q₁ : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s} (κ : AuxNs6178 τ c₁ C C' q₁)
theorem aux_eq_lem_13677 {d : aux_sym_5566 κ.D₁.n} (h : aux_sym_9701 d.1 * κ.b.J * i.e = κ.b.J * i.e) (l : aux_sym_7730) : (aux_sym_8265 l d).1 * κ.g.e l = κ.g.e l := by
  by_cases m : l ∈ τ.𝓛
  swap
  · rw [(κ.off l m).2.2.1, mul_zero]
  obtain ⟨-, -, -, e, -, -, aux_sym_3262⟩ := κ.on l m
  refine e ▸ Matrix.map_injective (τ.v l).κ.injective (Matrix.map_mul.trans ?_)
  rw [show (aux_sym_8265 l d).1.map (τ.v l).κ = aux_sym_9701 d.1 from ext fun _ _ => map_ratCast (τ.v l).κ _]
  change _ = (κ.d l m).e.map _
  rw [sum_eq_of_matrix_complex_lem_25 κ.b ((κ.d l m).e.map _), Matrix.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases o : ∃ ρ, (τ.v l).AuxNs399 ρ ∧ aux_sym_9214 i.F σ ρ
  · obtain ⟨ρ, aux_sym_7769, aux_sym_4870⟩ := o
    rw [show κ.b.J'.map σ = κ.b.J'.map ρ from ext fun x y => aux_sym_4870 _ (κ.b.rat.2.1 x y), show κ.b.J.map σ = κ.b.J.map ρ from
      ext fun x y => aux_sym_4870 _ (κ.b.rat.1 x y), show (κ.d l m).e.map (τ.v l).κ = ((κ.d l m).e.map (τ.v l).κ).map ρ from
      ext fun _ _ => (aux_sym_7769 _).symm, ← eq_of_matrix_lem_109 d.1 ρ, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, aux_sym_3262.on.2.1,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  · rw [← (κ.d l m).cut.2.2.1, Matrix.map_mul, ← Matrix.mul_assoc (κ.b.J'.map σ), (aux_sym_3262.off σ o).1, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero]
theorem aux_decl_212 (aux_sym_2094 : coprimeNormDef) (ex : auxDef_10730) {g : aux_sym_5046 D.n ℚ} {P : ℕ} (h : D.Hom D g) (d : aux_sym_10647 P g) (e : aux_sym_7836.Eqv (i.p * i.p') (κ.M ^ 3) g 1)
    (p : ∀ l : aux_sym_7730, l.1 ∣ P → l.1 ∣ i.p * i.p') : ∃ g₁ ∈ Q κ.D₁, g₁.1 * aux_sym_7081 ℚ κ.b.ι = aux_sym_7081 ℚ κ.b.ι * g ∧ ∀ l : aux_sym_7730,
      aux_sym_5701 (aux_sym_10744 l) ‖(P : ℚ_[l])‖⁻¹ (aux_sym_8265 l g₁) ∧ (¬ l.1 ∣ i.p * i.p' → aux_sym_8265 l g₁ ∈ aux_sym_10459 κ.D₁.L (aux_sym_10744 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖) := by
  obtain ⟨j, A, e⟩ := e
  obtain ⟨k, hk⟩ := κ.g.pos.2.2.1.trans (dvd_pow_self κ.M three_ne_zero)
  obtain ⟨g, aux_sym_883, rfl⟩ := (aux_sym_2094 D).2.2 _ g h s.hy.2.2.2.2.2.1 ⟨j, (k : ℤ) • A, by
    rw [e, hk, Nat.cast_mul, mul_smul]; congr 1; ext; simp only [aux_sym_7836.aux_sym_3395, map_apply, Matrix.smul_apply]; simp⟩
  obtain ⟨g₁, g1, g2, aux_sym_8244⟩ := eq_of_complex_lem_18 κ.b aux_sym_2094 ex s.aux_sym_5284.1.fa.2.2.1 aux_sym_883
  refine ⟨g₁, g1, g2, fun l => ?_⟩
  have b := ((aux_sym_2094 D).2.1 P g d.1).1.2 d l
  replace b : aux_sym_5701 (aux_sym_10744 l) _ (aux_sym_8265 l g₁) := ⟨(aux_sym_8244 l).1 ▸ aux_lem_17352 _ b.1 (by positivity), (aux_sym_8244 l).2 ▸ aux_lem_17352 _ b.2 (by positivity)⟩
  have n1 : ∀ N : ℕ, ¬ l.1 ∣ N → ‖(N : ℚ_[l])‖ = 1 := fun N h => by
    rw [aux_sym_2804 l (N := N) (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero _)), Nat.factorization_eq_zero_of_not_dvd h, pow_zero, inv_one]
  refine ⟨b, fun o => (aux_iff_lem_1094 (norm_nonneg _)).2 ⟨((aux_sym_2094 _).1 _ g1.1).1 l, by rwa [n1 P (mt (p l) o), inv_one] at b, ?_⟩⟩
  have : aux_sym_8736 (aux_sym_10744 l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ ((aux_sym_8265 l g).1 - 1) := fun x y => by
    have := congrArg (fun a : ℚ => ‖(a : ℚ_[l])‖) (congrFun₂ e x y)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, n1 _ o, one_pow,
      one_mul, aux_sym_7836.aux_sym_3395, map_apply, Rat.cast_intCast] at this
    change ‖((aux_sym_8265 l g).1 - 1) x y‖ ≤ _
    refine le_trans (le_of_eq (congrArg norm ?_)) (this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)))
    rw [Matrix.sub_apply, Matrix.sub_apply, Rat.cast_sub, one_apply, one_apply, apply_ite (Rat.cast : ℚ → ℚ_[l]), Rat.cast_one,
      Rat.cast_zero]
    rfl
  have aux_sym_9003 : κ.b.ext ℚ_[l] 1 = 1 := by
    have := aux_eq_lem_62 κ.b (Int.castRingHom ℚ_[l]) 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), show κ.b.ext ℤ 1 = 1 from (sum_congr rfl fun _ _ => by
      rw [Matrix.mul_one]; rfl).trans κ.b.one.1,
      Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this.symm
  rw [(aux_sym_8244 l).1, ← aux_sym_9003, aux_sym_7990.ext, aux_sym_7990.ext, ← sum_sub_distrib]
  simpa only [aux_sym_7990.ext, Matrix.mul_sub, Matrix.sub_mul] using aux_lem_17352 κ.b this (norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem aux_sym_1704 (aux_sym_6198 : aux_sym_8085) (aux_sym_6682 : aux_sym_7659) (sc : aux_sym_3096) (aux_sym_9945 : auxDef_4130) (aux_sym_2094 : coprimeNormDef) (ex : auxDef_10730) (aux_sym_7617 : auxDef_7153) : auxDef_11956 := by
  intro c c₁
  obtain ⟨a₁, aux_sym_6198⟩ := aux_sym_6198 c c₁
  obtain ⟨a₂, aux_sym_6682⟩ := aux_sym_6682 c c₁
  obtain ⟨a₃, sc⟩ := sc c c₁
  obtain ⟨cm, aux_sym_9945⟩ := aux_sym_9945 (c₁ + 1)
  refine ⟨a₁ + a₂ + a₃, fun C C' hC => ?_⟩
  obtain ⟨aux_sym_5702, aux_sym_6198⟩ := aux_sym_6198 C C' (by omega)
  obtain ⟨aux_sym_1352, aux_sym_6682⟩ := aux_sym_6682 C C' (by omega)
  obtain ⟨aux_sym_5653, sc⟩ := sc C C' (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (C' + 2) + 1 := ⟨_, rfl⟩
  refine ⟨(e₁ + cm + 1) * aux_sym_5702 + (e₁ * aux_sym_5653 + 1 + 1 + 1 + 1) * cm + ((1 + ((C' + 2) * 2 + 4)) * aux_sym_1352 + 0 + 1),
    fun D D' i q s τ q₁ κ hf E Z r R R' r1 ⟨r2, aux_sym_1252⟩ aux_sym_7269 aux_sym_5944 hr g hg => ?_⟩
  replace aux_sym_6198 := aux_sym_6198 D D' i q s τ q₁ κ hf
  replace aux_sym_9945 := aux_sym_9945 κ.D₁ (by have := κ.num.2.1; omega)
  obtain ⟨-, -, -, pp, h_step_16599, -, -, -, ⟨aux_sym_3759, -⟩, -⟩ := s.hy
  have q0 := κ.b.aux_sym_10091.2.1
  have M0 := κ.g.pos.2.1
  have aux_sym_5432 : 0 < E := let ⟨_, _, h, _⟩ := hg 0; (pow_pos pp.pos _).trans_le h
  have aux_sym_5670 : 2 ≤ q₁ + E := by omega
  obtain ⟨P, hP⟩ : ∃ x, x = i.p ^ Nat.log i.p E * i.p' ^ Nat.log i.p' E := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ mul_pos (pow_pos pp.pos _) (pow_pos h_step_16599.pos _)
  have b₂ : q₁ ^ C' * P ≤ (q₁ + E) ^ (C' + 2) := by
    rw [pow_add, hP, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul ((Nat.pow_log_le_self _ aux_sym_5432.ne').trans (by omega))
      ((Nat.pow_log_le_self _ aux_sym_5432.ne').trans (by omega)))
  have b₁ : q₁ ≤ (q₁ + E) ^ 1 := by rw [pow_one]; omega
  have b₃ := h₁ ▸ aux_le_lem_4116 aux_sym_5670 b₁ b₂
  choose g₁ g1 g2 aux_sym_8244 using fun a : aux_sym_5566 κ.D₁.n => let ⟨x, y, hx, hy, h, d, e⟩ := hg (a⁻¹.1 * aux_sym_7081 ℚ κ.b.ι)
    aux_decl_212 κ aux_sym_2094 ex h (aux_lem_32512 d ((mul_dvd_mul (pow_dvd_pow _ (Nat.le_log_of_pow_le pp.one_lt hx))
      (pow_dvd_pow _ (Nat.le_log_of_pow_le h_step_16599.one_lt hy))).trans hP.symm.dvd) P0) e fun l h => ((Nat.Prime.dvd_mul l.2).1 (hP ▸ h)).elim
        (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _
  obtain ⟨A, hA⟩ : ∃ A : aux_sym_5566 κ.D₁.n → aux_sym_5527 κ.D₁.n → aux_sym_5566 κ.D₁.n, ∀ a γ, A a γ = (g₁ a)⁻¹ * a * aux_sym_9587 γ := ⟨_, fun _ _ => rfl⟩
  have lv := fun γ (m : γ ∈ κ.g.Γ) => (((aux_sym_2094 κ.D₁).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ, m.1, rfl⟩
  have aux_sym_4464 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, A a γ ∈ Q κ.D₁ := fun a m γ k => hA a γ ▸ mul_mem (mul_mem (inv_mem (g1 a)) (r2 m).1) (lv γ k).1
  have Ab : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : aux_sym_7730, aux_sym_5701 (aux_sym_10744 l) ‖((P * κ.M : ℕ) : ℚ_[l])‖⁻¹ (aux_sym_8265 l (A a γ)) := fun a m γ k l => by
    rw [hA, map_mul, map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv, ← mul_one (_ * _ : ℝ)]
    exact aux_lem_9406 (aux_lem_9406 ⟨(aux_sym_8244 a l).1.2, (aux_sym_8244 a l).1.1⟩ (((aux_sym_2094 _).2.1 _ a M0).1.2 ((aux_sym_7617 _ _ _ _ κ.g).2.1 a (r2 m)) l) (by positivity)
      (by positivity)) ((aux_iff_lem_1094 (norm_nonneg _)).1 ((lv γ k).2 l)).2.1 (by positivity) one_pos.le
  have h_step_51573 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : aux_sym_7730, ¬ l.1 ∣ i.p * i.p' → (aux_sym_8265 l a)⁻¹ * aux_sym_8265 l (A a γ) ∈ κ.g.K' l := fun a m γ k l o => by
    obtain ⟨x, x1, aux_sym_9368⟩ := (r2 m).2 l
    simpa [hA, mul_assoc] using mul_mem (mul_mem (mul_mem (inv_mem aux_sym_9368) (aux_sym_2842 κ.g l x1 (inv_mem ((aux_sym_8244 a l).2 o)))) aux_sym_9368)
      (show aux_sym_8265 l (aux_sym_9587 γ) ∈ _ from Subgroup.mem_iInf.1 k.2 l)
  have h_step_25320 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, κ.aux_sym_1065 (q₁ ^ C' * P) (A a γ) := fun a m γ k => ⟨aux_sym_4464 a m γ k, by positivity, fun l => ⟨fun o =>
    aux_lem_804 (Ab a m γ k l) (by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_inv, mul_inv, mul_comm, aux_sym_2804 l M0, Nat.cast_pow, norm_pow, aux_sym_2804 l q0,
        inv_pow, inv_inv, inv_inv, ← pow_mul']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (aux_decl_269 l).le (aux_le_lem_649 κ o)) (by positivity)), fun o =>
    let ⟨x, x1, aux_sym_9368⟩ := (r2 m).2 l; ⟨x, x1, by simpa [mul_assoc] using mul_mem aux_sym_9368 (h_step_51573 a m γ k l (τ.pl l o).1)⟩⟩⟩
  have aux_sym_9003 := one_mem κ.g.Γ
  have pa : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, aux_decl_381 κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm → κ.aux_sym_6463 (A a γ * (A a' 1)⁻¹).1 :=
    fun a m a' m' γ k h => aux_sym_6198 _ cm _ _ (h_step_25320 a m γ k) (h_step_25320 a' m' 1 aux_sym_9003) h (((aux_sym_32 (aux_le_lem_4116 aux_sym_5670 b₃ (aux_sym_1813 aux_sym_5670 cm)) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt aux_sym_7269)
  have aux_sym_3582 : κ.x' ∈ κ.D₁.X := κ.b.aux_sym_10091.2.2.1.2.2.2.1 _ s.aux_sym_638.2.1.pt.1.1
  have hom := fun a (m : a ∈ Q κ.D₁) => (((aux_sym_2094 _).1 a m.1).2.1.1 m).2.2
  have aux_sym_10448 : ∀ (Y : ℕ) (x : ℝ), Y ≤ Z → Z * x < 1 → Y * x < 1 := fun Y x h k => (le_total 0 x).elim (fun p =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) p).trans_lt k) fun p => (mul_nonpos_of_nonneg_of_nonpos Y.cast_nonneg p).trans_lt one_pos
  have nb : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, Z * aux_sym_8639 _ (aux_sym_816 (A a 1)⁻¹.1 κ.x') (aux_sym_47 γ (aux_sym_816 (A a' 1)⁻¹.1 κ.x') - aux_sym_816 (A a 1)⁻¹.1 κ.x') < 1 →
      ∀ j ≤ c₁ + 1, aux_decl_381 κ.D₁ κ.x' ((A a γ * (A a' 1)⁻¹) ^ j) ≤ cm := fun a m a' m' γ k h =>
    (aux_sym_9945 _ aux_sym_3582 _ (hom _ (mul_mem (aux_sym_4464 a m γ k) (inv_mem (aux_sym_4464 a' m' 1 aux_sym_9003))))).1 (by
      have := (aux_sym_10448 1 _ ((Nat.one_le_pow _ _ (by omega)).trans aux_sym_5944) h).le
      rwa [← aux_eq_lem_9720 (aux_sym_4464 a m 1 aux_sym_9003).1, aux_eq_lem_9037, Nat.cast_one, one_mul, show aux_sym_816 _ (_ - _) = aux_sym_816 _ _ - aux_sym_816 _ _ from mulVec_sub _ _ _,
        aux_eq_lem_9037, ← aux_eq_lem_9582, ← aux_eq_lem_8987, ← aux_eq_lem_8987, ← Units.val_mul, ← Units.val_mul, show A a 1 * aux_sym_9587 γ = A a γ by simp [hA]] at this)
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := aux_le_lem_1121 R' (fun a a' => ∃ γ ∈ κ.g.Γ, aux_decl_381 κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm) (fun a a' ⟨γ, k, h⟩ =>
    ⟨γ⁻¹, inv_mem k, by
      rwa [show A a' γ⁻¹ * (A a 1)⁻¹ = (A a γ * (A a' 1)⁻¹)⁻¹ by simp [hA, mul_assoc], aux_decl_381, inv_inv, mul_assoc (_ * _), trace_mul_comm,
        ← mul_assoc]⟩) (Δ := (2 * (P * κ.M * (P * κ.M)).divisors.card) ^ aux_sym_1352) fun a' m' T aux_sym_7674 h => by
    choose! γ h_step_37974 h_step_44019 using h
    refine Nat.cast_le.1 ((Set.encard_coe_eq_coe_finsetCard T).ge.trans ((aux_sym_6682 D D' i q s τ q₁ κ _ (by positivity)).trans'
      (Set.encard_le_encard_of_injOn
      (f := fun a => aux_sym_9701 (A a (γ a) * (A a' 1)⁻¹)⁻¹.1 * κ.b.J * i.e) (fun a m => ⟨_, mul_mem (aux_sym_4464 a (aux_sym_7674 m) _ (h_step_37974 a m))
        (inv_mem (aux_sym_4464 a' m' 1 aux_sym_9003)), ((aux_sym_2094 _).2.1 _ _ (by positivity)).1.1 fun l => ?_, pa a (aux_sym_7674 m) a' m' _ (h_step_37974 a m) (h_step_44019 a m), rfl⟩)
      fun a m b k e => aux_sym_1252 a (aux_sym_7674 m) b (aux_sym_7674 k) fun l hl => ?_)))
    · rw [map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv]
      exact aux_lem_9406 (Ab a (aux_sym_7674 m) _ (h_step_37974 a m) l) ⟨(Ab a' m' 1 aux_sym_9003 l).2, (Ab a' m' 1 aux_sym_9003 l).1⟩ (by positivity) (by positivity)
    have o : ¬ l.1 ∣ i.p * i.p' := fun o => l.2.ne_one (Nat.eq_one_of_dvd_coprimes κ.num.2.2.2.1 ((κ.g.pos.2.2.2 l).1 hl) o)
    refine ⟨aux_sym_8265 l (A b (γ b) * (A a (γ a))⁻¹), ((aux_sym_2094 _).1 _ (mul_mem (aux_sym_4464 b (aux_sym_7674 k) _ (h_step_37974 b k)) (inv_mem (aux_sym_4464 a (aux_sym_7674 m) _ (h_step_37974 a m)))).1).1 l,
      aux_eq_lem_13677 κ ?_ l, (κ.g.lo l).aux_sym_5807.1 (by
        simpa [mul_assoc] using mul_mem (h_step_51573 b (aux_sym_7674 k) _ (h_step_37974 b k) l o) (inv_mem (h_step_51573 a (aux_sym_7674 m) _ (h_step_37974 a m) l o)))⟩
    have := congrArg (aux_sym_9701 (A b (γ b) * (A a' 1)⁻¹).1 * ·) e
    simp only [← Matrix.mul_assoc, ← aux_eq_lem_11993, ← Units.val_mul, mul_inv_cancel, Units.val_one, aux_lem_13646, Matrix.one_mul] at this
    rwa [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at this
  have eq : ∀ a ∈ T, ∀ a' ∈ T, ∀ γ ∈ κ.g.Γ, _ → a = a' := fun a m a' m' γ k h =>
    aux_sym_9222 a m a' m' ⟨γ, k, pow_one (A a γ * _) ▸ nb a (t1 m) a' (t1 m') γ k h 1 (by omega)⟩
  classical
  refine ⟨T.image fun a => aux_sym_816 (A a 1)⁻¹.1 κ.x', ?_, forall_mem_image.2 fun a m => ⟨(hom _ (inv_mem (aux_sym_4464 a (t1 m) 1 aux_sym_9003))).2 _ aux_sym_3582,
    forall_mem_image.2 fun a' m' γ k h => ?_⟩, forall_mem_image.2 fun a m => ⟨_, mem_image_of_mem _ (r1 (t1 m)), by
      rw [Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, aux_eq_lem_8987, ← Units.val_mul, hA]; simp [AuxNs6178.x']⟩⟩
  · rw [card_image_of_injOn fun a m a' m' e => eq a m a' m' 1 aux_sym_9003 (by
      rw [show aux_sym_816 (A a' 1)⁻¹.1 κ.x' = _ from e.symm]; simp [aux_sym_47, aux_sym_8639])]
    have aux_sym_8380 : 0 < i.N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 aux_sym_3759.ne'⟩
    have u1 := Nat.le_mul_of_pos_right (q₁ + E) aux_sym_8380
    have aux_sym_8753 := aux_sym_5670.trans u1
    refine Nat.le_of_mul_le_mul_right (hr.trans (t2.trans (Nat.mul_le_mul_left _ ((aux_le_lem_4116 aux_sym_8753 (aux_sym_32 (a := 1 + ((C' + 2) * 2 + 4)) ?_ _)
      (pow_zero _).ge).trans (Nat.pow_le_pow_right (by omega) (by omega)))))) (by positivity)
    have aux_sym_3308 := mul_dvd_mul_left P (κ.num.2.2.2.2.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
      (prod_mem_of_finset_lem_20 _ _ fun l m => (τ.pl l m).2.2.1) 2)))
    have := aux_lem_18931 i.N i.N
    rw [pow_add, pow_one, pow_add]
    refine Nat.mul_le_mul aux_sym_8753 ((card_le_card (Nat.divisors_subset_of_dvd (n := (q₁ ^ C' * P) ^ 2 * (i.N * i.N * (i.N * i.N)))
      (by positivity) ((mul_dvd_mul aux_sym_3308 aux_sym_3308).trans (dvd_of_eq (by ring))))).trans ((aux_lem_18931 _ _).trans (Nat.mul_le_mul
        ((Nat.card_divisors_le_self _).trans (aux_sym_32 (b₂.trans (Nat.pow_le_pow_left u1 _)) 2)) ((aux_lem_18931 _ _).trans
          ((Nat.mul_le_mul this this).trans (le_trans (le_of_eq (by ring))
            (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) 4)))))))
  obtain rfl := eq a m a' m' γ k h
  have aQ := aux_sym_4464 a (t1 m) 1 aux_sym_9003
  obtain ⟨v, v1, v2, v3, aux_sym_5719⟩ := (aux_sym_9945 (aux_sym_816 (A a 1)⁻¹.1 κ.x') ((hom _ (inv_mem aQ)).2 _ aux_sym_3582) _ (hom _ (lv γ k).1)).2 ((q₁ + q₁ ^ C' * P) ^ aux_sym_5653) ⟨γ, k.1, rfl⟩ (by
    rw [aux_eq_lem_9582]
    exact_mod_cast aux_sym_10448 _ _ (((aux_sym_32 (aux_le_lem_4116 aux_sym_5670 (aux_le_lem_4116 aux_sym_5670 (aux_sym_32 b₃ aux_sym_5653) ((Nat.le_of_dvd q0 (Int.natAbs_dvd_natAbs.2
      κ.b.aux_sym_10091.2.2.2.1)).trans b₁)) (aux_sym_5670.trans_eq (pow_one _).symm)) cm).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans aux_sym_5944) h)
  have ae := aux_sym_10576.aux_eq_lem_13733 (show aux_sym_10576 κ.D₁.L (A a 1).1 from aQ.1.1.1) (A a 1).mul_inv (aux_sym_7755 v)
  refine ⟨Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((congrArg Units.val (aux_sym_5719 (sc D D' i q s τ q₁ κ _ _ v _
    (h_step_25320 a (t1 m) 1 aux_sym_9003) rfl (v1.imp fun j e => by rw [ae, Units.conj_pow, e, mul_zero, zero_mul]) ?_ (by
      rw [← aux_eq_lem_9720 aQ.1, aux_eq_lem_9037] at v3
      rw [← eq_of_matrix_lem_481]; exact_mod_cast v3)))).trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)), rfl⟩
  rw [ae]
  refine Submodule.span_induction (p := fun X _ => κ.aux_sym_6463 ((A a 1).1 * X * (A a 1)⁻¹.1)) ?_ (fun j _ b _ => by simp [aux_sym_9701])
    (fun X Y _ _ p p' j o b u => ?_) (fun z X _ p j o b u => ?_) v2
  · rintro _ ⟨j, hj, rfl⟩
    have e : A a (γ ^ j) = A a 1 * aux_sym_9587 γ ^ j := by simp [hA]
    have := pa a (t1 m) a (t1 m) _ (pow_mem k j) (by
      rw [e, ← conj_pow, show A a 1 * aux_sym_9587 γ = A a γ by simp [hA]]; exact nb a (t1 m) a (t1 m) γ k h j hj)
    rwa [e] at this
  · rw [mul_add, add_mul, show aux_sym_9701 (_ + _) = aux_sym_9701 _ + aux_sym_9701 _ from Matrix.map_add _ Rat.cast_add _ _, Matrix.mul_add, Matrix.add_mul,
      add_mulVec, p j o b u, p' j o b u, add_zero]
  · rw [mul_smul_comm, smul_mul_assoc, show aux_sym_9701 (z • _) = (z : ℂ) • aux_sym_9701 _ from ext fun _ _ => Rat.cast_mul _ _, Matrix.mul_smul,
      Matrix.smul_mul, smul_mulVec, p j o b u, smul_zero]

end aux_sym_6671.aux_sym_6929.AuxNs5903
