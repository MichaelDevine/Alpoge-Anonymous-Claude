import Proofs.Valuation.ValuationPolyMatrixDefs2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Padic.PadicMatrixDet10
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.B
open Matrix AuxStruct54 K
open aux_sym_7836 (AuxNs34 aux_sym_3395)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_9078 (aux_sym_5591)
variable {D : AuxStruct54} {p N : ℕ} {a b t t' κ γ : aux_sym_5046 D.n (aux_sym_1633 p)} [Fact p.Prime] {C : D.AuxNs171}
variable {e : aux_sym_6649 D C p} {P Q P' Q' : aux_sym_3628 e}
namespace AuxStruct224
variable (k : AuxStruct224 e)
include k
end AuxStruct224
variable (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : polyDetSubmonoidDef) (aux_sym_3546 : subringComplexDef_12) (aux_sym_8571 : auxDef_13442) (red : auxDef_6625) (aux_sym_2177 : ringHomDef_84)
include aux_sym_9735 aux_sym_3150 aux_sym_3546 aux_sym_8571 red aux_sym_2177
abbrev aux_sym_6514 (r n N₀ n₀ : ℕ) : ℕ := r + ((3 * n₀ ^ 2) ^ (n * n)).factorial * r + ((2 + n₀ ^ 2) * n * n + (3 * n₀ ^ 2 * n * n + (2 * n * n + N₀)))
theorem prime_le_lem_6 (D : AuxStruct54) (C : D.AuxNs171) (g : AuxStruct292 D C) (s : Top.auxDef_13952 D) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 C).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 g))) (aux_sym_4729.Y.aux_sym_326 12) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => ∃ F ≤ c, ∀ (p : ℕ) [Fact p.Prime] (e : aux_sym_6649 D C p),
    e.toAuxStruct292 = g → c < p → ∀ n₀ M N, aux_sym_8368 e n₀ M N ((M * N * p) ^ aux_sym_6514 (C.r 3) D.n F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, aux_sym_2177⟩ := aux_sym_2177 D C g s
  obtain ⟨N₀, -, aux_sym_9982⟩ := aux_lt_lem_695 aux_sym_3150 aux_sym_3546 g
  refine ⟨c₁ + c₂ + 3 + N₀, N₀, by omega, fun p _ e eg l n₀ M N γ θ ι S P a lv card aux_sym_2703 h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  unfold aux_sym_6514 at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, aux_sym_1252⟩ := red p e eg (by omega)
  replace aux_sym_2177 := aux_sym_2177 p e eg (by omega) 1
  rw [pow_one] at aux_sym_2177
  have k : AuxStruct224 e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (aux_sym_1252 _ _ _ _ a).2.2.1,
    fun a => (aux_sym_2177 _).1 _ _ _ a, fun a b => (((aux_sym_2177 _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := aux_lem_9409 p
  obtain ⟨-, cl, aux_sym_446⟩ := aux_sym_9982 p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have aux_sym_3759 := (h i₀ m₀).2.2.2.2.1
  have h_step_54540 := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ aux_sym_2902 D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ aux_sym_2902 D p, (a i)⁻¹ * t * a i ∈ aux_sym_2902 D p := fun i t m => aux_mem_lem_2510 (aux_mem_lem_2510 (aux_eq_lem_11680 h3 (ga i)).2 m) (ga i)
  choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 aux_sym_4065 using fun i : S => k.norm (ga i) aux_sym_2703 (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 aux_sym_9368 aux_sym_9616 using fun i : S => k.aux_decl_66 (aux_sym_1492 i) (aux_sym_4257 i) (gc i _ h_step_54540) (aux_sym_9620 i) (aux_mem_lem_1224 h3 (gc i _ h_step_54540) fun j => by
    rw [aux_eq_lem_13971 (aux_eq_lem_4967 h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at aux_sym_9616
  obtain ⟨R, aux_sym_6736, aux_sym_7689⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have aux_sym_1305 : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ aux_sym_1305 (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ aux_sym_1305 (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ aux_sym_8795 D p 3, aux_sym_22 (Q i) ((Q j).aux_decl_212 κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, aux_sym_7689 _ (aux_sym_9616 i j)⟩), fun i j c => k.aux_mem_lem_1931 (aux_sym_4257 i) (aux_sym_4257 j) ((e.aux_sym_9828.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (aux_lem_823 _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [aux_sym_9368] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ aux_sym_5336 aux_sym_5555 using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos aux_sym_3759 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨h_step_21435, hκ⟩ := aux_sym_205 D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨h_step_16219, hγ⟩ := aux_sym_205 D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨h_step_53260, hθ⟩ := aux_sym_205 D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, h_step_21435 (κ i),
      h_step_16219 ((n₀ : aux_sym_1633 p) • ((a i)⁻¹ * γ * a i)), h_step_53260 ((N : aux_sym_1633 p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have aux_sym_7414 := Nat.le_of_dvd lv.1 lv.2.1
    have aux_sym_3055 : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 aux_sym_3759)
    have aux_sym_2416 : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have aux_sym_9490 := (Nat.mul_le_mul_right (N ^ 2) aux_sym_7414).trans aux_sym_2416
    have aux_sym_4648 := aux_sym_6736.trans (Nat.pow_le_pow_left aux_sym_3055 f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card aux_sym_3055 aux_sym_2416 aux_sym_9490 aux_sym_4648
    refine lt_of_le_of_lt ?_ card
    have h_step_39768 : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have aux_sym_2875 := (Nat.mul_le_mul aux_sym_2416 (h_step_39768 (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have aux_sym_4409 := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (h_step_39768 _) (Nat.pow_le_pow_left aux_sym_4648 _)) (Nat.mul_le_mul (aux_sym_4409 _ _ aux_sym_2875) (Nat.mul_le_mul
      (aux_sym_4409 _ _ (h_step_39768 _)) (Nat.mul_le_mul (aux_sym_4409 _ _ aux_sym_9490) (h_step_39768 _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := E
  have v := aux_lem_25151 h3 (aux_mem_lem_2709 (one_dvd _) (aux_sym_5336 i)) (aux_mem_lem_2709 (one_dvd _) (aux_sym_5336 j)) (hκ _ _ (aux_iff_lem_890.2 fun _ => aux_lem_12701 (aux_sym_5336 i))
    (aux_iff_lem_890.2 fun _ => aux_lem_12701 (aux_sym_5336 j)) e2)
  have r := k.hk (aux_eq_lem_11680 h3 (aux_sym_5336 j).1).2 (k.trans (k.symm (aux_sym_5555 i)) (e1 ▸ aux_sym_5555 j))
  rw [aux_eq_lem_12382, aux_eq_lem_12382, aux_eq_lem_4967 h3 (aux_sym_5336 j).1, aux_eq_lem_9541] at r
  have v' := aux_mem_lem_2709 ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := aux_lem_7529 h3 (aux_sym_1492 i)
  obtain ⟨B, fb, -⟩ := aux_lem_7529 h3 (aux_sym_1492 j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, aux_sym_5663⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, aux_mem_lem_2709 ((dvd_mul_right _ _).mul_right _) v, ?_, k.aux_decl_16 (ga i) (ga j) (k.aux_lem_290 (gc i _ h_step_54540)
    (gc j _ h_step_54540) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 aux_sym_7858.symm) (aux_mem_lem_2709 (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (aux_sym_9620 i _ fa) (aux_sym_9620 j _ fb)
    (k.aux_lem_15621 r (fa.aux_decl_212 _) fb)), k.aux_decl_16 (ga i) (ga j) (k.aux_lem_290 (gc i _ aux_sym_2703) (gc j _ aux_sym_2703) d2 aux_sym_5663 (hθ _ _ aux_sym_5663.2.2.1 d2.2.2.1 aux_sym_755.symm) v' r
    (aux_sym_4065 i) (aux_sym_4065 j) r), ?_⟩
  · have := aux_sym_446 _ _ (aux_lem_20668 h3 (aux_mem_lem_2510 (ga i) (aux_sym_5336 i).1)) (aux_lem_20668 h3 (aux_mem_lem_2510 (ga j) (aux_sym_5336 j).1)) aux_sym_6595
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (aux_iff_lem_1254 h3 aux_sym_9735 aux_sym_3150 aux_sym_3546 (aux_sym_8571 D _ s g.aux_sym_7269).1 e q).2 ⟨aux_mem_lem_2510 (aux_mem_lem_2510 (ga i) v.1) (aux_eq_lem_11680 h3 (ga j)).2, this⟩
  · have := k.hk (aux_eq_lem_11680 h3 (ga j)).2 (aux_sym_4429 ((aux_sym_1323 i).aux_decl_212 _) (aux_sym_1323 j) r)
    rwa [aux_eq_lem_12382 (P j), aux_eq_lem_4967 h3 (ga j), aux_eq_lem_9541, aux_eq_lem_12382 (P i), aux_eq_lem_12382] at this
theorem aux_lem_29292 : finsetCardDef_24 := fun D C g s => let (.intro (b := _) c ⟨_, _, h⟩) := prime_le_lem_6 aux_sym_9735 aux_sym_3150 aux_sym_3546 aux_sym_8571 red aux_sym_2177 D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem aux_lem_14147 (n₀ : ℕ) : AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 13)) (Sₜ := aux_sym_4729.Y.aux_sym_10453 n₀) fun {_ _ p _} e c => ∀ M N, aux_sym_8368 e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let (.intro (b := _) c ⟨F, hF, h⟩) := prime_le_lem_6 aux_sym_9735 aux_sym_3150 aux_sym_3546 aux_sym_8571 red aux_sym_2177 D C g s
  have := aux_sym_4729.Y.aux_sym_6738.aux_sym_3724 hF
  ⟨c + 1 + aux_sym_6514 (C.r 3) D.n F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) aux_decl_168.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem aux_lem_27262 : finsetCardDef_35 := fun D C g s => (aux_lem_14147 aux_sym_9735 aux_sym_3150 aux_sym_3546 aux_sym_8571 red aux_sym_2177 1 D C g s).aux_lem_508 fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, aux_lem_13843 v, w⟩⟩
end aux_sym_6671.aux_sym_4504.B
