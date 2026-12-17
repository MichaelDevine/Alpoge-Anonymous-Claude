import Proofs.NumberField.NumberFieldMatrixFinrank52

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2832.aux_sym_7288 (complexDef_631 aux_sym_9507 aux_sym_638 aux_decl_224 matrixComplexDef_29)
open aux_sym_2859 (aux_sym_165 aux_sym_529 aux_sym_53 aux_sym_1065)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_eq_lem_67 (τ : aux_sym_3628 g) (x y : aux_sym_6975 g → ℝ) : aux_sym_117 τ x y = aux_sym_1065 (-J (Fin g) ℤ) x (aux_sym_7320.auxDef_4665 τ) y := by
  rw [aux_sym_117, aux_sym_1065, add_comm, aux_sym_165, show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = AuxNs6879.aux_sym_1372 (-J (Fin g) ℤ) from rfl, map_neg, AuxNs6879.aux_eq_lem_14722,
    neg_mulVec, dotProduct_neg, aux_sym_2859.aux_sym_2758, ex, ofReal_div, ofReal_neg, ofReal_ofNat]
  rfl

theorem aux_lem_30961 (M : ℕ) (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) : aux_sym_347 M τ y = aux_decl_224 (-J (Fin g) ℤ) (aux_sym_7320.auxDef_4665 τ) M y := funext fun c => by
  rw [aux_sym_347, aux_eq_lem_67, aux_decl_224]
  congr 1

abbrev aux_sym {R : Type} (x : aux_sym_6975 g → R) (b n : Fin r → R) : aux_sym_6975 (g + r) → R := Sum.elim x (Sum.elim b n) ∘ (aux_sym_7858 g r).symm

theorem aux_eq_lem_1859 (x x' : aux_sym_6975 g → ℤ) (b n b' n' : Fin r → ℤ) :
    aux_sym x b n ⬝ᵥ J _ ℤ *ᵥ aux_sym x' b' n' = x ⬝ᵥ J _ ℤ *ᵥ x' - b ⬝ᵥ n' + n ⬝ᵥ b' := by
  have : ∀ G (x y : aux_sym_6975 G → ℤ), x ⬝ᵥ J _ ℤ *ᵥ y = ∑ i, x (.inr i) * y (.inl i) - ∑ i, x (.inl i) * y (.inr i) := fun G x y => by
    simp [J, dotProduct, mulVec, one_apply, sub_eq_neg_add]
  rw [this, this]
  simp [aux_sym_7858, dotProduct, Fin.sum_univ_add]
  ring

theorem complex_lem_352 (aux_sym_8407 : aux_sym_10729) (N : ℕ) (n : Fin r → ℤ) (T : aux_sym_3628 (g + r)) (hT : T ∈ aux_sym_10858 g r) (j : ℤ) (x : aux_sym_6975 g → ℤ)
    (b : Fin r → ℤ) : (aux_sym_376 T fun i => ((aux_sym x b (j • -n) i : ℤ) : ℚ) / N) =
      aux_sym_1065 (-J (Fin g) ℤ) (aux_sym_53 N x) (aux_sym_7320.auxDef_4665 (aux_sym_358 T)) (((j : ℝ) / N) • aux_sym_4028 T *ᵥ aux_sym_529 n) * (ex ((fun l => (j * n l / N : ℂ)) ⬝ᵥ
        aux_sym_9323 T *ᵥ (fun l => (j * n l / N : ℂ)) / 2) * ex (1 / (2 * N ^ 2 : ℕ)) ^ (j * n ⬝ᵥ b)) := by
  convert ((aux_sym_8407 g r).1 T hT).1 (fun i => x i / N) (fun i => b i / N) (fun l => j * n l / N) using 2
  · refine funext ((aux_sym_7858 g r).surjective.forall.2 ?_)
    rintro (i | i | i) <;> simp [neg_div]
  · rw [aux_eq_lem_67, ← mulVec_smul]
    congr 2 <;> ext i <;> simp [aux_sym_53, aux_sym_529]
    ring
  · rw [← eq_of_complex_lem_463, ← AuxNs6879.aux_lem_32162, dotProduct_add, add_div]
    congr 2
    · simp
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Int.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring

theorem aux_eq_lem_9757 {U : AuxNs196 (g + r) ℤ} (row : ∀ j, U (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (x b n) :
    ∃ x' b', U *ᵥ aux_sym x b n = aux_sym x' b' n :=
  ⟨fun i => (U *ᵥ aux_sym x b n) (aux_sym_7858 g r (.inl i)), fun i => (U *ᵥ aux_sym x b n) (aux_sym_7858 g r (.inr (.inl i))),
    funext ((aux_sym_7858 g r).surjective.forall.2 (by
      rintro (i | i | i)
      · simp
      · simp
      · exact (congrArg (· ⬝ᵥ _) (row i)).trans ((single_dotProduct _ _ _).trans (by simp [aux_sym_7858]))))⟩

theorem aux_eq_lem_2661 (U : AuxNs196 (g + r) ℤ) (a i) : (aux_sym_8626 U *ᵥ a) i = (U *ᵥ aux_sym a 0 0) (aux_sym_7858 g r (.inl i)) := by
  rcases i with i | i <;> simp [aux_sym_8626, aux_sym_7858, mulVec, dotProduct, Fin.sum_univ_add]

theorem aux_eq_lem_1692 (j : ℤ) (n : Fin r → ℤ) (x x' : aux_sym_6975 g → ℤ) (b b') :
    aux_sym (j • x' + x) (b + j • b') (j • -n) = aux_sym x b 0 + j • aux_sym x' b' (-n) :=
  funext ((aux_sym_7858 g r).surjective.forall.2 (by rintro (i | i | i) <;> simp [add_comm]))

theorem aux_exists_lem_269 (aux_sym_8407 : aux_sym_10729) {σ} {T T' : aux_sym_3628 (g + r)} {u} (mk : RingHomComplexStruct2 σ T T' u) {N : ℕ} (aux_sym_3759 : 0 < N) (n : Fin r → ℤ) :
    ∃ c, ∀ j : ℤ, ∃ s, ∀ a, σ (aux_sym_1065 (-J (Fin g) ℤ) (aux_sym_53 N a) (aux_sym_7320.auxDef_4665 (aux_sym_358 T)) (((j : ℝ) / N) • aux_sym_4028 T *ᵥ aux_sym_529 n)) =
      s * aux_sym_1065 (-J (Fin g) ℤ) (aux_sym_53 N (aux_sym_8626 (u (2 * N ^ 2)) *ᵥ a)) (aux_sym_7320.auxDef_4665 (aux_sym_358 T')) (((j : ℝ) / N) • (aux_sym_4028 T' *ᵥ aux_sym_529 n + aux_sym_529 c)) := by
  obtain ⟨κ, -, h⟩ := mk.val
  replace h := h N _ (by positivity) dvd_rfl
  obtain ⟨k, -, hk⟩ := mk.mul (2 * N ^ 2) (by positivity)
  obtain ⟨m, hm⟩ := aux_sym_2859.aux_sym_4059.1 hk
  have row := mk.row (2 * N ^ 2)
  have src := mk.src
  have tgt := mk.tgt
  generalize u (2 * N ^ 2) = U at h hm hk row ⊢
  have e0 := aux_eq_lem_9757 row
  clear mk hk row
  obtain ⟨c, s, hc⟩ := e0 0 0 (-n)
  have aux_sym_4960 := complex_lem_352 (g := g) aux_sym_8407 N n
  refine ⟨c, fun j => ⟨?s, fun a => ?_⟩⟩
  swap
  obtain ⟨x, b, ha⟩ := e0 a 0 0
  obtain rfl : aux_sym_8626 U *ᵥ a = x := funext fun i => (aux_eq_lem_2661 U a i).trans (by simp [ha])
  have o := aux_eq_lem_1859 (aux_sym_8626 U *ᵥ a) c b 0 s (-n)
  rw [← ha, ← hc, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm, add_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, aux_eq_lem_1859] at o
  simp only [mulVec_zero, dotProduct_zero, zero_dotProduct, sub_zero, add_zero, smul_zero, zero_add, dotProduct_neg,
    smul_eq_mul] at o
  have l := aux_eq_lem_1692 (g := g) j n
  have := h (aux_sym (j • 0 + a) (0 + j • 0) (j • -n))
  have z := aux_lem_30912 (n := 2 * N ^ 2) (by positivity)
  have e := congrFun (eq_of_complex_lem_1000 (E := -J (Fin g) ℤ) (aux_sym_53 N (j • c)) (aux_sym_53 N (aux_sym_8626 U *ᵥ a)) (aux_sym_7320.auxDef_4665 (aux_sym_358 T')))
    (((j : ℝ) / N) • aux_sym_4028 T' *ᵥ aux_sym_529 n)
  rw [aux_sym_1065, ← aux_eq_lem_16499, aux_sym_7320.aux_eq_lem_3940, Pi.smul_apply, smul_eq_mul, show aux_sym_8626 U *ᵥ a ⬝ᵥ (-J (Fin g) ℤ) *ᵥ j • c = j * n ⬝ᵥ b +
    (2 * N ^ 2 : ℕ) * -(j * aux_sym a 0 0 ⬝ᵥ m *ᵥ aux_sym 0 0 (-n)) by
      rw [neg_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, dotProduct_comm n, smul_eq_mul]
      linear_combination j * o, zpow_add₀ (AuxNs6879.aux_ne_zero_lem_866 _), _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one,
    _root_.one_zpow, mul_one] at e
  rw [aux_sym_4960 T src, l, mulVec_add, mulVec_smul, ha, hc, ← l, aux_sym_4960 T' tgt, smul_zero, zero_add, map_mul,
    ← eq_div_iff ((map_ne_zero σ).2 (mul_ne_zero (AuxNs6879.aux_ne_zero_lem_866 _) (zpow_ne_zero _ (AuxNs6879.aux_ne_zero_lem_866 _)))), dotProduct_add n b,
    mul_add, zpow_add₀ (AuxNs6879.aux_ne_zero_lem_866 _), mul_left_comm (ex _), ← mul_assoc (aux_sym_1065 _ _ _ _), mul_comm (aux_sym_1065 _ _ _ _), ← e,
    mul_right_comm, ← mul_assoc, ← div_mul_eq_mul_div] at this
  rw [this, smul_add, show ((j : ℝ) / N) • aux_sym_529 c = aux_sym_53 N (j • c) from funext fun i => by simp [aux_sym_53, aux_sym_529]; ring]

open IntermediateField in
theorem finrank_le_lem_22 (k : aux_sym_7288.AuxStruct297) [FiniteDimensional ℚ k] {n : ℕ} (h : 0 < n) : ∃ k' : aux_sym_7288.AuxStruct297, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    ex (1 / n) ∈ k' ∧ Module.finrank ℚ k' ≤ n * Module.finrank ℚ k := by
  have z := aux_lem_30912 h
  have aux_sym_2279 : IsIntegral ℚ _ := (z.isIntegral h).tower_top
  have := adjoin.finiteDimensional aux_sym_2279
  refine ⟨ℚ⟮ex (1 / n)⟯ ⊔ k, inferInstance, le_sup_right, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [adjoin.finrank aux_sym_2279, ← Polynomial.cyclotomic_eq_minpoly_rat z h, Polynomial.natDegree_cyclotomic]
  exact Nat.totient_le _

theorem aux_lem_21308 : auxDef_12371 := by
  intro ⟨f, _, _, aux_sym_2765, _, b, aux_sym_7594⟩ g
  have d := aux_lem_29330 f
  obtain ⟨M₀, p, h⟩ := aux_lem_9112 (f.aux_sym_6730 g 1 one_pos) (aux_sym_5354 f.aux_sym_6730 f.fld_397 f.aux_sym_5366 f.hL2 d g)
  refine ⟨M₀, p, fun M hM aux_sym_1133 => ?_⟩
  obtain ⟨⟨-, 𝒯, B⟩, g2⟩ := h (M ^ 2) (by positivity) (aux_sym_1133.pow two_ne_zero)
  obtain ⟨⟨aux_sym_3185, -⟩, g1⟩ := h M hM aux_sym_1133
  obtain ⟨C, aux_sym_8421⟩ := T.aux_sym_8421 f.hL2 d (aux_sym_2859.aux_decl_182 aux_sym_2859.aux_lem_16067) g _ _ 𝒯 B (by positivity)
  refine ⟨8 * (M ^ 2) ^ 2 * C, fun τ k hk => ?_⟩
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := finrank_le_lem_22 k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := aux_sym_8421 τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (complexDef_601 · τ) aux_sym_2859.aux_sym_1308).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le aux_sym_6589 σ hσ N aux_sym_3759 n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (aux_sym_2765.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, aux_sym_7858, aux_sym_755, -⟩ := aux_sym_7594.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N aux_sym_3759 n => aux_exists_lem_269 b.2.1 mk (N := N) aux_sym_3759 n
  simp only [e1, e2, aux_sym_7858, aux_sym_755] at H
  obtain ⟨aux_sym_5369, aux_sym_4354, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ aux_sym_3185) τ hk.1
  have : ∀ j, ∃ l : aux_sym_6975 g → ℤ, (aux_sym_4028 T')ᵀ j = vᵀ j + aux_sym_529 l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : aux_sym_2832.aux_sym_8656 g r ℝ, v *ᵥ aux_sym_529 (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, aux_sym_529, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (aux_sym_347 M τ (vᵀ j) a) = s * aux_sym_347 M τ ((aux_sym_4028 T')ᵀ j + aux_sym_529 c) a := fun a => by
      obtain ⟨m, hm⟩ := aux_sym_2859.aux_sym_4059.1 u1
      rw [aux_lem_30961, aux_lem_30961, aux_decl_224, aux_decl_224, h, aux_lem_20501 ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, aux_sym_2859.aux_sym_27, aux_sym_2859.aux_sym_27, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (aux_sym_5369 (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := aux_sym_4354 ((aux_sym_4028 T')ᵀ j + aux_sym_529 c) (vᵀ j) ⟨s * aux_sym_347 M τ (vᵀ j) a / σ (aux_sym_347 M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (aux_sym_6589 j i a)
        rw [← aux_lem_30961, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [aux_sym_529]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N aux_sym_3759 n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [aux_sym_2832.aux_sym_2758, aux_sym_2859.aux_sym_2758, ofReal_div, ofReal_ofNat] using (aux_sym_8244 f.aux_sym_6765 f.aux_sym_9489 d g σ τ u₀ N mk₀ aux_sym_3759).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, aux_sym_529, show ∀ j, aux_sym_4028 T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]

end aux_sym_2832.aux_sym_2594
