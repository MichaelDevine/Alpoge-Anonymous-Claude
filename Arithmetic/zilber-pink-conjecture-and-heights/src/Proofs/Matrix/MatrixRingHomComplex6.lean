import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29
import Proofs.Valuation.ValuationMatrixLocalRingLe
import Proofs.Matrix.MatrixComplexFinsetEq
import Proofs.Matrix.MatrixTraceSubmoduleEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.AuxNs2418
open Matrix Complex aux_sym_9078.aux_sym_918
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open aux_sym_9078.aux_sym_6091 aux_sym_9078.aux_sym_6397

theorem aux_lem_3336 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_9088 : AuxNs5361) (c0 : AuxNs195) (g2 : aux_sym_7320.AuxNs222) (aux_sym_8244 : aux_sym_7320.aux_sym_8878)
    (aux_sym_421 : aux_sym_7320.AuxNs6370) : auxDef_11512 :=
  fun _ _ _ _ _ _ _ mk h4 a p _ aux_sym_3759 _ _ h => aux_lem_2973 l1 aux_sym_3490 aux_sym_10256 aux_sym_5791 aux_sym_9088 c0 g2 aux_sym_8244 aux_sym_421 mk h4 a p aux_sym_3759 h

theorem aux_lem_29827 (y z : aux_decl_822 g ℤ) (A : AuxNs196 g ℤ) : aux_sym_387 (y * z) A = aux_sym_387 y (aux_sym_387 z A) := by
  ext i j
  exact congrFun (mulVec_mulVec (fun q : aux_sym_6975 g × aux_sym_6975 g => A q.1 q.2) y z).symm (i, j)
theorem aux_eq_lem_3244 (γ : aux_sym_5458 g) (A : AuxNs196 g ℤ) : aux_sym_387 (auxDef_6169 γ) A = γ.1 * A * (γ⁻¹).1 := by
  ext i j
  simp only [aux_sym_387, auxDef_6169, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem aux_eq_lem_10370 (y : aux_decl_822 g ℤ) (a b : aux_sym_6975 g × aux_sym_6975 g) : aux_sym_387 y (single b.1 b.2 1) a.1 a.2 = y a b := by
  simp only [aux_sym_387, of_apply]
  rw [Finset.sum_eq_single b (fun q _ h => ?_) (by simp)]
  · simp
  · rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]
theorem aux_lem_32019 {l : ℕ} {y z : aux_decl_822 g ℤ} (h : ∀ A, AuxNs1940 l (aux_sym_387 y A) (aux_sym_387 z A)) : aux_sym_4569 l (y - z) := fun a b => by
  have := h (single b.1 b.2 1) a.1 a.2
  rwa [Matrix.sub_apply, aux_eq_lem_10370, aux_eq_lem_10370] at this

theorem aux_lem_11383 (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) :
    O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact le_antisymm (aux_sym_7145 _ a) (h.ge.trans (mul_le_of_le_one_right' (aux_sym_7145 _ c)))
theorem aux_lem_4344 (sys : auxDef_11178) {M l : ℕ} (aux_sym_7933 : 0 < l) {c₀ : aux_sym_6119 g M} {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g)
    (n0 : aux_sym_9136 M τ c₀ ≠ 0) : aux_sym_10109 (2 * l) (aux_sym_10798 (2 * l)) (aux_decl_215 l c₀ τ) ∧ aux_sym_1148 (2 * l) (aux_decl_215 l c₀ τ) := by
  obtain ⟨S, H⟩ := sys g (2 * l) (by omega) τ h
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at S H
  refine ⟨?_, fun a => (H a).imp fun m hm => div_ne_zero hm n0⟩
  convert aux_lem_15725 S (aux_sym_9136 M τ c₀)⁻¹ using 2
  rw [aux_decl_215, div_eq_inv_mul]
theorem aux_lem_6420 {l : ℕ} (aux_sym_7933 : 0 < l) : AuxNs369 l (aux_sym_10798 (2 * l)) := fun n h => by
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast aux_sym_7933.ne'
  refine ((aux_lem_30912 aux_sym_7933).zpow_eq_one_iff_dvd n).1 (Eq.trans ?_ h)
  rw [aux_sym_10798, ex, ex, ← exp_int_mul]
  congr 1; push_cast; field_simp; ring
theorem aux_eq_lem_9114 {M l : ℕ} (M0 : 0 < M) (aux_sym_7933 : 0 < l) (c₀ c : aux_sym_6119 g M) (τ : aux_sym_3628 g) {e : AuxStruct24 g}
    (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * e i) : aux_decl_215 l c₀ τ ((l : ℤ) • e) = aux_sym_177 M c₀ τ c := by
  rw [aux_decl_215, aux_sym_177, aux_eq_lem_8768, aux_eq_lem_4366 M τ c]
  congr 2
  funext i
  have : (4 : ℚ) * ((c i : ℕ) : ℤ) = M * e i := by exact_mod_cast h i
  rw [div_eq_div_iff (by positivity) (by positivity), Pi.smul_apply, smul_eq_mul]
  push_cast at this ⊢
  linear_combination -l * this
theorem aux_eq_lem_16007 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (aux_sym_7933 : 0 < l) {c₀ : aux_sym_6119 g M} {τ : aux_sym_3628 g}
    (S : aux_sym_10109 (2 * l) (aux_sym_10798 (2 * l)) (aux_decl_215 l c₀ τ)) (e : AuxStruct24 g) :
    ∃ n c, aux_decl_215 l c₀ τ ((l : ℤ) • e) = aux_sym_10798 (2 * l) n * aux_sym_177 M c₀ τ c := by
  obtain ⟨q, rfl⟩ := d
  have lt : ∀ i, (e i % 4).toNat * q < 4 * q := fun i => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := S.aux_sym_5201 ((l : ℤ) • fun i => e i % 4) fun i => e i / 4
  rw [aux_eq_lem_9114 M0 aux_sym_7933 c₀ (fun i => ⟨_, lt i⟩) τ fun i => by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring] at this
  refine ⟨_, _, Eq.trans (congrArg _ (funext fun i => ?_)) this⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(l : ℤ) * Int.emod_add_mul_ediv (e i) 4
theorem of_complex_finset_lem_2 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (aux_sym_7933 : 0 < l) {c₀ : aux_sym_6119 g M} {τ : aux_sym_3628 g}
    (S : aux_sym_10109 (2 * l) (aux_sym_10798 (2 * l)) (aux_decl_215 l c₀ τ)) (O : ValuationSubring ℂ) (h : ∀ c, aux_sym_177 M c₀ τ c ∈ O)
    {T : Finset (aux_sym_6119 g M)} (q : finsetCardDef_52 T) {χ : ℂ} (hχ : χ ∈ O) (e : χ * ∏ c ∈ T, aux_sym_177 M c₀ τ c = 1) :
    aux_sym_8606 O.valuation l (aux_decl_215 l c₀ τ) := fun a => by
  classical
  constructor
  · obtain ⟨n, c, e⟩ := aux_eq_lem_16007 M0 d aux_sym_7933 S a
    rw [e, map_mul, aux_eq_lem_8904 _ S (by omega), one_mul]
    exact (O.valuation_le_one_iff _).2 (h c)
  · obtain ⟨c, hc, k⟩ := q.2 a
    choose m hm using k
    refine ⟨m, ?_⟩
    rw [show (l : ℤ) • a + (2 * l : ℤ) • m = (l : ℤ) • (a + (2 : ℤ) • m) by module,
      aux_eq_lem_9114 M0 aux_sym_7933 c₀ c τ fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hm i]
    rw [← Finset.mul_prod_erase T _ hc, mul_left_comm] at e
    have := congrArg O.valuation e
    rw [map_mul, map_one] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (h c)) (this.ge.trans (mul_le_of_le_one_right'
      ((O.valuation_le_one_iff _).2 (mul_mem hχ (prod_mem fun c _ => h c)))))
theorem aux_lem_2145 {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (aux_sym_7933 : 0 < l) {c₀ : aux_sym_6119 g M} {τ : aux_sym_3628 g}
    (S : aux_sym_10109 (2 * l) (aux_sym_10798 (2 * l)) (aux_decl_215 l c₀ τ)) (h : ∀ c, IsAlgebraic ℚ (aux_sym_177 M c₀ τ c)) (a : AuxStruct24 g) :
    IsAlgebraic ℚ (aux_decl_215 l c₀ τ a) := by
  have aux_sym_7635 : IsIntegral (integralClosure ℚ ℂ) (2 ^ g * aux_decl_215 l c₀ τ a) :=
    aux_decl_440 S (by omega) (integralClosure ℚ ℂ).toSubring (fun m => by
      obtain ⟨n, c, e⟩ := aux_eq_lem_16007 M0 d aux_sym_7933 S ((2 : ℤ) • m)
      rw [show (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m by module, e]
      refine IsIntegral.mul (IsIntegral.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (h c).isIntegral
      · have := Int.natAbs_pos.2 (show (2 * l : ℤ) ≠ 0 by omega); positivity
      · rw [aux_eq_lem_25 S]; exact isIntegral_one) a
  have := (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (2 ^ g)⁻¹)).mul (isIntegral_trans (R := ℚ) _ aux_sym_7635)
  rw [map_inv₀, map_pow, map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at this
  exact this.isAlgebraic
theorem eq_of_ring_hom_complex_lem_53 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : AuxNs3849 O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1)
    {z : ℂ} (e : z ^ n = 1) : σ z = z := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have aux_sym_6534 := aux_eq_lem_12235 O.valuation n0 e
  have z0 : z ≠ 0 := by rintro rfl; simp at aux_sym_6534
  have := h z (IsIntegral.of_pow (R := ℚ) (Nat.pos_of_ne_zero n0) (e ▸ isIntegral_one)).isAlgebraic
    ((O.valuation_le_one_iff _).1 aux_sym_6534.le)
  refine (div_eq_one_iff_eq z0).1 (aux_eq_lem_4209 O.valuation hn (by rw [div_pow, ← map_pow, e, map_one, div_one]) ?_)
  rwa [div_sub_one z0, map_div₀, aux_sym_6534, div_one]

theorem aux_lem_26683 (aux_sym_6922 : auxDef_5028) (aux_sym_1814 : auxDef_11512) (c0 : AuxNs195) (h4 : ringHomComplexDef_24) (sys : auxDef_11178) : primeComplexDef_9 := by
  rintro g M m lv I c₀ ⟨T, c₁⟩ τ τ' S X 𝔥 N₀ v l ⟨hτ, hτ', n0, h_step_50395, h_step_6212, aux_sym_538⟩ ⟨q, e1, e2, -⟩ alg a p lp lo
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have aux_sym_7933 := lp.pos
  obtain ⟨S1, H1⟩ := aux_lem_4344 sys aux_sym_7933 hτ n0
  obtain ⟨aux_sym_7370, H2⟩ := aux_lem_4344 sys aux_sym_7933 hτ' h_step_50395
  simp only [fun c => (aux_sym_538 c).1] at e1
  simp only [fun c => (aux_sym_538 c).2] at e2
  have key : ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → AuxNs3849 O σ →
      (∀ c, σ (S (I.u c)) = S (I.u' c)) → ∀ γ : aux_sym_5458 g, aux_sym_5904 32 γ.1 → AuxNs297 (S I.ζ) (aux_decl_215 l c₀ τ) (aux_decl_215 l c₀ τ') O γ.1 →
      ∃ u, AuxNs1714 σ τ τ' u ∧ AuxNs1940 4 (u 4) 1 ∧ (aux_sym_3555 l (u l) = aux_sym_3555 l γ.1 ∨ aux_sym_3555 l (u l) = -aux_sym_3555 l γ.1) := by
    rintro O σ v1 hO aux_sym_8025 hσ γ pm ⟨k', rel⟩
    rw [← Nat.cast_mul] at v1
    have h_step_51333 := aux_lem_11383 O (Dvd.intro l rfl) v1
    have v2 : O.valuation 2 = 1 := aux_lem_11383 O (a := 2) (Dvd.dvd.trans (by norm_num) d) h_step_51333
    have aux_sym_9482 : 0 < 8 * M ^ 2 := by positivity
    have aux_sym_7014 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (aux_lem_30912 aux_sym_9482).pow_eq_one
    have aux_sym_6534 := aux_eq_lem_12235 O.valuation aux_sym_9482.ne' aux_sym_7014
    obtain ⟨u, mk, aux_sym_1945, k, hk⟩ := aux_sym_6922 g M lv σ c₀ τ hτ τ' hτ' n0 (eq_of_ring_hom_complex_lem_53 aux_sym_8025 (by
      rw [show ((8 * M ^ 2 : ℕ) : ℂ) = 2 ^ 3 * M ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, h_step_51333]
      simp) aux_sym_7014) fun c => by rw [← (aux_sym_538 c).1, ← (aux_sym_538 c).2, hσ]
    have h_step_13375 : AuxNs1940 32 (u 32) 1 := by
      have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
      exact aux_sym_10467 (mk.aux_sym_6375 _ _ (by omega) this) (aux_sym_918.aux_sym_7137 this aux_sym_1945)
    have aux_sym_1137 : 0 < 32 * l ^ 2 := by positivity
    have aux_sym_10825 := of_complex_finset_lem_2 M0 d aux_sym_7933 S1 O (fun c => (aux_sym_538 c).1 ▸ hO _) q (hO _) e1
    have G2 := of_complex_finset_lem_2 M0 d aux_sym_7933 aux_sym_7370 O (fun c => (aux_sym_538 c).2 ▸ hO _) q (hO _) e2
    have fr := aux_decl_202 O.valuation l lo aux_sym_7370 H2 v2 (aux_lem_11383 O (Dvd.intro_left M rfl) v1) (aux_lem_6420 aux_sym_7933) G2
      (.inl (aux_sym_10467 (aux_lem_27892 (mk.aux_sym_6375 _ _ aux_sym_1137 (Dvd.intro _ rfl))) h_step_13375)) pm
      (κ := ex (1 / (8 * M ^ 2)) ^ k' / ex (1 / (8 * M ^ 2)) ^ k) (by simp only [map_div₀, map_pow, aux_sym_6534]; simp)
      fun x => by
        have h1 := aux_sym_8025 _ (aux_lem_2145 M0 d aux_sym_7933 S1 (fun c => (aux_sym_538 c).1 ▸ alg _) x)
          ((O.valuation_le_one_iff _).1 (aux_lem_3782 _ S1 H1 (by omega) v2 aux_sym_10825 x).1)
        have h2 := O.valuation.map_add_lt h1 (rel x)
        rw [hk l _ aux_sym_1137 dvd_rfl, h_step_6212, sub_add_sub_cancel] at h2
        have z0 := pow_ne_zero k (aux_ne_zero_lem_866 (1 / (8 * M ^ 2)))
        rwa [← mul_div_cancel₀ (ex (1 / (8 * M ^ 2)) ^ k') z0, mul_assoc, ← mul_sub, map_mul, map_pow, aux_sym_6534,
          one_pow, one_mul] at h2
    have co := aux_sym_918.aux_sym_4059.1 (mk.aux_sym_6375 l _ aux_sym_1137 ⟨32 * l, by ring⟩)
    exact ⟨u, mk, aux_sym_10467 (mk.aux_sym_6375 4 32 (by norm_num) (by norm_num)) (aux_sym_918.aux_sym_7137 (by norm_num) h_step_13375),
      fr.imp (fun h => co.trans (aux_sym_918.aux_sym_4059.1 h)) fun h => co.trans ((aux_sym_918.aux_sym_4059.1 h).trans (map_neg _ _))⟩
  by_cases ex : ∃ σ₀ u₀, ∃ γ₀ : aux_sym_5458 g, AuxNs1714 σ₀ τ τ' u₀ ∧ AuxNs1940 4 (u₀ 4) 1 ∧
      (aux_sym_3555 l (u₀ l) = aux_sym_3555 l γ₀.1 ∨ aux_sym_3555 l (u₀ l) = -aux_sym_3555 l γ₀.1)
  swap
  · exact ⟨0, fun O σ a b c d γ e f => let ⟨u, h⟩ := key O σ a b c d γ e f; (ex ⟨σ, u, γ, h⟩).elim⟩
  obtain ⟨σ₀, u₀, γ₀, mk₀, f₀, s₀⟩ := ex
  refine ⟨auxDef_6169 γ₀ * v * auxDef_6169 γ₀⁻¹, fun O σ v1 hO aux_sym_8025 hσ γ pm rel => aux_lem_32019 fun A => ?_⟩
  obtain ⟨u, mk, f, s⟩ := key O σ v1 hO aux_sym_8025 hσ γ pm rel
  obtain ⟨u', mk', hu'⟩ := (c0 g σ₀ τ τ' u₀ mk₀).1
  have i0 := aux_sym_918.aux_sym_4059.1 (hu' l aux_sym_7933).1
  have aux_sym_7635 := congrArg (aux_sym_3555 l) (aux_eq_lem_14113 γ₀)
  have aux_sym_4725 := congrArg (aux_sym_3555 l) (aux_eq_lem_14113 γ)
  have aux_sym_5959 := congrArg (aux_sym_3555 l) (aux_eq_lem_1484 γ)
  rw [map_mul, map_one] at i0 aux_sym_7635 aux_sym_4725 aux_sym_5959
  have s' : aux_sym_3555 l (u' l) = aux_sym_3555 l (γ₀⁻¹).1 ∨ aux_sym_3555 l (u' l) = -aux_sym_3555 l (γ₀⁻¹).1 :=
    s₀.imp (fun h => left_inv_eq_right_inv (h ▸ i0) aux_sym_7635) fun h =>
      left_inv_eq_right_inv (h ▸ i0) (by rw [neg_mul_neg, aux_sym_7635])
  have aux_sym_2220 : ∀ Y Z : AuxNs196 g ℤ, AuxNs1940 l (u' l * u l * Y) (Z * (u' l * u l)) ↔
      aux_sym_3555 l (γ₀⁻¹).1 * aux_sym_3555 l γ.1 * aux_sym_3555 l Y = aux_sym_3555 l Z * (aux_sym_3555 l (γ₀⁻¹).1 * aux_sym_3555 l γ.1) := fun Y Z => by
    rw [aux_sym_918.aux_sym_4059]
    rcases s with s | s <;> rcases s' with s' | s' <;>
      simp only [map_mul, s, s', mul_neg, neg_mul, neg_neg, neg_inj]
  have := (aux_sym_2220 _ _).1 (aux_sym_1814 g _ τ _ 𝔥 N₀ v ((h4 g).1 _ _ _ _ _ _ _ mk mk')
    (.inl (aux_sym_10467 (aux_sym_10034 (aux_sym_7878 _ _) (aux_sym_10467 f (aux_lem_27892 f₀))) (hu' 4 (by norm_num)).1)) a p l aux_sym_7933 A
    ((γ₀⁻¹).1 * (γ.1 * A * (γ⁻¹).1) * γ₀.1) ((aux_sym_2220 _ _).2 (by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (aux_sym_3555 l γ₀.1), aux_sym_7635, one_mul, aux_sym_5959, mul_one])))
  simp only [aux_lem_29827, aux_eq_lem_3244, inv_inv]
  rw [aux_sym_918.aux_sym_4059, map_mul, map_mul, map_mul, map_mul, ← one_mul (aux_sym_3555 l γ.1), ← aux_sym_7635, mul_assoc (aux_sym_3555 l γ₀.1),
    mul_assoc (aux_sym_3555 l γ₀.1), this]
  simp only [mul_assoc, aux_sym_4725, mul_one]

end aux_sym_9078.AuxNs2418
