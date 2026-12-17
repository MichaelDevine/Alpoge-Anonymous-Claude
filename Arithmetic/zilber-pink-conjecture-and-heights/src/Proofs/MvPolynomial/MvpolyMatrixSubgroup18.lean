import Proofs.MvPolynomial.MvpolyMatrixComplexLe8
import Proofs.MvPolynomial.MvpolyMatrixSubmodule90
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_10572
open aux_sym_9078.aux_sym_5475 (AuxStruct325)
open aux_sym_2832.aux_sym_7288.aux_sym_7279 (aux_decl_967 SubmoduleSubmonoidComplexStruct auxDef_993)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {κ κ' : ℝ} {a b c : aux_sym_3628 g}
theorem aux_lem_5075 (h : Eqv κ a b) : Eqv κ b a := fun x => (h x).symm
theorem aux_lem_4045 (h : Eqv κ a b) (h' : Eqv κ' b c) (h0 : 0 ≤ κ) (h1 : 0 ≤ κ') : Eqv (κ * κ') a c := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 h1).trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 h0).trans_eq (by ring))⟩
theorem aux_lem_18997 (h : Eqv κ a b) (ha : a ∈ aux_sym_5808 g) (hb : b ∈ aux_sym_5808 g) (e : κ ≤ κ') : Eqv κ' a b := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right e (aux_le_lem_4109 a ha x)),
    (h x).2.trans (mul_le_mul_of_nonneg_right e (aux_le_lem_4109 b hb x))⟩
theorem aux_lem_6981 (aux_sym_2347 : aux_sym_2883) (h : Eqv κ a b) (ha : a ∈ aux_sym_5808 g) (hb : b ∈ aux_sym_5808 g) (h1 : 1 ≤ κ) (γ : aux_sym_5458 g) :
    Eqv κ (aux_sym_47 γ.1 a) (aux_sym_47 γ.1 b) :=
  let ⟨_, _, E⟩ := aux_sym_2347 g; (((E a ha).2.2.2 b hb).2 κ h1 h).2.2.2.1 γ
theorem aux_eq_lem_14648 (aux_sym_1247 : AuxNs459) (γ : aux_sym_5458 g) (h : a ∈ aux_sym_5808 g) : aux_sym_47 γ.1 a ∈ aux_sym_5808 g ∧ aux_sym_47 γ⁻¹.1 (aux_sym_47 γ.1 a) = a := by
  have h1 := ((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 γ).1).2 a h
  have e : aux_sym_345 γ⁻¹.1 * aux_sym_345 γ.1 = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    ((congrArg (fun x : aux_sym_5458 g => aux_sym_345 x.1) (inv_mul_cancel γ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one))
  rw [(aux_sym_1247 g).1, (aux_sym_1247 g).1, ← h1.2.2 _ ((aux_sym_1247 g).2.1 γ⁻¹).1, e]
  exact ⟨h1.1, ((aux_sym_1247 g).2.2.1 a).1⟩
end
theorem aux_lem_804 {m n E : Type} [Norm E] {A : Matrix m n E} {B B' : ℝ} (h : aux_sym_5701 B A) (e : B ≤ B') : aux_sym_5701 B' A :=
  fun p q => (h p q).trans e
theorem of_matrix_lem_222 {R : Type} [Zero R] {m n : ℕ} {P : R → Prop} {A B : Matrix (Fin m) (Fin n) R} (h0 : P 0)
    (hA : ∀ a b, P (A a b)) (hB : ∀ a b, P (B a b)) (a b) : P (aux_sym_151 A B a b) := by
  simp only [aux_sym_151, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b
  exacts [hA a b, h0, h0, hB a b]
theorem aux_sym_2365 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ aux_sym_10858 g r, ∀ (lam B : ℝ)
    (γ : aux_sym_5458 (g + r)), AuxNs3229 γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ aux_sym_5808 (g + r) → aux_sym_5701 B (aux_sym_8744 (aux_sym_47 γ.1 T)) →
    aux_sym_5701 (B ^ c) (aux_sym_822 (aux_sym_47 γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, H⟩ := aux_sym_7969 l1 aux_sym_9946 aux_sym_3185 g r
  refine ⟨c, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 hγ hT
  have := (aux_eq_lem_14648 aux_sym_1247 γ h3).1
  rw [up, a3 _ (of_complex_lem_378 _)] at this ⊢
  exact H _ a1 lam B h1 h2 (aux_lem_7791 this) h4
theorem aux_le_lem_5252 (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) : ∃ c : ℕ, ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : ∀ i : {X : ℝ // 2 ≤ X}, 2 ≤ i.1 := fun i => i.2
  have x := aux_sym_207.aux_decl_6 hB
  have w := x.pow hB c₁
  have y := (((aux_sym_207.const hB (c₂ : ℝ)).mul (((((x.add hB w).pow hB c₀).add hB (x.mul w))).add hB (aux_sym_207.const hB 1))).add hB
    ((aux_sym_207.const hB 4).mul ((w.add hB ((aux_sym_207.const hB 2).mul x)).add hB (aux_sym_207.const hB 2)))).add hB (aux_sym_207.const hB C)
  obtain ⟨c, hc⟩ := (aux_sym_207.const hB 2).mul (y.add hB (y.pow hB c₄))
  exact ⟨c, fun X Y hX e => e ▸ (le_abs_self _).trans (hc ⟨X, hX⟩)⟩
theorem aux_lem_14521 {t : ℝ} {n : ℕ} (h : 2 * t ≤ n) : Real.exp t ≤ 2 ^ n := by
  have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
  calc Real.exp t ≤ Real.exp (n * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 2 ^ n := by rw [Real.exp_nat_mul]; gcongr; linarith
theorem tendsto_nhds_mem_of_complex_lem {β : ℂ → aux_sym_3628 (g + r)} {b : aux_sym_3628 (g + r)} (lam : ℝ) (h : complexTendstoNhdsDef β b)
    (hβ : ∀ u ∈ AuxNs14, up lam (β u) ∈ aux_sym_5808 (g + r)) : up (lam + 1) b ∈ aux_sym_5808 (g + r) ∧
      Tendsto (fun y : ℝ => aux_sym_1184 (up (lam + 1) (β (y * I)))) atTop (𝓝 (aux_sym_1184 (up (lam + 1) b))) := by
  refine ⟨aux_lem_25358 h.1 fun x => ?_, ?_⟩
  · have c1 : Continuous fun T : aux_sym_3628 (g + r) => x ⬝ᵥ (up lam T).map im *ᵥ x :=
      continuous_const.dotProduct (((continuous_id.add continuous_const).matrix_map continuous_im).matrix_mulVec
        continuous_const)
    refine ge_of_tendsto ((c1.tendsto b).comp h.2) ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact aux_lem_7791 (hβ _ (by simpa [AuxNs14] using hy)) x
  · have c1 : Continuous fun T : aux_sym_3628 (g + r) => aux_sym_1184 (up (lam + 1) T) :=
      continuous_pi fun p => (continuous_id.add continuous_const).matrix_elem p.1.1 p.1.2
    exact (c1.tendsto b).comp h.2

section
variable {d e : Type} [Fintype d] [Fintype e] {c₀ : ℕ} {X : ℝ} {h : MvPolynomial d ℤ} {S : Set (aux_sym_953 (aux_sym_4202 g r) d e)}
  {Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r))} {ρ : Bool → Γ →* aux_sym_5458 (g + r)} (aux_sym_3836 : aux_sym_8690 c₀ X h S Γ ρ)
include aux_sym_3836
theorem aux_sym_9624 (aux_sym_629 : auxDef_5463) {p} (hp : p ∈ S) (j : Bool) : aux_sym_2646 j p.2.1 ∈ aux_sym_10858 g r := by
  have := ((aux_sym_629 g r g r).1 _ _).1.1 ((aux_sym_3836.aux_sym_7739 p hp).2 ▸ (aux_sym_3836.aux_sym_7739 p hp).1)
  cases j
  exacts [this.1, this.2]
theorem aux_lem_23150 (aux_sym_629 : auxDef_5463) (γ : Γ) : AuxNs3229 (g := g + g) (r := r + r) γ.1 := by
  obtain ⟨δ, h1, h2, -⟩ := (aux_sym_629 g r g r).2.1 _ _ ((aux_sym_3836.grp γ).2.2 false) ((aux_sym_3836.grp γ).2.2 true)
  rwa [show γ.1 = δ from Subtype.ext ((aux_sym_3836.grp γ).1.trans h2.symm)]
theorem aux_sym_7254 (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (γ : Γ) {p} (hp : p ∈ S) : sym (auxDef_2809 γ.1 p.2.1) = aux_sym_47 γ.1.1 (sym p.2.1) :=
  ((h_step_14905 _ p.2.1).2 γ.1 ((aux_sym_3836.aux_sym_5928.mem p hp).2 _ γ.2)).2.1
theorem aux_eq_lem_6409 (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_629 : auxDef_5463) (γ : Γ) {p} (hp : p ∈ S) (j : Bool) :
    aux_sym_2646 j (auxDef_2809 γ.1 p.2.1) = aux_sym_47 (ρ j γ).1 (aux_sym_2646 j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (aux_sym_629 g r g r).2.1 _ _ ((aux_sym_3836.grp γ).2.2 false) ((aux_sym_3836.grp γ).2.2 true)
  have h2 := h _ (aux_sym_9624 aux_sym_3836 aux_sym_629 hp false) _ (aux_sym_9624 aux_sym_3836 aux_sym_629 hp true)
  rw [← (aux_sym_3836.aux_sym_7739 p hp).2, e, ← (aux_sym_3836.grp γ).1, ← aux_sym_7254 aux_sym_3836 h_step_14905 γ hp] at h2
  ext a b
  rw [aux_sym_2646, h2, submatrix_apply, aux_eq_lem_5317]; cases j <;> rfl
theorem aux_lem_16054 (j : Bool) (γ : Γ) : AuxNs1940 4 (ρ j γ).1 1 := by
  have := aux_lem_18676 (aux_injective_lem_331 j) (aux_sym_3836.grp γ).2.1
  rwa [(aux_sym_3836.grp γ).1, show (aux_sym_5776 (ρ false γ).1 (ρ true γ).1).submatrix (Sum.map (aux_sym_9982 j) (aux_sym_9982 j)) (Sum.map (aux_sym_9982 j) (aux_sym_9982 j)) =
    (ρ j γ).1 by ext p q; rw [submatrix_apply, aux_eq_lem_11556]; cases j <;> rfl] at this
theorem mem_of_norm_exp_lem (aux_sym_9946 : auxDef_13014) (aux_sym_629 : auxDef_5463) {p} (hp : p ∈ S) {R : ℝ} (h1 : 1 ≤ R) (h2 : ‖p.1‖ ≤ Real.exp R) :
    up (g := g + g) (r := r + r) (X * R) (sym p.2.1) ∈ aux_sym_5808 (aux_sym_4202 g r) ∧ ∀ j, up (X * R) (aux_sym_2646 j p.2.1) ∈ aux_sym_5808 (g + r) := by
  refine ⟨(aux_sym_2245 aux_sym_9946 (aux_sym_3836.aux_sym_7739 p hp).1 _).2 ?_, fun j => (aux_sym_2245 aux_sym_9946 (aux_sym_9624 aux_sym_3836 aux_sym_629 hp j) _).2 (aux_sym_3836.low p hp R h1 h2 j)⟩
  rw [(aux_sym_3836.aux_sym_7739 p hp).2, aux_eq_lem_13141 (aux_sym_9624 aux_sym_3836 aux_sym_629 hp false) (aux_sym_9624 aux_sym_3836 aux_sym_629 hp true), aux_lem_25868 _ _ im rfl, ← matrix_eq_lem_311 (m := r),
    eq_of_matrix_lem_111, eq_of_matrix_lem_794]
  exact (of_matrix_lem_241 (aux_sym_3836.low p hp R h1 h2 false) (aux_sym_3836.low p hp R h1 h2 true)).submatrix finSumFinEquiv.symm.injective

theorem complex_lem_81 (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_3338 : complexDef_123) (aux_sym_5150 : aux_sym_5475.auxDef_7665) (ht : auxDef_4982)
    (aux_sym_9236 : aux_sym_5475.aux_sym_10644) (mon : aux_sym_5475.auxDef_11167) (aux_sym_4147 : aux_sym_5475.subgroupComplexDef_7) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_629 : auxDef_5463) (h_step_48867 : mvpolySubgroupComplexDef_2) :
    (∃ π, ComplexSumStruct ρ π (aux_sym_9431 S)) ∧ (∃ π : Γ →* aux_sym_5458 (g + g), (∀ γ, (π γ).1 = aux_sym_8626 (g := g + g) (r := r + r) γ.1.1) ∧
      AuxStruct302 (fun _ => π) ((fun (T : aux_sym_3628 ((g + g) + (r + r))) _ => aux_sym_358 T) '' ((fun p => sym p.2.1) '' S))) ∧
    ∀ p ∈ S, ∀ q ∈ S, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y : AuxNs196 ((g + g) + (r + r)) ℚ, auxDef_2505 Y →
      (aux_sym_8744 (sym p.2.1) - aux_sym_8744 (sym q.2.1)) * aux_sym_2832.toC Y - aux_sym_2832.toC Y * (aux_sym_8744 (sym p.2.1) - aux_sym_8744 (sym q.2.1)) =
        ∑ i, c i • aux_sym_2832.toC (aux_sym_345 (γ i).1.1 * Y * aux_sym_345 (γ i)⁻¹.1.1 - Y) := by
  choose π hπ using fun j => aux_eq_lem_14255 aux_sym_1112 (ρ j) fun γ => (aux_sym_3836.grp γ).2.2 j
  obtain ⟨π₂, hπ₂⟩ := aux_eq_lem_14255 (g := g + g) (r := r + r) aux_sym_1112 Γ.subtype (aux_lem_23150 aux_sym_3836 aux_sym_629)
  let Z : AuxStruct325 S Γ (g + g) := ⟨aux_decl_508 (Fin.castAdd (r + r)), π₂,
    fun p hp => ⟨complex_analytic_lem_134 _ _, show sym _ ∈ aux_sym_5808 _ by rw [aux_eq_lem_1417]; exact (aux_sym_3836.aux_sym_7739 p hp).1.2⟩, fun γ p hp => by
      show aux_sym_1184 (aux_sym_358 (g := g + g) (r := r + r) (sym (auxDef_2809 γ.1 p.2.1))) = aux_sym_1184 (aux_sym_47 (π₂ γ).1 (sym (aux_decl_508 _ p.2.1)))
      rw [aux_sym_7254 aux_sym_3836 h_step_14905 γ hp, (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 (aux_lem_23150 aux_sym_3836 aux_sym_629 γ) (aux_sym_3836.aux_sym_7739 p hp).1).2.1, hπ₂, aux_eq_lem_1417]
      rfl⟩
  have aux_sym_9157 : ∀ γ : Γ, AuxNs1940 4 (Z.π γ).1 1 := fun γ => by
    show AuxNs1940 4 (π₂ γ).1 1
    rw [hπ₂]; exact aux_lem_18676 (Fin.castAdd_injective _ _) (aux_sym_3836.grp γ).2.1
  obtain ⟨C, hC⟩ := aux_sym_3836.two
  obtain ⟨𝔩, d1, d2⟩ := h_step_48867 (g + g) (r + r) d e _ S Γ |C| aux_sym_3836.aux_sym_5928 aux_sym_3836.conn (fun p hp => (aux_sym_3836.aux_sym_7739 p hp).1)
    (fun γ hγ => aux_lem_23150 aux_sym_3836 aux_sym_629 ⟨γ, hγ⟩) fun p hp R h1 h2 h3 => by
      have := fun j a b => (hC p hp R h1 h2 h3 j a b).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
      rw [(aux_sym_3836.aux_sym_7739 p hp).2, aux_eq_lem_13141 (aux_sym_9624 aux_sym_3836 aux_sym_629 hp false) (aux_sym_9624 aux_sym_3836 aux_sym_629 hp true)]
      exact of_matrix_lem_222 (P := fun z : ℂ => |z.im| ≤ |C| * R) (by rw [zero_im, abs_zero]; positivity) (this false) (this true)
  have hm := fun p hp q hq => complex_sum_eq_of_subgroup_lem d2 (d1 p hp q hq)
  refine ⟨⟨π, ?_, fun j γ => ⟨(aux_sym_3836.grp γ).2.2 j, hπ j γ⟩, ?_, ?_, ?_⟩, ⟨π₂, hπ₂, ?_⟩, hm⟩
  · rintro _ ⟨p, hp, rfl⟩ j; exact aux_sym_9624 aux_sym_3836 aux_sym_629 hp j
  · rintro γ _ ⟨p, hp, rfl⟩
    exact ⟨_, aux_sym_3836.aux_sym_5928.aux_sym_940 γ.1 γ.2 p hp, funext fun j => aux_eq_lem_6409 aux_sym_3836 h_step_14905 aux_sym_629 γ hp j⟩
  · have := aux_lem_3141 aux_sym_4350 aux_sym_725 aux_sym_3338 aux_sym_5150 ht aux_sym_9236 mon aux_sym_4147 aux_sym_10256 aux_sym_3836.aux_sym_5928 aux_sym_3836.conn Z π ⟨fun p hp => ⟨fun j => aux_sym_1184 (aux_sym_358 (aux_sym_2646 j p.2.1)), ?_⟩,
      fun γ => ?_⟩ aux_sym_9157
    · rw [aux_sym_9431, Set.image_image]
      convert this using 4 with p _ j
      show _ = sym (aux_decl_508 (aux_sym_240 j) (aux_decl_508 (Fin.castAdd (r + r)) p.2.1))
      rw [aux_eq_lem_1417, aux_eq_lem_1417]
      ext a b
      simp only [aux_sym_358, aux_sym_2646, submatrix_apply, aux_sym_1124]
    · show aux_sym_1184 (aux_sym_358 (g := g + g) (r := r + r) (sym p.2.1)) =
        aux_sym_1184 (aux_sym_151 (sym (aux_sym_1184 (aux_sym_358 (aux_sym_2646 false p.2.1)))) (sym (aux_sym_1184 (aux_sym_358 (aux_sym_2646 true p.2.1)))))
      rw [aux_eq_lem_13595 (τ := aux_sym_358 _) (aux_sym_9624 aux_sym_3836 aux_sym_629 hp false).2.1, aux_eq_lem_13595 (τ := aux_sym_358 _) (aux_sym_9624 aux_sym_3836 aux_sym_629 hp true).2.1,
        ← aux_eq_lem_2875, ← (aux_sym_3836.aux_sym_7739 p hp).2]
    · simp only [hπ]
      exact (hπ₂ γ).trans ((congrArg aux_sym_8626 (aux_sym_3836.grp γ).1).trans (aux_lem_9259 fun j => (ρ j γ).1))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨n, c, γ, H⟩ := hm p hp q hq
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := H Y hY
    simp only [fun γ => (aux_sym_3836.grp γ).1, map_inv] at this
    simp only [← (aux_sym_3836.aux_sym_7739 p hp).2, ← (aux_sym_3836.aux_sym_7739 q hq).2]
    exact this
  · have := aux_lem_26754 aux_sym_4350 aux_sym_725 aux_sym_5150 ht aux_sym_9236 mon aux_sym_4147 aux_sym_10256 aux_sym_3836.aux_sym_5928 aux_sym_3836.conn Z aux_sym_9157
    rw [Set.image_image]
    convert this using 4 with p j
    exact (aux_eq_lem_1417 _ _).symm
end
end aux_sym_2832.aux_sym_7288
