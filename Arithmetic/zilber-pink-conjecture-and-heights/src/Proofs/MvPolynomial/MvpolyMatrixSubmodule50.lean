import Proofs.Matrix.MatrixDetComplex66
import Proofs.MvPolynomial.MvpolyMatrixSubmodule80

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.Ab
open aux_sym_4729.H aux_sym_4729.H.G
open aux_sym_4729.K (Sc aux_sym_2733 aux_sym_5)
variable {s : Sc} {D : AuxStruct54} {c c₁ c₂ i j : ℕ}
open Matrix Complex aux_sym_6671.L aux_sym_6671.AuxStruct54 Filter
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 aux_decl_331 aux_sym_8728 aux_eq_lem_10830 aux_eq_lem_11842 aux_eq_lem_2783 aux_eq_zero_lem_471 aux_eq_lem_2499 aux_eq_lem_13651)
open aux_sym_6671.N.MatrixDetNs35 (aux_sym_260 aux_sym_231)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs457)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_9406 iff_of_matrix_lem_4 iff_of_matrix_lem_45 aux_le_lem_373)
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ} (z : Z s D)
include z
theorem of_complex_lem_589 {ξ : X → aux_sym_3583 D.n ℂ} (h : AuxNs4484 s w 1 3 fun x => ad D.L ℂ (ξ x)) :
    (AuxNs4484 s w 1 6 fun x => D.e2 (ξ x)) ∧ AuxNs4484 s w 1 8 fun x => aux_sym_260 (D.e2 (ξ x)) :=
  have := z.aux_sym_6
  have : AuxNs4484 s w 1 6 fun x => D.e2 (ξ x) := by
    simp only [AuxStruct54.e2, pow_two]
    exact (AuxNs4484.aux_sym_62.add h).add ((h.aux_sym_73 h).smul (2 : ℂ)⁻¹)
  ⟨this, ((AuxNs4484.const z.aux_sym_5653.2).aux_sym_73 this.aux_sym_79).aux_sym_73 (.const z.aux_sym_5653.1)⟩
theorem of_norm_lem_28 {y : X → aux_sym_3583 D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) :
    (AuxNs4484 s w 1 6 fun x => D.pm (y x)) ∧ AuxNs4484 s w 1 6 fun x => D.aux_sym_68 (y x) := by
  have := z.aux_sym_6
  have e : ∀ y : aux_sym_3583 D.n ℝ, ‖aux_sym_135 y‖ ≤ ‖y‖ := fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (norm_real _).trans_le (norm_le_pi_norm _ i)
  have h : AuxNs4484 s w 1 3 fun x => D.aux_sym_905 (y x) := .aux_decl_76 z fun x B _ p => (h x B p).imp (e _).trans (e _).trans
  have a := ((h.smul I).aux_sym_60 (h.aux_sym_73 h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.aux_sym_73 h)).smul (2 : ℂ)⁻¹).aux_sym_191
  simp only [← pow_two] at a c
  exact ⟨a, c⟩
theorem of_complex_norm_lem_9 {y : X → aux_sym_3583 D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) {v : X → aux_sym_5046 D.n ℂ} (k : AuxNs4484 s w m i v) (b : Bool) :
    AuxNs4484 s w m (i + 9) fun x => aux_sym_7739 (y x) (v x) b := by
  have := z.aux_sym_6
  obtain ⟨a, c⟩ := of_norm_lem_28 z h
  cases b
  exacts [((a.aux_sym_73 k).r (AuxNs4484.aux_sym_62.aux_sym_60 a)).up _, (((AuxNs4484.aux_sym_62.aux_sym_60 c).aux_sym_73 k).r c).up _]
end
theorem aux_lem_9809 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (aux_sym_5578 : Z s D) : auxDef_7448 D (s.aux_sym_326 25) := by
  have := aux_sym_5578.aux_sym_6
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := of_complex_lem_589 aux_sym_5578 (AuxNs4484.aux_decl_76 aux_sym_5578 (w := fun (p : aux_sym_3583 D.n ℝ × aux_sym_5046 D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ aux_sym_5701 p.2.2 p.2.1)
    fun p B b h => .inl (aux_sym_5578.co _ h.1))
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := of_complex_lem_589 aux_sym_5578 (AuxNs4484.aux_decl_76 aux_sym_5578 (w := fun (p : aux_sym_3583 D.n ℝ × (Bool → aux_sym_5046 D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, aux_sym_5701 p.2.2 (p.2.1 b)) fun p B b h => .inl (aux_sym_5578.co _ h.1))
  have aux_sym_5404 := of_complex_norm_lem_9 aux_sym_5578 (y := Prod.fst) (fun p B h => .inr h.2.1) ((aux_sym_8407.aux_sym_73 ((AuxNs4484.wt fun _ _ h => h.2.2 false).add
    ((AuxNs4484.aux_sym_62.aux_sym_60 (of_norm_lem_28 aux_sym_5578 (y := fun _ => D.y₀) fun _ _ _ => .inl aux_sym_5578.aux_sym_3129).1).aux_sym_73 (.wt fun _ _ h => h.2.2 true)))).r aux_sym_6691)
  have aux_sym_5336 := fun b => (of_complex_norm_lem_9 aux_sym_5578 (y := fun _ => D.y₀) (fun _ _ _ => .inl aux_sym_5578.aux_sym_3129)
    ((a2.aux_sym_73 (.wt fun _ _ h => iff_of_matrix_lem_45.2 h.2)).r a1) b).up 25
  have aux_sym_5555 := (((aux_sym_5404 false).add (aux_sym_5404 true)).smul 2).up 25
  unfold AuxNs4484 aux_sym_4729.H.aux_sym_7279 at aux_sym_5336 aux_sym_5555
  beta_reduce at aux_sym_5336 aux_sym_5555
  intro z
  have g : aux_sym_5904 (N.AuxNs1064.mvpolySubalgebraComplexDef_4 _) fun ξ => D.e2 ξ := aux_sym_9621.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((aux_sym_5904.const (aux_sym_9261 D.L ℂ)⁻¹).mul g.aux_sym_79).mul (aux_sym_5904.const (aux_sym_9261 D.L ℂ))).mul (aux_sym_5904.const (z.map ofReal))).mul g
  have p : ∀ b, aux_sym_5904 (N.AuxNs1064.mvpolySubalgebraComplexDef_4 _) fun ξ => aux_sym_7739 D.y₀ (aux_sym_260 (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((aux_sym_5904.const _).mul v).mul (aux_sym_5904.const _)) (((aux_sym_5904.const _).mul v).mul (aux_sym_5904.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ aux_sym_3129).2 y h
  have u := (aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 _ aux_sym_3129).2.1 _ t1)
  have aux_sym_4428 := (((aux_sym_1524 D).2.2 _ aux_sym_3129).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (aux_sym_231 u)] at aux_sym_4428
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((aux_sym_4428 _).1 (aux_lem_28155 h e)).1 ((aux_sym_4428 _).1 (aux_lem_28155 h e)).2),
    fun B μ b => ⟨fun q l => aux_sym_1303 q (aux_sym_5336 l (y, z, μ) B b ⟨h, q⟩), fun q r => of_complex_lem_595 ?_⟩⟩
  have := aux_sym_1303 (r false) (aux_sym_5555 (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← aux_sym_10934 ((aux_sym_4428 (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (aux_sym_260 _), mul_eq_one_comm.1 (aux_sym_231 u), one_mul, mul_one]
  exact of_complex_lem_669 aux_sym_3129 _
open Pointwise in
theorem aux_lem_12317 (lv : F.aux_sym_3085) [aux_sym_2733 s D.n 0] [aux_sym_2733 s c₁ 9] [aux_sym_2733 s c₂ 9] (hs : auxDef_9814 D c₁) (hg : auxDef_10835 D.n c₂) : aux_sym_2678 s 25 (auxDef_7814 D) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  have : aux_sym_2733 s e 12 := ⟨he ▸ aux_sym_5 s _ _⟩
  obtain ⟨c₃, _, h₃⟩ := aux_sym_2030 s (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ⟨aux_sym_5 s _ _⟩, fun G _ ρ 𝒯 A B F hA hB η v sh aux_sym_6589 τ hτ _ h0 hη hw => ?_⟩
  have h_step_1658 : AuxStruct242 (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨aux_sym_7917, n, w, hn, h_step_40688, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB aux_sym_6589 h_step_1658 h_step_1658
  have st : AuxNs262 (ρ false) (ρ false) (aux_decl_638 (ρ false) (ρ false) A⁻¹ v) := fun γ => mem_of_submonoid_lem_4 (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := aux_decl_33 h_step_40688 sp
  have s0 : Stab (aux_sym_4596 (τ false) (τ false)) (aux_decl_638 (ρ false) (ρ false) A⁻¹ v) := mem_of_submodule_linear_map_lem_4 _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact aux_sym_7454 lv F st hτ aux_mem_lem_1661 (by rw [h0]; exact zero_mem _) γ)
  have aux_sym_10729 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ aux_sym_10729 (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ aux_le_lem_10351 hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (aux_lem_804 (aux_sym_7917 _ _ (h_step_40688 i)).1 hBe a.1 a.2))
    (li.map' (aux_decl_679 _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have aux_sym_741 : Continuous fun t : Bool → aux_sym_3583 D.n ℝ => ad D.L ℝ (t false) :=
    (aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := eq_zero_of_continuous_norm_lem F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => aux_sym_4596 (t false) (t false)
      (aux_sym_7674 ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((aux_sym_741.matrix_mul continuous_const).sub (continuous_const.matrix_mul aux_sym_741)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (submodule_eq_lem_2 _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (aux_mem_lem_1948 (sub ⟨i, rfl⟩))) (s0 _ (aux_mem_lem_1948 (sub ⟨i, rfl⟩)))))
      simp only [aux_eq_lem_12910] at hs
      refine funext fun p => congrFun₂ (small li (aux_lem_25091 ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le aux_sym_10729) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, aux_sym_1247, aux_sym_2187⟩ := h_step_40688 i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact aux_sym_1247 b hb, by rw [← aux_sym_2187, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (aux_sym_7917 _ _ (h_step_40688 i)).2 _ rfl
      have := aux_lem_9406 (aux_lem_9406 (iff_of_matrix_lem_4.2 (aux_lem_804 aux_sym_8407 hBe)) h1) (iff_of_matrix_lem_4.2 (aux_lem_804 aux_sym_6691 hBe)) p q
      refine ((congrArg (fun A : aux_sym_5046 D.n ℝ => ‖A p q‖) (aux_lem_6357 lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ aux_sym_10729 (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => mem_of_submodule_linear_map_lem_4 _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (aux_mem_lem_1948 aux_mem_lem_1661))
end aux_sym_6671.aux_sym_4730.Ab
