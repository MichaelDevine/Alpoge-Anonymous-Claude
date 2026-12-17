import Proofs.Matrix.MatrixSubmoduleLinearMap80
import Proofs.MvPolynomial.MvpolyMatrixLinearMap14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.Ab
open Matrix Complex aux_sym_6671.L aux_sym_6671.AuxStruct54 Filter
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 aux_decl_331 aux_sym_8728 aux_eq_lem_10830 aux_eq_lem_11842 aux_eq_lem_2783 aux_eq_zero_lem_471 aux_eq_lem_2499 aux_eq_lem_13651)
open aux_sym_6671.N.MatrixDetNs35 (aux_sym_260 aux_sym_231)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs457)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_9406 iff_of_matrix_lem_4 iff_of_matrix_lem_45 aux_le_lem_373)
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}

def aux_sym_7739 (y : aux_sym_3583 D.n ℝ) (v : aux_sym_5046 D.n ℂ) : Bool → aux_sym_5046 D.n ℂ
  | false => D.pm y * v * (1 - D.pm y)
  | true => (1 - D.aux_sym_68 y) * v * D.aux_sym_68 y
theorem aux_sym_10934 {u v : aux_sym_5046 D.n ℂ} (h : D.AuxNs5301 (u - v) y) : aux_sym_7739 y u = aux_sym_7739 y v := by
  rw [AuxStruct54.AuxNs5301, mul_sub _ u, mul_sub _ u, sub_mul (_ * u), sub_mul (_ * u), sub_eq_zero, sub_eq_zero] at h
  exact funext (Bool.rec h.1 h.2)
theorem of_complex_lem_669 (h : y ∈ D.X) (v : aux_sym_5046 D.n ℂ) : D.AuxNs5301 (v - (aux_sym_7739 y v false + (1 - D.pm y) * aux_sym_7739 y v true)) y := by
  have a : D.pm y * D.pm y = D.pm y := aux_eq_lem_10830 (aux_sym_8728 h)
  have b : D.aux_sym_68 y * D.aux_sym_68 y = D.aux_sym_68 y := aux_eq_lem_2499 (aux_eq_lem_2783 (aux_sym_8728 h))
  have c : D.pm y * D.aux_sym_68 y = 0 := (aux_eq_zero_lem_471 (aux_eq_lem_11842 (aux_sym_8728 h))).2
  have d : D.aux_sym_68 y * D.pm y = 0 := (aux_eq_lem_13651 (A := D.aux_sym_905 y) (X := aux_decl_331 (D.aux_sym_905 y)) (by
    simp only [aux_decl_331, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, mul_assoc])).symm.trans c
  simp only [AuxStruct54.AuxNs5301, aux_sym_7739]
  generalize D.pm y = m at *
  generalize D.aux_sym_68 y = l at *
  constructor
  · linear_combination (norm := noncomm_ring) a * (1 - l) * v * l * (1 - m) - a * v * (1 - m) * (1 - m) - m * v * a
  · linear_combination (norm := noncomm_ring) m * v * c + d * v * (1 - m) * l - (b + d + (1 - l) * c) * v * l * l -
      (1 - l - m) * v * b
theorem aux_lem_28155 (h : y ∈ D.X) {z : aux_sym_5046 D.n ℝ} (e : aux_sym_4596 y y z = 0) : D.AuxNs5301 (z.map ofReal) y := by
  have c : Commute (D.aux_sym_905 y) (z.map ofReal) := by
    rw [AuxStruct54.aux_sym_905, complex_eq_lem_106]
    exact Commute.map (sub_eq_zero.1 e : Commute _ z) ofRealHom.mapMatrix
  have a : Commute (D.pm y) (z.map ofReal) := ((c.smul_left I).sub_left (c.pow_left 2)).smul_left _
  have b : Commute (D.aux_sym_68 y) (z.map ofReal) := (((c.smul_left I).add_left (c.pow_left 2)).smul_left _).neg_left
  rw [AuxStruct54.AuxNs5301, a.eq, mul_assoc, mul_assoc, ← b.eq, ← mul_assoc (1 - _), mul_sub, sub_mul, mul_one, one_mul,
    show D.pm y * D.pm y = D.pm y from aux_eq_lem_10830 (aux_sym_8728 h), show D.aux_sym_68 y * D.aux_sym_68 y = D.aux_sym_68 y from aux_eq_lem_2499 (aux_eq_lem_2783 (aux_sym_8728 h))]
  simp
theorem of_complex_lem_595 {z : aux_sym_5046 D.n ℝ} {μ : ℝ} (h : aux_sym_5701 μ ((2 : ℂ) • (aux_sym_7739 y (z.map ofReal) false + aux_sym_7739 y (z.map ofReal) true))) :
    aux_sym_5701 μ (aux_sym_4596 y y z) := fun i j => by
  have e : ∀ a w : aux_sym_5046 D.n ℝ, (2 : ℂ) • (N.MatrixDetNs5.aux_sym_7848 (ofRealHom.mapMatrix a) * ofRealHom.mapMatrix w * (1 - N.MatrixDetNs5.aux_sym_7848 (ofRealHom.mapMatrix a)) +
      (1 - aux_decl_331 (ofRealHom.mapMatrix a)) * ofRealHom.mapMatrix w * aux_decl_331 (ofRealHom.mapMatrix a)) =
      ofRealHom.mapMatrix (a * w * a - a * a * w - w * a * a - a * a * w * a * a) + I • ofRealHom.mapMatrix (a * w - w * a) :=
    fun a w => by
    have := I_mul_I
    simp only [map_sub, map_mul, N.MatrixDetNs5.aux_sym_7848, aux_decl_331, pow_two, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, mul_assoc]
    match_scalars <;> grind
  refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans (h i j))
  simp only [aux_sym_7739, AuxStruct54.pm, AuxStruct54.aux_sym_68, AuxStruct54.aux_sym_905, complex_eq_lem_106]
  refine Eq.trans ?_ (congrArg (fun A : aux_sym_5046 D.n ℂ => |(A i j).im|) (e (ad D.L ℝ y) z)).symm
  rw [aux_eq_lem_13019]
  generalize ad D.L ℝ y * z - z * ad D.L ℝ y = u
  generalize ad D.L ℝ y * z * ad D.L ℝ y - _ - _ - _ = u'
  simp
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ}
theorem aux_sym_3303 {ξ : X → aux_sym_3583 D.n ℂ} (h : aux_sym_10252 w 1 fun x => ad D.L ℂ (ξ x)) :
    (aux_sym_10252 w 1 fun x => D.e2 (ξ x)) ∧ aux_sym_10252 w 1 fun x => aux_sym_260 (D.e2 (ξ x)) :=
  have : aux_sym_10252 w 1 fun x => D.e2 (ξ x) := by
    simp only [AuxStruct54.e2, pow_two]
    exact ((aux_sym_10252.const 1).add h).add ((h.aux_sym_73 h).smul _)
  ⟨this, ((aux_sym_10252.const _).aux_sym_73 this.aux_sym_79).aux_sym_73 (.const _)⟩
theorem aux_sym_10767 {y : X → aux_sym_3583 D.n ℝ} (h : aux_sym_10252 w 1 fun x => D.aux_sym_905 (y x)) {v : X → aux_sym_5046 D.n ℂ} (k : aux_sym_10252 w m v) (b : Bool) :
    aux_sym_10252 w m fun x => aux_sym_7739 (y x) (v x) b := by
  have a := ((h.smul I).aux_sym_60 (h.aux_sym_73 h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.aux_sym_73 h)).smul (2 : ℂ)⁻¹).aux_sym_191
  simp only [← pow_two] at a c
  cases b
  exacts [(a.aux_sym_73 k).r ((aux_sym_10252.const 1).aux_sym_60 a), (((aux_sym_10252.const 1).aux_sym_60 c).aux_sym_73 k).r c]
end
theorem aux_sym_1303 {R S : Type} [NormedField R] [Norm S] {z : aux_sym_5046 D.n R} {A : aux_sym_5046 D.n S} {K μ : ℝ} (h : aux_sym_5701 μ z) (k : aux_sym_5701 (K * |μ|) A) :
    aux_sym_5701 (K * μ) A := fun i j => (k i j).trans_eq (by rw [abs_of_nonneg ((norm_nonneg _).trans (h i j))])

theorem aux_sym_10434 (aux_sym_6753 : aux_sym_298.auxDef_11976) (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) : aux_sym_4364 := fun D => by
  obtain ⟨c, -⟩ := aux_sym_6753 D
  obtain ⟨K, hK⟩ := (c.B.mulVecLin.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1).exists_norm_le
  have aux_sym_2926 : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖D.co D.y₀ y‖ ≤ |K| * B := fun y h B b =>
    ((hK _ ⟨_, (c.bij.2 y h).1, (c.bij.2 y h).2.2⟩).trans (le_abs_self K)).trans (le_mul_of_one_le_right (abs_nonneg K) (by linarith))
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := aux_sym_3303 (aux_sym_10252.aux_decl_76 (w := fun (p : aux_sym_3583 D.n ℝ × aux_sym_5046 D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ aux_sym_5701 p.2.2 p.2.1) _ fun p B b h => aux_sym_2926 _ h.1 B b)
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_3303 (aux_sym_10252.aux_decl_76 (w := fun (p : aux_sym_3583 D.n ℝ × (Bool → aux_sym_5046 D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, aux_sym_5701 p.2.2 (p.2.1 b)) _ fun p B b h => aux_sym_2926 _ h.1 B b)
  have aux_sym_5404 := aux_sym_10767 (y := Prod.fst) (aux_sym_10252.aux_decl_76 1 fun p B b h => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (h.2.1.trans_eq (one_mul B).symm)))
    ((aux_sym_8407.aux_sym_73 ((aux_sym_10252.wt fun _ _ h => h.2.2 false).add ((aux_sym_10252.const (1 - D.pm D.y₀)).aux_sym_73 (.wt fun _ _ h => h.2.2 true)))).r aux_sym_6691)
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := ((eventually_all.2 fun b => (aux_sym_10767 (y := fun _ => D.y₀) (.const _)
    ((a2.aux_sym_73 (.wt fun _ _ h => iff_of_matrix_lem_45.2 h.2)).r a1) b).ev).and (((aux_sym_5404 false).add (aux_sym_5404 true)).smul 2).ev).exists
  refine ⟨k, fun z => ?_⟩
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

theorem aux_lem_25091 (h : y ∈ D.X) (z : aux_sym_5046 D.n ℝ) : (4 : ℝ) • aux_sym_4596 y y z =
    -(aux_sym_4596 y y (aux_sym_4596 y y (aux_sym_4596 y y (aux_sym_4596 y y (aux_sym_4596 y y z)))) + (5 : ℝ) • aux_sym_4596 y y (aux_sym_4596 y y (aux_sym_4596 y y z))) := by
  have k := (aux_sym_122.aux_sym_4841 h).1
  simp only [aux_eq_lem_13019, ofNat_smul_eq_nsmul]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) (A * A + 4) * k * z - 5 * A * k * z * A - 10 * A * A * z * k + 10 * k * z * A * A +
    5 * A * z * A * k - z * (A * A + 4) * k
theorem small {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ} {x : Fin n → V} (li : LinearIndependent ℝ x) {d : V →ₗ[ℝ] V}
    (p : ∀ z, (4 : ℝ) • d z = -(d (d (d (d (d z)))) + (5 : ℝ) • d (d (d z)))) {t : Fin n → Fin n → ℝ}
    (e : ∀ i, ∑ j, t i j • x j = d (x i)) {ε : ℝ} (b : ∀ i j, |t i j| ≤ ε) (hε : n * ε ≤ 1 / 2) (i : Fin n) : d (x i) = 0 := by
  let L := Fintype.linearCombination ℝ x
  let T := Fintype.linearCombination ℝ t
  have c : ∀ u, d (L u) = L (T u) := fun u => by
    change d (∑ i, u i • x i) = L (∑ i, u i • t i)
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← e]; rfl
  have s : ∀ u, ‖T u‖ ≤ ‖u‖ / 2 := fun u => by
    change ‖∑ j, u j • t j‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖u‖ * ε) fun j _ => (norm_smul (u j) (t j)).trans_le
      (mul_le_mul (norm_le_pi_norm u j) ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (b j j))).2 (b j)) (norm_nonneg _)
        (norm_nonneg _))).trans ?_)
    rw [Finset.card_fin, nsmul_eq_mul]
    nlinarith [norm_nonneg u]
  have z : ∀ u, T u = 0 := fun u => norm_le_zero_iff.1 (by
    have := (congrArg norm ((injective_iff_map_eq_zero L).2 (fun u h => funext (Fintype.linearIndependent_iff.1 li u h))
      (show L ((4 : ℝ) • T u) = L (-(T (T (T (T (T u)))) + (5 : ℝ) • T (T (T u)))) by
        simp only [map_smul, map_neg, map_add, ← c]; exact p _))).trans_le ((norm_neg _).trans_le (norm_add_le _ _))
    rw [norm_smul, norm_smul, Real.norm_ofNat, Real.norm_ofNat] at this
    linarith [s (T u), s (T (T u)), s (T (T (T u))), s (T (T (T (T u)))), norm_nonneg (T u)])
  rw [show x i = L (Pi.single i 1) by simp [L], c, z, map_zero]
theorem eq_zero_of_continuous_norm_lem {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {u : X → E}
    (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) (hz : ∀ t ∈ 𝒯, ‖u t‖ ≤ ε → u t = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ‖u t₀‖ ≤ ε) :
    ∀ t ∈ 𝒯, u t = 0 := fun t ht => hz t ht (not_lt.1 fun h => by
  obtain ⟨s, hs, e⟩ := hc.intermediate_value h₀ ht hu.norm.continuousOn ⟨h0, h.le⟩
  exact hε.ne' (e.symm.trans (norm_eq_zero.2 (hz s hs e.le))))
def aux_decl_679 (n : ℕ) : aux_sym_5046 n ℝ →ₗ[ℝ] Fin n × Fin n → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Pointwise in
theorem aux_sym_5145 : auxDef_2963 := fun lv gram aux_sym_4680 D => by
  obtain ⟨c₁, hs⟩ := aux_sym_4680 D
  obtain ⟨c₂, hg⟩ := gram (Fin D.n × Fin D.n)
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := aux_le_lem_373 (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, fun G _ ρ 𝒯 A B F hA hB η v sh aux_sym_6589 τ hτ _ h0 hη hw => ?_⟩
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
