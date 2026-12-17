import Proofs.MvPolynomial.MvpolyMatrixComplex104
import Proofs.MvPolynomial.MvpolyPolyMatrixLe16
import Proofs.MvPolynomial.MvpolyMatrixDet192
import Proofs.Matrix.MatrixDetLinearMapDefs3
import Proofs.Matrix.MatrixLinearMapComplex13

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.C
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix MvPolynomial Complex Filter Topology aux_sym_4729 aux_sym_4729.AuxNs475 aux_sym_4729.AuxNs475.AuxNs6027
open aux_sym_3620 (aux_sym_5576 aux_sym_6304)
open aux_sym_3620.AuxNs931 (of_complex_lem_695 aux_lem_31096 aux_lem_26670 aux_lem_8843 aux_lem_32003 of_complex_lem_898 sum_mem_of_finset_lem_13 of_matrix_complex_lem_38 det_card_lem matrix_card_lem_2 aux_mem_lem_2400 aux_lem_3265)
open aux_sym_4729.AuxNs475.aux_sym_9386 (aux_sym_5458 aux_sym_9571 aux_sym_225 aux_sym_10496)
open aux_sym_4729.AuxNs475.AuxNs4441 (AuxStruct50)

def aux_sym_9224 (D : AuxStruct54) {κ : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (R : ℕ) (𝔉 : aux_sym_3583 D.n ℝ → Prop) : Prop := ∃ a ≤ R, ∃ (w : V a → aux_sym_3583 D.n ℝ) (u : V a → κ → ℂ),
  (∀ y, 𝔉 y → y ∈ w '' aux_sym_8115 a) ∧ (∀ z ∈ aux_sym_8115 a, w z ∈ D.X ∧ (∀ i, AnalyticAt ℂ (fun z => D.co D.y₀ (w z) i) z) ∧
    (∀ i, AnalyticAt ℂ (u · i) z) ∧ aux_sym_9078.aux_sym_5591 (u z) (θ (w z)) ∧ ∀ᶠ x in 𝓝[≠] z, w x ≠ w z) ∧
  ∀ (J : Type) [Fintype J] [DecidableEq J] (L : List (AuxNs6402.aux_sym_6047 J)) z c b, R ≤ b → AuxStruct50 L z b → aux_sym_6304 L c b → ∃ L', (∀ u ∈ L, u ∈ L') ∧
    AuxNs6402.listDef_44 (A 6 b) L' ∧ aux_sym_6304 L' (c + 7) (A 6 b) ∧ (∀ i, aux_sym_5576 L' (A 6 b) fun t => u (z t) i) ∧ ∀ i, aux_sym_5576 L' (A 6 b) fun t => D.co D.y₀ (w (z t)) i
structure aux_sym_995 {α : Type} (C : (α → Prop) → ℕ → Prop) : Prop where
  un : ∀ (ι : Type) [Fintype ι] (𝔉 : ι → α → Prop) c k, (∀ i, C (𝔉 i) c) → Fintype.card ι ≤ k → C (fun y => ∃ i, 𝔉 i y) (k * c)
  up : ∀ 𝔉 h_step_26666 c c', C 𝔉 c → (∀ y, h_step_26666 y → 𝔉 y) → c ≤ c' → C h_step_26666 c'
theorem of_list_lem_40 {J : Type} [Fintype J] [DecidableEq J] {L : List (AuxNs6402.aux_sym_6047 J)} {c b b' : ℕ} (h : aux_sym_6304 L c b) (l : b ≤ b') : aux_sym_6304 L c b' :=
  fun κ _ _ n e S H P u => h κ n e S H P (l.trans u)
variable {D : AuxStruct54} {a b r q R Z M c₀ : ℕ} {O : Set (aux_sym_3583 D.n ℝ)} {ψ : aux_sym_3583 D.n ℝ → V r}
  {G : aux_sym_3583 D.n ℝ → aux_sym_3528 D.n q} {G' : aux_sym_3583 D.n ℝ → aux_sym_3528 q D.n} {S₀ : aux_sym_9930 q} {S₁ : aux_sym_3528 q D.n} {φ : V a → V r}

theorem mem_of_complex_list_lem_2 (H : aux_sym_10496) {J : Type} [Fintype J] [DecidableEq J] {L : List (AuxNs6402.aux_sym_6047 J)} {c : ℕ} (B : aux_sym_6058 b) (n : D.n ≤ b)
    (no : AuxNs6402.listDef_44 (A 3 b) L) (aux_sym_5653 : aux_sym_6304 L c (A 3 b)) {P : (J → ℝ) → aux_sym_5046 D.n ℂ} {y : (J → ℝ) → aux_sym_3583 D.n ℝ} (w : ∀ i j, aux_sym_5576 L (A 3 b) fun t => P t i j)
    (s : ∀ t, P t * D.aux_sym_68 D.y₀ = P t ∧ aux_sym_5458 (P t) (y t)) : ∃ L', (∀ u ∈ L, u ∈ L') ∧ AuxNs6402.listDef_44 (A 6 b) L' ∧ aux_sym_6304 L' (c + 1) (A 6 b) ∧
      ∀ i, aux_sym_5576 L' (A 6 b) fun t => D.co D.y₀ (y t) i := by
  obtain ⟨_, K, pt, β, d1, -, d3⟩ := aux_sym_9386.aux_sym_94 H D
  have aux_sym_1573 := fun t => (d3 (P t)).2 _ (s t).1 (s t).2
  have e : ∀ t, D.co D.y₀ (y t) = β (K.Λ (aux_sym_225 (aux_sym_9571 (P t)))) := fun t => by
    obtain ⟨v, m, k⟩ := (aux_sym_1573 t).2
    rw [aux_sym_5458.eq H ((d3 _).1 (aux_sym_1573 t)) (s t).2, ← k, K.aux_sym_5420.2, (d1 v m).2.1]
  have aux_sym_3055 : ∀ i j, aux_sym_5576 L (A 3 b) fun t => aux_sym_10665.P.aux_decl_406 (D.aux_sym_68 D.y₀) (P t) i j := fun i j => aux_lem_8843 (aux_lem_31096
    (of_matrix_complex_lem_38 (of_matrix_complex_lem_38 (P := fun _ => D.aux_sym_68 D.y₀) (fun _ _ => of_complex_lem_695 0 _) w) (Q := fun _ => D.aux_sym_68 D.y₀) (fun _ _ => of_complex_lem_695 0 _) i j) (by omega)) (of_complex_lem_695 _ _)
  have aux_sym_9071 : Fintype.card (Fin D.n) * A 3 b ≤ A 4 b := AuxNs4961.aux_sym_255 B ((Fintype.card_fin _).trans_le (AuxNs4961.aux_sym_151 n)) le_rfl
  have aux_sym_6438 : A 3 b ≤ A 4 b := AuxNs4961.aux_le_lem_8047 (by decide)
  have aux_sym_6135 : A 4 b + A 4 b ≤ A 5 b := AuxNs4961.ad B le_rfl le_rfl
  have aux_sym_1912 : 16 + A 5 b ≤ A 6 b := AuxNs4961.ad B (AuxNs4961.aux_sym_2745 B (by decide)) le_rfl
  obtain ⟨L', l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := aux_mem_lem_2400 aux_sym_3620.aux_sym_10360.aux_lem_6998 aux_sym_3620.aux_sym_10360.aux_lem_21743 (B := A 6 b) (by omega) (by omega) (aux_lem_31096 (det_card_lem aux_sym_3055) aux_sym_9071)
    (fun t => (aux_sym_1573 t).1) (aux_lem_3265 no aux_sym_6438) (of_list_lem_40 aux_sym_5653 (by omega))
  refine ⟨L', l1, aux_lem_3265 aux_sym_2187 (by omega), aux_sym_3490, fun i => ?_⟩
  have : ∀ t, D.co D.y₀ (y t) i = ∑ p, β (K.Λ fun j => if p = j then 1 else 0) i * aux_sym_225 (aux_sym_9571 (P t)) p := fun t =>
    (congrFun ((e t).trans ((β.comp K.Λ).toLinearMap.pi_apply_eq_sum_univ _)) i).trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun p _ => mul_comm _ _))
  simp only [this]
  exact sum_mem_of_finset_lem_13 _ fun p => of_complex_lem_898 _ (aux_lem_31096 (aux_lem_32003 aux_sym_1247 (aux_lem_26670 l1 (of_matrix_complex_lem_38 w (matrix_card_lem_2 aux_sym_3055) p.1 p.2))) (by omega))
theorem aux_lem_23170 {y} {g : aux_sym_3528 D.n q} (m : y ∈ D.X) (f : aux_sym_6424 D S₀ S₁ y g) : aux_sym_5458 (g * S₁) y := by
  choose u hu using fun j => (f.2.1 (D.aux_sym_68 y *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, aux_sym_10665.P.aux_eq_lem_9013 m])
  exact ⟨m, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((f.2.1 _).2 ⟨v, rfl⟩), (of u)ᵀ,
    Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)⟩

section
variable (H : aux_sym_10496) (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_10449 : auxDef_2474) (aux_sym_4565 : auxDef_13956) (un : auxDef_6783) (no : auxDef_10920) (aux_sym_6407 : AuxNs475.auxDef_13518) (aux_sym_4440 : auxDef_9806)
  {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : AuxNs4220 ζ F) (g : AuxStruct92 D b)
include H ho aux_sym_10449 aux_sym_4565 un no aux_sym_6407 aux_sym_4440 M0 aux_sym_7414 bs o g
section
variable (l : b ≤ R) (aux_sym_5944 : A 9 (F^[2] R) ≤ Z) (ac : aux_sym_8442 D M θ ζ b O ψ) (fr : aux_sym_2504 D M b O ψ G G' S₀ S₁)
include l aux_sym_5944 ac fr
theorem aux_decl_164 (c : AuxNs204 ζ R 1000 φ) (mp : Set.MapsTo φ (aux_sym_6279 1000 a) (ψ '' O)) : ∃ 𝔉 : _ → Prop,
    (∀ γ ∈ D.aux_sym_5807 M, aux_sym_9224 D θ Z fun x => 𝔉 (aux_sym_47 γ x)) ∧ ∀ x ∈ AuxStruct101 a, ∃ w ∈ O, 𝔉 w ∧ aux_sym_10910 (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := H.aux_sym_1771 D
  have aux_sym_5420 := c.1.aux_sym_5420
  have aux_sym_5368 : aux_sym_6058 R := le_trans g.aux_sym_10448.1 l
  have gp : ∀ k, ∀ x ∈ aux_sym_6279 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    aux_sym_10449 s ζ F R o aux_sym_5368 a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (aux_sym_5420 x u) k) (c.1.aux_sym_4870 k)
  have aux_sym_1501 : R ≤ F^[2] R := aux_lem_28344 o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp aux_sym_1501 aux_sym_5944
  obtain ⟨⟨aux_sym_6895, -, m, aux_sym_6506, f, aux_sym_4826, aux_sym_4870, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : aux_sym_6058 S := le_trans aux_sym_5368 aux_sym_1501
  have aux_sym_9270 := l.trans aux_sym_1501
  have aux_sym_3125 := g.aux_sym_10448.2.1.trans aux_sym_9270
  have aux_sym_9003 : (1 : V a) ∈ AuxStruct101 a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (aux_subset_lem_218 (by norm_num) aux_sym_9003)
  obtain ⟨γ, hγ, h_step_24289⟩ := ac.aux_sym_3679 y₀ u₀
  obtain ⟨y, T, p, aux_sym_3129, e⟩ := aux_sym_4565 D M κ θ 𝒯 M0 aux_sym_7414 bs s ζ b r O ψ a φ ac aux_sym_5420 mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (aux_subset_lem_218 (by norm_num) aux_sym_9003)
    have := exp_le_lem_224 (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 aux_sym_9270) (AuxNs4961.aux_sym_255 B (j := 0) (AuxNs4961.aux_sym_2745 B (by decide)) le_rfl)) (AuxNs4961.aux_sym_151 aux_sym_9270)) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 aux_sym_9270) (AuxNs4961.aux_sym_151 le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact aux_sym_3129 ▸ h_step_24289.trans this
  obtain ⟨N, aux_sym_1545, hT, gy⟩ := un D M (A 3 S) a y T (aux_lem_28044 g (AuxNs4961.aux_sym_151 aux_sym_9270)) (AuxNs4961.aux_sym_151 (aux_sym_6895.trans aux_sym_1501)) p n0
  rw [AuxNs4961.aux_eq_lem_6854] at aux_sym_1545 hT gy
  have hψ : ∀ z ∈ aux_sym_2849 (3 / 4) a, ∀ k, ψ (y z) k = f (aux_sym_2758 z) (ι k) := fun z u k => (congrFun (e z (aux_decl_162 u)).2 k).trans (hι k _ (aux_lem_1643 u))
  have aux_sym_5355 : AuxNs462 (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => aux_sym_10665.aux_sym_364 D (T j) :=
    aux_lem_15969 K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ aux_eq_zero_lem_259 (aux_sym_1545.2.2 j j j).2, aux_lem_14130 (hT j).2 (AuxNs4961.aux_le_lem_8047 (by decide))⟩)
      ⟨AuxNs4961.aux_sym_151 (aux_sym_6895.trans aux_sym_1501), AuxNs4961.aux_sym_151 aux_sym_3125, AuxNs4961.aux_sym_151 (fr.aux_sym_5811.1.trans aux_sym_9270)⟩ fun z u v =>
      exp_le_lem_224 (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => aux_le_lem_8296 u j) (AuxNs4961.aux_sym_2745 B (by decide))
        ((gy z u).trans (norm_exp_le_lem u v (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_le_lem_8047 (by decide)) (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_2745 B (by decide)) le_rfl)) (AuxNs4961.aux_le_lem_8047 (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (aux_decl_162 u)).2 ▸
          aux_lem_20000 u (gp k _ (aux_mem_lem_2597 u)) (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_151 aux_sym_1501)))
        (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 aux_sym_9270) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) le_rfl)) (AuxNs4961.aux_sym_151 aux_sym_9270)) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 aux_sym_9270) (AuxNs4961.aux_le_lem_8047 (by decide)))
  have fl : ∀ z ∈ aux_sym_2849 (3 / 4) a, aux_sym_6424 D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (aux_decl_162 u)).1).2
  obtain ⟨aux_sym_6886, hn⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (aux_lem_28044 g (AuxNs4961.aux_sym_151 aux_sym_9270)) p (n0.trans (Nat.cast_le.2 (AuxNs4961.aux_le_lem_8047 (by decide)))) aux_sym_1545
    (fun j => (hT j).1) aux_sym_5355 fl
  obtain ⟨Γ, h_step_34631, hΓ⟩ := fr.aux_sym_7426
  rw [AuxNs4961.aux_eq_lem_6854] at hn
  obtain ⟨ι₀, h₀⟩ := ac.aux_sym_5344
  have aux_sym_7072 : S ≤ Z := (AuxNs4961.aux_sym_151 le_rfl).trans aux_sym_5944
  refine ⟨(· ∈ y '' aux_sym_8115 a), fun δ hδ => ?_, fun x u => ?_⟩
  · have aux_sym_1524 : auxDef_4889 D.L D.y₀ δ⁻¹ := (((aux_sym_6671.L.aux_lem_8125 D M).1 _).1 (inv_mem hδ)).1
    have aux_sym_1718 := fun z (u : z ∈ aux_sym_8115 a) => p.2.1 (aux_decl_162 (aux_sym_3409 u))
    refine ⟨a, (aux_sym_6895.trans aux_sym_1501).trans aux_sym_7072, fun z => aux_sym_47 δ⁻¹ (y z), fun z i => f (aux_sym_2758 z) (ι (ι₀ i)),
      fun x ⟨z, u, k⟩ => ⟨z, u, (congrArg (aux_sym_47 δ⁻¹) k).trans (MvpolyPolyNs52.aux_sym_6869 δ x)⟩, fun z u => ⟨aux_sym_122.aux_sym_7798 aux_sym_1524 (aux_sym_1718 z u), fun i => ?_,
        fun i => analyticAt_pi_iff.1 ((aux_sym_4826.1 _ (aux_lem_1643 (aux_sym_3409 u))).comp (complex_analytic_lem_114 z)) _, ?_, ?_⟩, fun J _ _ L z c b' hb aux_sym_490 aux_sym_5653 => ?_⟩
    · obtain ⟨χ, aux_sym_5336, aux_sym_5555⟩ := ((ho D).2.1 _ (((ho D).2.1 (fun y => D.co D.y₀ y i)
        ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 _ aux_sym_1524)).2.1
      exact complex_analytic_lem_133 K p (aux_decl_162 (aux_sym_3409 u)) (g := fun x => D.co D.y₀ (aux_sym_47 δ⁻¹ x) i) ⟨χ, aux_sym_5336 _ ⟨_, aux_sym_1718 z u, rfl⟩, eventually_mem_nhdsWithin.mono aux_sym_5555⟩
    · obtain ⟨c, c0, k⟩ := h₀ _ (e z (aux_decl_162 (aux_sym_3409 u))).1
      obtain ⟨c', c1, k'⟩ := (bs.sep _ (aux_sym_1718 z u) _ (aux_sym_122.aux_sym_7798 aux_sym_1524 (aux_sym_1718 z u))).2 ⟨_, inv_mem hδ, rfl⟩
      exact ⟨c' * c, mul_ne_zero c1 c0, funext fun i => by
        rw [k', Pi.smul_apply, Pi.smul_apply, k, hψ z (aux_sym_3409 u), smul_eq_mul, smul_eq_mul, mul_assoc]⟩
    · refine ((aux_lem_19921 (aux_sym_5420 _ (aux_lem_1643 (aux_sym_3409 u))).differentiableAt (im _ (aux_lem_1643 (aux_sym_3409 u))) (φ (aux_sym_2758 z))).and
        (nhdsWithin_le_nhds (aux_lem_4326.mem_nhds (aux_decl_162 (aux_sym_3409 u))))).mono fun w v h => v.1 ?_
      rw [← (e w v.2).2, MvpolyPolyNs52.inj _ h, (e z (aux_decl_162 (aux_sym_3409 u))).2]
    · have aux_sym_5898 := aux_sym_7072.trans hb
      obtain ⟨L₁, l1, aux_sym_1247, aux_sym_2187, aux_sym_3490, aux_sym_10256⟩ := AuxNs4441.aux_sym_216 aux_sym_3620.aux_sym_10360.aux_lem_6998 aux_sym_3620.aux_sym_10360.aux_lem_12314 aux_sym_3620.aux_sym_10360.aux_lem_21743 aux_sym_4440 aux_sym_490 (of_list_lem_40 aux_sym_5653 (AuxNs4961.aux_sym_151 le_rfl))
        le_rfl (κ := aux_sym_9261 D.L ℂ) (le_trans B aux_sym_5898) ((aux_sym_6506.trans aux_sym_1501).trans aux_sym_5898) (aux_sym_4826.mono (aux_sym_1501.trans aux_sym_5898) subset_rfl)
        (fun i => (aux_sym_4870 i).mono (aux_sym_1501.trans aux_sym_5898) subset_rfl fun _ _ => rfl) (AuxNs4441.aux_lem_22431 aux_sym_5355 (aux_sym_5944.trans hb))
        (aux_lem_23974 K p (fun z u => (e z u).1) fr aux_sym_4826 hψ (((AuxNs4961.ad B (AuxNs4961.ad B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_151 aux_sym_1501)) (AuxNs4961.aux_sym_151 aux_sym_9270)).trans aux_sym_5944).trans hb))
        (aux_sym_6671.L.det_ne_zero_lem_7 D.mem) fun i k => ((aux_sym_360.aux_sym_1783 (u := fun z => ψ (y z)) (h_step_34631 i k) fun t => aux_sym_360.aux_lem_528 ⟨ι t, fun z u => hψ z u t⟩).mono
          ((mul_one b).trans_le (aux_sym_9270.trans aux_sym_5898))).congr fun z u => congrFun₂ (hΓ _ (e z (aux_decl_162 u)).1) i k
      obtain ⟨L', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := mem_of_complex_list_lem_2 H (le_trans B aux_sym_5898) (aux_sym_3125.trans aux_sym_5898) aux_sym_1247 aux_sym_2187 (P := fun t => aux_sym_10665.aux_sym_364 D δ⁻¹ * (G (y (z t)) * S₁))
        (y := fun t => aux_sym_47 δ⁻¹ (y (z t))) (fun i j => aux_lem_31096 (of_matrix_complex_lem_38 (P := fun _ => aux_sym_10665.aux_sym_364 D δ⁻¹) (fun _ _ => of_complex_lem_695 0 _)
          (of_matrix_complex_lem_38 aux_sym_10256 (Q := fun _ => S₁) fun _ _ => of_complex_lem_695 0 _) i j) (by omega)) fun t =>
        ⟨by rw [Matrix.mul_assoc, Matrix.mul_assoc, (fl _ (aux_sym_3409 (aux_sym_490.aux_sym_3409 t))).1], (aux_lem_23170 (aux_sym_1718 _ (aux_sym_490.aux_sym_3409 t)) (fl _ (aux_sym_3409 (aux_sym_490.aux_sym_3409 t)))).aux_sym_79
          (aux_sym_10665.P.aux_eq_lem_10405 aux_sym_1524).1 ((aux_sym_10665.P.aux_eq_lem_10405 aux_sym_1524).2.2 _ (aux_sym_1718 _ (aux_sym_490.aux_sym_3409 t)))⟩
      exact ⟨L', fun u m => aux_sym_5336 u (l1 u m), aux_sym_5555, aux_sym_3657, fun i => aux_lem_31096 (aux_lem_26670 aux_sym_5336 (aux_sym_3490 _)) (AuxNs4961.aux_le_lem_8047 (by decide)), aux_sym_9236⟩
  · obtain ⟨z, hz, rfl⟩ := aux_le_lem_3914 u
    have aux_sym_10669 : z ∈ aux_sym_8115 a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, aux_sym_8270, tr⟩ := hn z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := aux_sym_6407 D _ a N (aux_lem_28044 g (AuxNs4961.aux_sym_151 aux_sym_9270)) (aux_lem_16562 aux_sym_1545 (AuxNs4961.aux_le_lem_8047 (by decide))) aux_sym_6886 (fun j => (z j).im) (fun j => (hz j).2) x hx aux_sym_8270 _ tr
    rw [AuxNs4961.aux_eq_lem_6854] at this
    exact ⟨y z, (e z (aux_decl_162 (aux_sym_3409 aux_sym_10669))).1, ⟨z, aux_sym_10669, rfl⟩, this, (e z (aux_decl_162 (aux_sym_3409 aux_sym_10669))).2⟩

theorem aux_sym_7565 {C} (cl : aux_sym_995 C) (ce : ∀ 𝔉, aux_sym_9224 D θ Z 𝔉 → C 𝔉 c₀) (aux_sym_3836 : AuxNs2555 ζ R (Set.univ : Set (V r)) (auxDef_5809 ζ b)) :
    ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.aux_sym_5807 M, C (fun x => 𝔉 (aux_sym_47 γ x)) (R * c₀)) ∧
      ∀ x ∈ O, ∃ γ ∈ D.aux_sym_5807 M, 𝔉 (aux_sym_47 γ x) ∧ aux_sym_10910 (A 8 (F^[2] R)) (aux_sym_47 γ x) := by
  obtain ⟨N, hN, a, φ, c, aux_sym_3836⟩ := aux_sym_3836
  have : ∀ i, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.aux_sym_5807 M, C (fun x => 𝔉 (aux_sym_47 γ x)) c₀) ∧
      ∀ x ∈ AuxStruct101 (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ aux_sym_10910 (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ AuxStruct101 (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ aux_sym_6279 1000 (a i) := aux_subset_lem_218 (by norm_num) u
      exact (aux_decl_164 H ho aux_sym_10449 aux_sym_4565 un no aux_sym_6407 aux_sym_4440 M0 aux_sym_7414 bs o g l aux_sym_5944 ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k =>
          ⟨fun γ m => ce _ (k.1 γ m), fun x u _ => k.2 x u⟩
    · exact ⟨fun _ => False, fun _ _ => cl.up _ _ _ _ (cl.un Empty (fun _ _ => False) c₀ 1 (·.elim) (by simp)) (fun _ => False.elim)
        (one_mul _).le, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨fun x => ∃ i, 𝔉 i x, fun γ m => cl.un _ _ _ _ (fun i => h i γ m) ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := aux_sym_3836 (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.aux_sym_5344
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', h_step_5013, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero h_step_5013 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem AuxNs334 (ce : auxDef_8050) (sg : auxDef_11804) (al : AuxNs573 D M θ ζ b) {C} (cc : aux_sym_995 C) (aux_sym_5944 : aux_sym_17 (aux_sym_8270 F) b ≤ Z) (hc : ∀ 𝔉, aux_sym_9224 D θ Z 𝔉 → C 𝔉 c₀) :
    C (aux_sym_6687 D b) (Z * (Z * (Z * c₀))) := by
  classical
  obtain ⟨𝒪, n, aux_sym_3836, h⟩ := al
  have B := g.aux_sym_10448.1
  have l : b ≤ F^[115 * b] b := aux_lem_28344 o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ aux_sym_17 (aux_sym_8270 F) b := by
    have aux_sym_6691 : b + b ≤ aux_sym_8270 F b := ((AuxNs4961.ad B (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_151 le_rfl)).trans (o.aux_sym_8744.le b)).trans (aux_lem_28344 o (j := 1) (k := 99) (by decide) b)
    have aux_sym_8407 : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (AuxNs4961.aux_le_lem_8047 (k := 9 + 9) (by decide)).trans (AuxNs4961.aux_eq_lem_6854.ge.trans ((o.aux_sym_8744.le _).trans (o.aux_sym_8744.mono (o.aux_sym_8744.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, aux_sym_4729.aux_sym_17]
    generalize aux_sym_8270 F b = t at aux_sym_6691
    rw [aux_sym_8270, ← Function.iterate_mul]
    exact aux_lem_28344 o (by omega) b
  have cl : ∀ r ≤ b, AuxNs2555 ζ (F^[115 * b] b) (Set.univ : Set (V r)) (auxDef_5809 ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (aux_lem_28344 o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  replace L := L.trans aux_sym_5944
  have : ∀ O : 𝒪, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.aux_sym_5807 M, C (fun x => 𝔉 (aux_sym_47 γ x)) (R * c₀)) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.aux_sym_5807 M, 𝔉 (aux_sym_47 γ x) ∧ aux_sym_10910 (A 8 (F^[2] R)) (aux_sym_47 γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    aux_sym_7565 H ho aux_sym_10449 aux_sym_4565 un no aux_sym_6407 aux_sym_4440 M0 aux_sym_7414 bs o g l ((AuxNs4961.aux_le_lem_8047 (by decide)).trans L) ac fr cc hc (cl r ac.op.1)
  choose 𝔉 k k' using this
  have aux_sym_1501 : R ≤ F^[2] R := aux_lem_28344 o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k' aux_sym_1501
  have aux_sym_9270 : b ≤ A 8 S := AuxNs4961.aux_sym_151 (l.trans aux_sym_1501)
  have aux_sym_5329 : aux_sym_6058 (A 8 S) := le_trans B aux_sym_9270
  have h_step_30105 := g.aux_sym_10448.2.1.trans aux_sym_9270
  obtain ⟨Γ, aux_sym_10825, G2⟩ := AuxNs3530.finset_card_iff_lem_4 D.n (AuxNs924.aux_sym_9569^[10] (A 2 (A 8 S)))
  have h_step_42444 : Γ.card ≤ Z := (aux_sym_10825.trans (MvpolyPolyNs52.aux_sym_1771 ((AuxNs4961.aux_sym_151 h_step_30105).trans (AuxNs924.aux_sym_2349 10 _)))).trans ((Function.iterate_add_apply AuxNs924.aux_sym_9569 2 10 _).ge.trans
    ((AuxNs924.aux_le_lem_5047 (aux_sym_5329.trans (AuxNs4961.aux_sym_151 le_rfl)) (by decide)).trans ((AuxNs4961.aux_eq_lem_6854.trans AuxNs4961.aux_eq_lem_6854).le.trans ((AuxNs4961.aux_le_lem_8047 (by decide)).trans L))))
  have aux_sym_2533 : R ≤ Z := (AuxNs4961.aux_sym_151 aux_sym_1501).trans L
  refine cc.up _ _ _ _ (cc.un (Γ.filter (· ∈ D.aux_sym_5807 M)) (fun γ x => ∃ O, 𝔉 O (aux_sym_47 γ.1 x)) _ Z (fun γ => cc.un _ _ _ Z
    (fun O => k O _ (Finset.mem_filter.1 γ.2).2) ((Fintype.card_coe 𝒪).trans_le (n.trans (l.trans aux_sym_2533))))
      ((Fintype.card_coe _).trans_le ((Γ.card_filter_le _).trans h_step_42444))) (fun x ⟨P, p1, p2⟩ => ?_) (by gcongr)
  obtain ⟨O, v, w⟩ := aux_sym_3836 x p2.1
  obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
  exact ⟨⟨γ, Finset.mem_filter.2 ⟨(G2 γ).2 (MvpolyPolyNs52.small sg aux_sym_5329 h_step_30105 (aux_lem_14130 p1 aux_sym_9270) (((aux_sym_6671.L.aux_lem_8125 D M).1 _).1 hγ).1 (aux_lem_12521 p2
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 aux_sym_9270))) p'), hγ⟩⟩, _, p⟩
end
end AuxNs5875.C
