import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly61

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.IntermediateFieldMvpolyNs23
open IntermediateField GT aux_sym_10583 Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644 (aux_lem_12473 aux_eq_lem_8509 aux_eq_lem_8291 aux_eq_lem_10324 prod_eq_lem_56 alg_hom_eq_lem_114)
open aux_sym_9017.AuxNs2015 (aux_sym_5923 aux_sym_53 aux_lem_29006 det_eq_of_matrix_lem_46 aux_sym_9404 aux_le_lem_2151 aux_sym_27 nz aux_sym_6691 aux_sym_3389 aux_sym_8407)
open AuxNs5946 (aux_sym_7787)
section
variable {K : Type} [Field K] {W : ValuationSubring K}
theorem aux_eq_lem_9693 {a : K} (m : a ∈ W) (m' : a⁻¹ ∈ W) : aux_sym_4713 W a⁻¹ = (aux_sym_4713 W a)⁻¹ := by
  by_cases z : a = 0
  · rw [z, inv_zero, aux_lem_12473, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← aux_eq_lem_8291 m m', mul_inv_cancel₀ z, aux_eq_lem_8509])
theorem aux_sym_9775 {a b : K} (aux_sym_9440 : a ∈ W) (m : b ∈ W) (m' : b⁻¹ ∈ W) : aux_sym_4713 W (a / b) = aux_sym_4713 W a / aux_sym_4713 W b := by
  rw [div_eq_mul_inv, aux_eq_lem_8291 aux_sym_9440 m', aux_eq_lem_9693 m m', div_eq_mul_inv]
theorem aux_sym_4457 {a b : K} (aux_sym_9440 : a ∈ W) (m' : b⁻¹ ∈ W) : a / b ∈ W := by
  rw [div_eq_mul_inv]; exact mul_mem aux_sym_9440 m'
theorem matrix_det_lem_6 {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → aux_sym_5292 W → aux_sym_5292 W}
    (hD : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (aux_sym_4713 W a) = aux_sym_4713 W (D i a)) {l : ℕ} {e : Fin l → K} {h : κ → K} (aux_sym_5495 : ∀ j, e j ∈ W)
    (aux_sym_442 : ∀ c, h c ∈ W) (aux_sym_3 : (∏ c, h c)⁻¹ ∈ W) (aux_sym_5355 : (Matrix.of fun a c => D a (h c)).det ∈ W) (m : ℕ) :
    aux_sym_4713 W ((∏ j, e j) * ((Matrix.of fun a c => D a (h c)).det / ∏ c, h c) ^ m) =
      (∏ j, aux_sym_4713 W (e j)) * ((Matrix.of fun a c => D' a (aux_sym_4713 W (h c))).det / ∏ c, aux_sym_4713 W (h c)) ^ m := by
  have q := aux_sym_4457 aux_sym_5355 aux_sym_3
  have e1 : (Matrix.of fun a c => D a (h c)).map (aux_sym_4713 W) = Matrix.of fun a c => D' a (aux_sym_4713 W (h c)) :=
    Matrix.ext fun a c => (hD a _ (aux_sym_442 c)).2.symm
  rw [aux_eq_lem_8291 (prod_mem fun j _ => aux_sym_5495 j) (pow_mem q m), aux_eq_lem_10324 q, aux_sym_9775 aux_sym_5355 (prod_mem fun c _ => aux_sym_442 c) aux_sym_3, prod_eq_lem_56 _ aux_sym_5495, prod_eq_lem_56 _ aux_sym_442,
    det_eq_of_matrix_lem_46 (Matrix.of fun a c => D a (h c)) fun a c => (hD a _ (aux_sym_442 c)).1, e1]
end
theorem mvpoly_eventually_lt_lem {W : aux_sym_7879 aux_sym_7787} (hW : aux_sym_22 W) {K K' ι σ : Type} [Field K] [Algebra aux_sym_7787 K] [aux_sym_7723 aux_sym_7787 K] [Field K'] [Algebra aux_sym_7787 K'] [aux_sym_7723 aux_sym_7787 K']
    [Algebra K K'] [IsScalarTower aux_sym_7787 K K'] [Finite ι] [Fintype σ] (x : ι → K') (u : K') {l : ℕ} (e : Fin l → K') (h : σ → K') (d : K')
    {P : MvPolynomial σ K} {γ : σ →₀ ℕ} {A B n : ℕ} (hγ : γ ∈ P.support)
    (m : u ^ A * (∏ j, e j) ^ B * (MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a)) ∈ aux_sym_251 K x ^ A) :
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], ∃ Q : MvPolynomial σ (aux_sym_5292 (W K p)), γ ∈ Q.support ∧ Q.totalDegree < p ∧
      aux_sym_4713 (W K' p) u ^ A * (∏ j, aux_sym_4713 (W K' p) (e j)) ^ B * (aux_sym_4713 (W K' p) u ^ n * MvPolynomial.aeval (aux_sym_4713 (W K' p) ∘ h) Q /
        (aux_sym_4713 (W K' p) d * ∏ a, aux_sym_4713 (W K' p) (h a) ^ γ a)) ∈ aux_sym_251 (aux_sym_5292 (W K p)) (aux_sym_4713 (W K' p) ∘ x) ^ A := by
  have eq : MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a) = u ^ n * MvPolynomial.aeval h P / (d * ∏ a, h a ^ γ a) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [eq] at m
  filter_upwards [(eventually_gt_atTop P.totalDegree).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop), aux_sym_3389 hW K x A,
    nz hW (MvPolynomial.mem_support_iff.1 hγ), (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s),
    eventually_all.2 fun i => hW.mem K' (h i), eventually_all.2 fun i => hW.mem K' (e i), hW.mem K' d, hW.mem K' u,
    hW.mem K' (MvPolynomial.aeval h P), hW.mem K' (d * ∏ a, h a ^ γ a)⁻¹] with p a b c f g aux_sym_5495 aux_sym_5355 mu aux_sym_8069 aux_sym_3 _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_27 (W' := W K' p) P f' (x := h) g
  have sub : Q.support ⊆ P.support := fun s hs => MvPolynomial.mem_support_iff.2 fun z =>
    MvPolynomial.mem_support_iff.1 hs (by rw [aux_sym_1323, z, aux_lem_12473])
  have dg : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) sub
  refine ⟨Q, MvPolynomial.mem_support_iff.2 fun z => c ((aux_sym_1323 γ).symm.trans z), dg.trans_lt a, ?_⟩
  have aux_sym_6829 : ∏ j, e j ∈ W K' p := prod_mem fun j _ => aux_sym_5495 j
  have aux_sym_9827 : ∏ a, h a ^ γ a ∈ W K' p := prod_mem fun a _ => pow_mem (g a) _
  have aux_sym_2954 : aux_sym_4713 (W K' p) (∏ a, h a ^ γ a) = ∏ a, aux_sym_4713 (W K' p) (h a) ^ γ a := by
    rw [prod_eq_lem_56 _ fun a => pow_mem (g a) (γ a)]
    exact Finset.prod_congr rfl fun a _ => aux_eq_lem_10324 (g a) _
  have := aux_sym_9404 (W := W K p) (W' := W K' p) m
  rw [b, aux_eq_lem_8291 (mul_mem (pow_mem mu A) (pow_mem aux_sym_6829 B)) (aux_sym_4457 (mul_mem (pow_mem mu n) aux_sym_8069) aux_sym_3), aux_eq_lem_8291 (pow_mem mu A) (pow_mem aux_sym_6829 B),
    aux_sym_9775 (mul_mem (pow_mem mu n) aux_sym_8069) (mul_mem aux_sym_5355 aux_sym_9827) aux_sym_3, aux_eq_lem_8291 (pow_mem mu n) aux_sym_8069, aux_eq_lem_8291 aux_sym_5355 aux_sym_9827, aux_sym_2954, ← aux_sym_1492, aux_eq_lem_10324 aux_sym_6829 B, prod_eq_lem_56 _ aux_sym_5495] at this
  simp only [aux_eq_lem_10324 mu] at this
  exact this
theorem aux_sym_6939 (aux_sym_7855 : aux_sym_9017.mvpolyAevalProdDef) (aux_sym_3987 : aux_sym_9017.mvpolyAevalProdDef_3) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (rel : aux_sym_9017.auxDef_3761) : aux_sym_9017.submoduleDef_25 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ h_step_54887 ht hD _ _ W hW m hm n s hs hk hg
  have hR : AuxNs15 aux_sym_7787 R := AuxNs15.trans h_step_54887 hD.fg
  haveI := aux_sym_5923 h_step_54887
  haveI := aux_sym_5923 hR
  obtain ⟨M, b, l, N, c, x, X, e, h, θ, ⟨a1, a2, a3⟩, top, aux_sym_517, c0, hθ, hl⟩ := aux_sym_3987 Ω R hD.fg κ y D hD m hm n s hs hk hg
  obtain ⟨a, ha⟩ : ∃ a, a = l + 2 + N := ⟨_, rfl⟩
  refine ⟨M, a, c, x, θ, a1, top, aux_sym_517, by omega, c0, hθ, fun q d d0 K hK => ?_⟩
  choose aux_sym_2679 h_step_17954 h_step_11141 o s0 aux_sym_10903 aux_sym_4919 using a2
  choose P γ A B hγ hP using fun i => hl i (d / X i ^ (m * (c * a + 1) * q)) (div_ne_zero d0 (pow_ne_zero _ (aux_sym_2679 i)))
  obtain ⟨D₀, h₀⟩ := (aux_sym_7649 aux_sym_7787 Ω h_step_54887 τ t ht).1.exists
  obtain ⟨D', h'⟩ := (aux_sym_7649 aux_sym_7787 R hR (τ ⊕ κ) _ (alg_hom_lem_93 ht hD.tb)).1.exists
  have aux_sym_1682 : ∀ i a, D' (.inr i) a = D i a := (rel aux_sym_7787 Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have f1 : (aux_sym_251 Ω (X ^ (l + 2))).FG := aux_lem_12050 _
  have f2 : (span Ω {θ ^ a} * aux_sym_251 Ω s).FG := (fg_span_singleton _).mul (aux_lem_12050 _)
  have le : aux_sym_8188 ≤ atTop := inf_le_left
  unfold aux_sym_5268 aux_sym_9184
  filter_upwards [eventually_all.2 fun i => mvpoly_eventually_lt_lem hW x (X i) (e i) (h i) d (hγ i) (hP i), (aux_sym_6199 W hW aux_sym_7787 Ω).1, (aux_sym_6199 W hW aux_sym_7787 R).1, AuxNs5267.aux_sym_9203.aux_sym_3759.prime_eventually_lem,
    (aux_sym_6815 W hW Ω R).2 τ t D₀ (aux_sym_53 h₀), (aux_sym_6815 W hW R R).2 _ _ D' (aux_sym_53 h'),
    (eventually_gt_atTop (m * (c * a + 1) * (m * q) + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_gt_atTop (m * (c * a + 1) * B i + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_ge_atTop (A i + m * (c * a + 1) * q)).filter_mono le,
    eventually_all.2 fun i => hW.mem R (x i), eventually_all.2 fun i => hW.mem R (s i), eventually_all.2 fun i => hW.mem R (s i)⁻¹,
    eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (e i j), eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (h i j),
    eventually_all.2 fun i => hW.mem R (∏ c, h i c)⁻¹, eventually_all.2 fun i => hW.mem R (Matrix.of fun a c => D a (h i c)).det,
    hW.mem R θ, hW.mem R d, nz hW d0, eventually_all.2 fun i => nz hW (aux_sym_2679 i), eventually_all.2 fun i => nz hW (s0 i),
    aux_sym_3389 hW Ω x (l + 2 + N), aux_sym_8407 hW f1 x N, aux_sym_3389 hW Ω (X ^ (l + 2)) 1, aux_sym_3389 hW Ω s c, aux_sym_8407 hW f2 x a,
    aux_sym_8407 hW (fg_span_singleton (R := Ω) (θ ^ a)) s 1, aux_sym_6691 hW Ω (θ ^ a)]
    with p hI aux_sym_9003 aux_sym_6212 pp aux_sym_5336 aux_sym_5555 aux_sym_7269 h_step_19865 aux_le_lem_5087 aux_sym_4537 ms h_step_30914 aux_sym_5495 aux_sym_442 h_step_49129 matrix_det_eq_of_ring_hom_lem h_step_49861 aux_sym_4757 d1 aux_sym_8729 s1 c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 aux_sym_6317 _ C j J hC hp aux_sym_5952
  obtain ⟨⟨_⟩, _, _⟩ := aux_sym_9003
  obtain ⟨⟨_⟩, -⟩ := aux_sym_6212
  obtain ⟨E₀, f₀, -⟩ := aux_sym_5336
  obtain ⟨E, f, hE⟩ := aux_sym_5555
  haveI : IsScalarTower (aux_sym_5292 (W aux_sym_7787 p)) (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := AuxNs5267.aux_sym_9203.aux_sym_3759.aux_lem_27184 _ c
    rw [← alg_hom_eq_lem_114, ← alg_hom_eq_lem_114, ← alg_hom_eq_lem_114, ← IsScalarTower.algebraMap_apply]
  have aux_sym_3994 : aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) ∘ aux_sym_4713 (W Ω p) ∘ t) (aux_sym_4713 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact alg_hom_eq_lem_114 _
    · rfl
  rw [aux_sym_3994] at f hC
  have hDE : ∀ i, ∀ g ∈ W R p, D i g ∈ W R p ∧ E (.inr i) (aux_sym_4713 (W R p) g) = aux_sym_4713 (W R p) (D i g) := fun i g m => by
    have := hE (.inr i) g m
    rw [aux_sym_1682] at this
    exact this
  have aux_sym_1718 : ∀ i, X i ∈ W R p := fun i => by
    obtain ⟨k, hk⟩ := h_step_17954 i
    rw [← hk]
    exact aux_sym_4537 k
  have rr : ∀ g ∈ range x, aux_sym_4713 (W R p) g ∈ range (aux_sym_4713 (W R p) ∘ x) := fun g ⟨k, hk⟩ => ⟨k, congrArg (aux_sym_4713 (W R p)) hk⟩
  have aux_sym_4936 : aux_sym_4713 (W R p) ∘ (X ^ (l + 2)) = (aux_sym_4713 (W R p) ∘ X) ^ (l + 2) := funext fun i => aux_eq_lem_10324 (aux_sym_1718 i) _
  have h_step_38829 : aux_sym_2528 (W Ω p) (W R p) (aux_sym_251 Ω (X ^ (l + 2))) = aux_sym_251 (aux_sym_5292 (W Ω p)) ((aux_sym_4713 (W R p) ∘ X) ^ (l + 2)) := by
    rw [← aux_sym_4936, ← pow_one (aux_sym_251 Ω (X ^ (l + 2))), aux_sym_10146, pow_one]
  have h_step_5904 : aux_sym_2528 (W Ω p) (W R p) (span Ω {θ ^ a} * aux_sym_251 Ω s) = span (aux_sym_5292 (W Ω p)) {aux_sym_4713 (W R p) θ ^ a} * aux_sym_251 (aux_sym_5292 (W Ω p)) (aux_sym_4713 (W R p) ∘ s) := by
    rw [← pow_one (aux_sym_251 Ω s), aux_sym_6327, pow_one, aux_sym_6317, aux_eq_lem_10324 h_step_49861]
  have aux_sym_4839 : matrixDetProdDef_2 (k := aux_sym_5292 (W Ω p)) (aux_sym_4713 (W R p) ∘ y) (E <| .inr ·) (aux_sym_4713 (W R p) ∘ x) m (aux_sym_4713 (W R p) ∘ s) (aux_sym_4713 (W R p) ∘ X)
      (fun i => aux_sym_4713 (W R p) ∘ e i) (fun i => aux_sym_4713 (W R p) ∘ h i) N := by
    refine ⟨?_, fun i => ⟨aux_sym_8729 i, rr _ (h_step_17954 i), fun j => ?_, o i, s1 i, fun j => ?_, ?_⟩, ?_⟩
    · have := image_mono (f := aux_sym_4713 (W R p)) a1
      rwa [image_insert_eq, aux_eq_lem_8509, ← range_comp, ← range_comp] at this
    · have := rr _ (h_step_11141 i j)
      rw [aux_eq_lem_8291 (aux_sym_1718 i) (aux_sym_5495 i j)] at this
      exact this
    · have := rr _ (aux_sym_10903 i j)
      rw [aux_sym_9775 (mul_mem (aux_sym_1718 i) (ms j)) (ms _) (h_step_30914 _), aux_eq_lem_8291 (aux_sym_1718 i) (ms j)] at this
      exact this
    · exact (congrArg (aux_sym_4713 (W R p)) (aux_sym_4919 i)).trans (matrix_det_lem_6 (D := (D ·)) (D' := (E <| .inr ·)) hDE (aux_sym_5495 i) (aux_sym_442 i) (h_step_49129 i) (matrix_det_eq_of_ring_hom_lem i) m)
    · have := aux_le_lem_2151 (W Ω p) (W R p) a3
      rwa [c1, c2, h_step_38829] at this
  have h_step_23956 : ∀ i, aux_sym_4713 (W R p) θ * (aux_sym_4713 (W R p) ∘ x) i ∈ aux_sym_251 (aux_sym_5292 (W Ω p)) (aux_sym_4713 (W R p) ∘ s) ^ c := fun i => by
    have := aux_sym_9404 (W := W Ω p) (W' := W R p) (hθ i)
    rw [aux_sym_10046, aux_eq_lem_8291 h_step_49861 (aux_sym_4537 i)] at this
    exact this
  have hj : m * q < j := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right (aux_sym_7269.trans_eq hp))
  have hq : m * q ≤ a * j := hj.le.trans (Nat.le_mul_of_pos_left j (by omega))
  have hB : ∀ i, B i ≤ j := fun i => (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right ((h_step_19865 i).trans_eq hp))).le
  beta_reduce
  rw [aux_sym_4544, h_step_5904]
  refine aux_lem_29006 (aux_sym_7855 p (aux_sym_5292 (W aux_sym_7787 p)) (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M n b l N _ _ _ _ _ (aux_sym_4713 _ θ) (aux_sym_4713 _ d) m c a q j J
    aux_sym_4839 h_step_23956 d1 hm ha hp aux_sym_5952 hq fun i => ?_) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  · obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := hI i
    exact ⟨Q, γ i, A i, B i, aux_sym_1323, aux_sym_1492, hB i, aux_le_lem_5087 i, aux_sym_4257⟩
  · rw [← aux_eq_lem_10324 h_step_49861, ← aux_eq_lem_8291 (pow_mem h_step_49861 _) aux_sym_4757]
    exact aux_sym_9404 hK
end aux_sym_9017.IntermediateFieldMvpolyNs23
