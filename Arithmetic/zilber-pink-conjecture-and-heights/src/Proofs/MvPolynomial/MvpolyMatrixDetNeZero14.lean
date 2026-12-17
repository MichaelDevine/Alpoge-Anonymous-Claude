import Proofs.General.AuxDefs62
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero9
import Proofs.MvPolynomial.MvpolyMatrixRingHomExists3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2056
open Matrix Complex aux_sym_2281.B aux_sym_6671.AuxStruct23 Filter Topology Metric
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_6119 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 den aux_sym_9136 aux_sym_5344 aux_sym_472 aux_sym_5591)
open aux_sym_9078.aux_sym_918 (aux_sym_3555 aux_sym_4059 aux_sym_7137 aux_eq_lem_14113)
theorem aux_sym_7131 (a2 : aux_sym_9078.aux_sym_10) (st : aux_sym_9078.mvpolySubgroupComplexDef_13) (lc : aux_sym_9078.aux_sym_672) (aux_sym_4350 : aux_sym_9078.aux_sym_5475.aux_sym_2033) (aux_sym_9701 : aux_sym_9078.aux_sym_5475.complexDef_634) (aux_sym_4243 : aux_sym_2281.auxDef_12162) (fr : auxDef_9268) (lv : F.aux_sym_3085) {g N D ρ π 𝒯}
    (s : linearMapSumDef_7 D ρ π) (aux_sym_9946 : 3 ∣ N) (aux_sym_9989 : aux_sym_9078.AuxNs5727 g N 𝒯) : ∃ (Λ : _) (k r : ℕ) (H : _ → ℂ) (t : _ → aux_sym_3628 g), (∀ τ ∈ aux_sym_5808 g, t (π τ) = τ) ∧
      (∀ y ∈ D.X, H y ≠ 0) ∧ MvpolySubgroupComplexStruct4 D N Λ k fun y (I : Fin r → aux_sym_6119 g N) => H y * ∏ l, aux_sym_9136 N (t y) (I l) := by
  classical
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  have l1 := aux_sym_9078.aux_lem_18853
  have aux_sym_1247 := aux_sym_9078.aux_lem_15994
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 aux_sym_9989
  obtain ⟨e, e0, -, aux_sym_7098⟩ := st g N 𝒯 aux_sym_9989
  replace lc := lc g N 𝒯 aux_sym_9989
  obtain ⟨aux_sym_3759, -, _, c', _, -, -, -, -, -, B⟩ := aux_sym_9989
  obtain ⟨t, ht⟩ : ∃ t : aux_sym_3583 D.n ℝ → aux_sym_3628 g, ∀ τ ∈ aux_sym_5808 g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : aux_sym_3583 D.n ℝ → Prop}, (∀ τ ∈ aux_sym_5808 g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, q0, h2⟩ := h.wt ht fr aux_sym_4243
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : aux_sym_5458 g →* aux_sym_5527 D.n, (∀ β, auxDef_4889 D.L D.y₀ (Φ β)) ∧ ∀ β, aux_sym_6157 b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.aux_sym_5902 aux_sym_1247
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).aux_lem_361 h.inj (aux_eq_lem_14113 _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (aux_sym_472 g N).map Φ ≤ D.aux_sym_5807 N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, aux_iff_lem_342.2 (((f2 β).aux_sym_27 N).aux_lem_361 (w' := aux_sym_3555 N β⁻¹.1) (h.aux_sym_3339 aux_sym_3759)
      (by rw [← map_mul, aux_eq_lem_14113, map_one]) fun x => ?_)⟩
    rcases B.aux_sym_6874 β u with a | a <;> rw [aux_sym_4059.1 (aux_sym_7137 (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => aux_sym_9136 N (t y) i) ∈ AuxStruct23.aux_sym_5355 D := fun i => h.aux_sym_5355 ht fr aux_sym_4243 (f := fun τ => aux_sym_9136 N τ i) (B.aux_sym_5811 i)
    (AuxNs383.AuxNs1725.norm_lem_25 aux_sym_4350 aux_sym_9701 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ aux_sym_5808 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(aux_sym_472 g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, aux_sym_3759, aux_sym_9946, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prod_lem_85 fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · refine (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (aux_sym_472 g N))).index_ne_zero ?_
    rw [Subgroup.index_comap]
    refine Subgroup.relIndex_eq_zero_of_le_right (fun γ u => ?_) z
    obtain ⟨β, a⟩ := h.aux_sym_2719 aux_sym_1247 l1 (aux_decl_416 lv u)
    exact ⟨β, Units.ext ((f2 β).aux_lem_361 h.inj (aux_eq_lem_14113 _) a)⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    obtain ⟨c, c1, -⟩ := aux_sym_4537 (n0 τ m)
    have w := (aux_sym_7098 1 _ (MvPolynomial.isHomogeneous_X ℂ c)).inv β u τ m
    simp only [MvPolynomial.eval_X, a, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at w
    beta_reduce
    rw [← h.aux_sym_47 aux_sym_1247 (f2 β) m, ht τ m, ht _ (aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_1247 β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, mul_right_cancel₀ (pow_ne_zero _ c1) w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := aux_sym_4537 (n0 τ m)
    have a' : ∀ i, aux_sym_9136 N τ' i * (H (π τ') ^ (p * e) * aux_sym_9136 N τ' c ^ r) = aux_sym_9136 N τ i * (z * (H (π τ) ^ (p * e) * aux_sym_9136 N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, aux_sym_3836, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have aux_sym_6713 := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (aux_sym_187 aux_sym_6713 (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 aux_sym_6713))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.aux_sym_47 aux_sym_1247 (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := aux_sym_4537 (n0 _ o.2)
    exact im y a (deriv_of_complex_eventually_lem_4 B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      complex_deriv_lem_22 a (h.aux_sym_6188 ht fr aux_sym_4243 i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (aux_sym_10745 (f := fun r => aux_sym_9136 N (t (y r))) (fun x => H (y x) ^ (p * e) * aux_sym_9136 N (t (y x)) c ^ r) (fun i => complex_deriv_lem_22 a (nm i).1)
        (((complex_deriv_lem_22 a h1.1).pow _).mul ((complex_deriv_lem_22 a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [aux_sym_3836] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.aux_sym_4076 τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → aux_sym_6119 g N => H y ^ (p * e) * ∏ l, aux_sym_9136 N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * aux_sym_9078.aux_sym_4076 N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, aux_sym_9078.aux_sym_4076]
    obtain ⟨l, hl⟩ := (aux_sym_74 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.aux_sym_9417)
    have pc : ContinuousOn π (aux_sym_5808 g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (aux_sym_822 x)
        rw [h.aux_sym_822 x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (aux_sym_5336 v), aux_sym_5555.image_of_continuousOn (pc.mono aux_sym_5336), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := aux_sym_3657 S u x v (aux_sym_638 r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := aux_sym_4537 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → aux_sym_6119 g N => H (π x) ^ (p * e) * ∏ l, aux_sym_9136 N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (aux_sym_9136 N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (aux_sym_9078.aux_sym_4076 N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖aux_sym_9136 N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.aux_sym_47 aux_sym_1247 (f2 β) (aux_sym_5336 v')⟩
end aux_sym_6671.aux_sym_2902.AuxNs2056
namespace AuxNs1671.AuxNs693
open aux_sym_6671 MvPolynomial Finset
theorem aux_sym_4595 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, mul_sum]
  exact sum_congr rfl fun m u => by
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← h (mem_support_iff.1 u), mul_left_comm, Finsupp.weight_apply]; simp [Finsupp.sum]
theorem aux_lem_8 {κ : Type} {n d : ℕ} {f : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (f i).IsHomogeneous d) : (∏ i, f i).IsHomogeneous (n * d) := by
  simpa using IsHomogeneous.prod univ f (fun _ => d) fun i _ => h i
theorem aux_lem_24482 (a : AuxStruct182) (x : AuxStruct44) (wp : aux_sym_2902.complexProdDef_12) (wz : aux_sym_2902.complexDef_113) (st : aux_sym_9078.mvpolySubgroupComplexDef_13) (aux_sym_4350 : aux_sym_9078.aux_sym_5475.aux_sym_2033) (aux_sym_9701 : aux_sym_9078.aux_sym_5475.complexDef_634) (aux_sym_4243 : aux_sym_2281.auxDef_12162) :
    auxDef_7684 := fun g => (a.b.fld_134 g).imp fun _ h => ⟨h.1, fun M m0 l r 𝔲 𝒟 aux_sym_9946 B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := h.2 M m0 l
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := aux_sym_2902.AuxNs2056.aux_sym_7131 a.G.f.fld_1605 st a.G.f.fld_2362 aux_sym_4350 aux_sym_9701 aux_sym_4243 x.aux_sym_4794 x.lv B.aux_sym_10830 aux_sym_9946 G.aux_sym_5190
  obtain ⟨k', w'⟩ := aux_sym_2902.AuxNs2664.aux_exists_lem_339 x.loc b m0 aux_sym_9946
  obtain ⟨_, w⟩ := wp _ _ _ _ B.aux_sym_10405 _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 aux_sym_9946).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [aux_sym_47]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (aux_sym_2832.aux_sym_358 q.1) ∈ B.aux_sym_9779.X := fun q u => B.aux_sym_10830.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.aux_decl_311 q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.aux_sym_10405.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, aux_sym_6713, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [aux_sym_2832.sumDef_207, aux_sym_2832.aux_sym_317])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have aux_sym_5336 : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = aux_sym_9078.aux_sym_9136 M (aux_sym_2832.aux_sym_358 q.1) c * γ.prod fun k e => aux_sym_2832.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have aux_sym_5555 : ∀ q ∈ B.X r, (H (B.π (aux_sym_2832.aux_sym_358 q.1)) ^ k') ^ d * eval (AuxNs6218.aux_sym_2838 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => aux_sym_2832.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (aux_sym_2902.aux_sym_2838 B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, aux_sym_9078.aux_sym_9136 M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.aux_decl_311 q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← aux_sym_4595 hP, ← aux_sym_4595 hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [AuxNs6218.aux_sym_2838, aux_sym_2902.aux_sym_2838, AuxNs6218.aux_decl_311, aux_sym_2902.aux_sym_297, prod_mul_distrib, aux_sym_5336 q u, show (t fun i => B.π (aux_sym_2832.aux_sym_358 q.1) i) = aux_sym_2832.aux_sym_358 q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at aux_sym_5555
  have q0 : eval (AuxNs6218.aux_sym_2838 𝒟.θ θ p) Q = 0 := v (fun q => eval (AuxNs6218.aux_sym_2838 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (aux_lem_8 fun _ => aux_lem_8 fun _ =>
    aux_lem_8 fun _ => isHomogeneous_X _ _).mul (aux_lem_8 fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((aux_sym_5555 q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((aux_sym_5555 p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (aux_sym_6713 k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))⟩
theorem aux_sym_6127 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (st : aux_sym_9078.mvpolySubgroupComplexDef_13) (aux_sym_4350 : aux_sym_9078.aux_sym_5475.aux_sym_2033) (aux_sym_9701 : aux_sym_9078.aux_sym_5475.complexDef_634) (aux_sym_4243 : aux_sym_2281.auxDef_12162) : auxDef_7684 :=
  aux_lem_24482 a x y.wp y.wz st aux_sym_4350 aux_sym_9701 aux_sym_4243
end AuxNs1671.AuxNs693
