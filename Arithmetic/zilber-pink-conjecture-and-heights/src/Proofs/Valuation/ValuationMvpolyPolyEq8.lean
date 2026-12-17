import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Matrix.MatrixSubmoduleSubgroupEq7
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq31
set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.aux_sym_7188
open aux_sym_6671 Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 AuxNs924
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open aux_sym_6671.aux_sym_3000.aux_sym_3159 hiding aux_lem_13102 aux_lem_27277 of_prime_lem_42 aux_lem_25320 aux_lem_18178 aux_lem_3875 mem_of_complex_lem_72 aux_eq_lem_12777 aux_mem_lem_733 mem_of_prime_lem_49
open AuxNs6498 (aux_sym_360 aux_sym_10430 finrankDef_2 aux_sym_3395 aux_decl_38 aux_sym_79 auxDef_501 auxDef_8790)
open Filter Topology

theorem aux_decl_33 {n : ℕ} {W : Set (Fin n → ℂ)} (h : Submodule.span ℂ W = ⊤) : ∃ E E' : Matrix (Fin n) (Fin n) ℂ, (∀ i, E i ∈ W) ∧ E' * E = 1 := by
  obtain ⟨s, a, b, c⟩ := exists_linearIndependent ℂ W
  let B := Module.Basis.mk c (by rw [Subtype.range_coe, b, h])
  let B' := B.reindex (B.indexEquiv (Pi.basisFun ℂ _))
  refine ⟨.of B', .of fun i => B'.repr (Pi.single i 1), fun i => a ?_, Matrix.ext fun i j => ?_⟩
  · change B' i ∈ s
    simp [B', B]
  · simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (B'.sum_repr (Pi.single i 1)) j
theorem aux_sym_4440 {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.C (σ := Empty) (x i)) P = .C (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
variable {F : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_8744 : AuxStruct114 F) {R M r : ℕ} {D : AuxStruct54} {T T' : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {m' : T'.aux_sym_6412} {x : T.X} {y : T'.X} {f : T.R}
include aux_sym_8744
theorem aux_lem_15724 (z : aux_sym_67 m R) (h : aux_sym_2741 m R x) (k : aux_sym_5458 m R f) : aux_sym_1701 (F R) (T.ev x f) := by
  obtain ⟨P, p, rfl⟩ := k
  have := (of_mvpoly_card_lem_2 (σ := Empty) (by simp) z.2.1 (K.P.aux_sym_105 z.1) (fun i => mvpoly_lem_295 (x := (⟨_, aux_mem_lem_1340 (h.aux_decl_274 i)⟩ : aux_sym_4014))
    (K.P.aux_sym_7484 (algebraMap aux_sym_4014 ℂ) (h.aux_decl_274 i))) p).2 0
  rw [aux_sym_4440, MvPolynomial.coeff_zero_C] at this
  have e := K.P.aux_sym_2284 (algebraMap aux_sym_4014 ℂ) this
  rw [← MvPolynomial.aeval_algebraMap_apply ℂ] at e
  rw [MvPolynomial.comp_aeval_apply]
  exact aux_sym_8505 e ((aux_le_lem_5047 z.1).trans aux_sym_8744.aux_sym_7235)
theorem aux_lem_12603 (z : aux_sym_67 m R) (h : aux_sym_2741 m R x) (k : AuxNs367 m R f) : aux_sym_1701 (F (F R)) (T.ev x f) := by
  obtain ⟨Q, a, b, c, e⟩ := k
  have B : aux_sym_6058 (F R) := z.1.trans (aux_sym_8744.aux_sym_3 R)
  refine aux_sym_8505 (aux_sym_1293 (p := Q.map (T.ev x : T.R →+* ℂ)) (K.P.aux_sym_105 B) (a.map _).ne_zero (Polynomial.natDegree_map_le.trans (b.trans (aux_sym_8744.aux_sym_3 R)))
    (fun i => ?_) ?_) ((aux_le_lem_5047 B).trans aux_sym_8744.aux_sym_7235)
  · rw [Polynomial.coeff_map]; exact aux_lem_15724 aux_sym_8744 z h (c i)
  · exact (Polynomial.eval_map_apply (T.ev x : T.R →+* ℂ) f).trans (by rw [e, map_zero])
theorem aux_lem_32291 {s : ℂ} {b : ℕ} (h : aux_sym_1701 R (s ^ b)) (aux_sym_3389 : 0 < b) (l : b ≤ R) (B : 65536 ≤ R) : aux_sym_1701 (F R) s := by
  obtain ⟨P, a, d, c, e⟩ := h
  refine ⟨Polynomial.expand ℤ b P, (Polynomial.expand_ne_zero aux_sym_3389).2 a, (Polynomial.natDegree_expand ..).trans_le (aux_sym_8744.mul R), fun i => ?_,
    (Polynomial.expand_aeval ..).trans e⟩
  rw [Polynomial.coeff_expand aux_sym_3389]
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 (aux_sym_8744.aux_sym_3 R))
  · simp
theorem of_complex_lem_216 (L : aux_sym_8736 T T') (z : aux_sym_67 m' R) (ry : aux_sym_2741 m' R y) (aux_sym_10513 : aux_sym_2741 m R x) (aux_sym_2767 : aux_sym_899 m' R m L) (lb : L.b ≤ R)
    (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), aux_sym_2741 m' (F (F (F (F (F R))))) (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨s, t, a, -, e, k⟩ := aux_sym_363 L ry.aux_sym_138 aux_sym_10513.aux_sym_138 h
  have := aux_sym_8744.aux_sym_78 z.1
  obtain ⟨i, n⟩ := aux_sym_1398 m x
  have q : T.ev x (m.z i) = s ^ (L.b * 1) * T'.ev y (L.lam a (m.z i)) := by
    rw [k, ← aux_eq_lem_8344 L e]; exact (L.ev.2 a 1 _ (m.aux_sym_7014 i)).1 s y
  have u := aux_sym_8744.aux_lem_30478 ((aux_sym_10513.aux_decl_274 i).up (R' := F (F R))) (aux_lem_12603 aux_sym_8744 z ry (aux_sym_2767.2 a i))
  rw [q, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (q ▸ n)), mul_one] at u
  exact ⟨s, t, a, .aux_decl_157 fun j => aux_sym_4673 s y j ▸ aux_sym_8744.aux_lem_31527 (aux_lem_32291 aux_sym_8744 u L.ev.1 (by omega) (by omega)) (ry.aux_decl_274 j).up, e, k⟩
theorem aux_eq_lem_1577 (z : aux_sym_7035 m R) (h : aux_sym_2741 m R x) {c I} (n : T.ev x (aux_sym_260 m c I) ≠ 0) : Ab (F R) fun _ V => V.valuation (T.ev x (aux_sym_260 m c I)) = 1 := by
  simp only [aux_sym_260, map_mul, mul_ne_zero_iff] at n ⊢
  intro p hp t V v
  have l := (aux_sym_8744.aux_sym_3 R).trans_lt t
  rw [aux_eq_lem_7309 (h.aux_decl_274 _) n.2.1 p hp l V v, aux_eq_lem_7309 (aux_lem_15724 aux_sym_8744 z.1 h (z.2 I)) n.2.2 p hp t V v, mul_one, mul_one]
  simp only [aux_sym_6412.aux_sym_176, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [aux_eq_lem_7309 (h.aux_decl_274 i) ((m.aux_lem_6059 (T.ev x : T.R →+* ℂ)).1 n.1 i q) p hp l V v, one_pow]
theorem aux_lem_27229 (aux_sym_5387 : coprimeDef_26 F S) (al : auxDef_8567 F S) (z : Z S r o (S.C D) M m) (hr : r.Prime) :
    AuxStruct50 (F r) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, aux_sym_10430 D D (r ^ j) (o.mat η)) → aux_sym_7328 m v.V Δ := by
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_lem_27277 (aux_sym_5387 _ _ _ _ o m r z)) (aux_mem_lem_733 aux_sym_8744 r D.n hr.pos z.aux_sym_6542.2.2.2.2 le_rfl z.sd.1))
    (aux_lem_27277 (aux_lem_22582 al rfl z.sd))) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)

theorem aux_lem_1009 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (aux_sym_6407 : N.auxDef_13518) (lv : aux_sym_6671.F.aux_sym_3085) (tm : aux_sym_3000.aux_sym_7922.auxDef_3080) (aux_sym_7513 : aux_sym_3000.idealRingHomDef_3) (u0 : AuxNs64.aux_sym_7338) (sub : AuxNs64.auxDef_6731) (inj : AuxNs64.auxDef_3965)
    (aux_sym_5084 : aux_sym_3000.auxDef_5237) (aux_sym_8217 : aux_sym_3000.subgroupDef_21) (h_step_18006 : aux_sym_3000.auxDef_11408) (aux_sym_10823 : aux_sym_3000.comapDef_17) (aux_sym_1168 : aux_sym_3000.aux_sym_10087) (aux_sym_2311 : aux_sym_3000.coprimeDef_10) (ext : aux_sym_3000.auxDef_10730) (aux_sym_9439 : AuxNs3205 F S) (aux_sym_3437 : auxDef_5076 F)
    (aux_sym_676 : auxDef_1136 F) (cp : auxDef_2600 F S) (aux_sym_9828 : auxDef_11408 F) (aux_sym_5037 : AuxNs5946 F S) (aux_sym_2103 : complexDef_243 F S) (aux_sym_5283 : auxDef_4967 F) (aux_sym_6455 : auxDef_3633 F S) (aux_sym_5387 : coprimeDef_26 F S)
    (al : auxDef_8567 F S) (aux_sym_8814 : auxDef_11301 F) (aux_sym_5807 : AuxNs4880) : auxDef_3265 (aux_sym_8270 F) S := by
  intro D c 𝔱 M T o m R aux_sym_8675 aux_sym_5578
  classical
  have := aux_sym_8744.aux_sym_78 aux_sym_8675.1.1
  obtain ⟨M0, -, is, -⟩ := aux_sym_5578.aux_sym_6542
  refine of_prime_lem_42 (aux_lem_25320 (b := aux_sym_8270 F R) (P := fun (U : {U // finrankDef_2 c 𝔱 U}) r _ => submoduleComplexCoeffDef r (aux_sym_8270 F r) (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_)
    fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, h_step_7904, φ, z, l, b₁, h_step_47868, sz⟩ := aux_sym_5283 D c 𝔱 R aux_sym_8675 U rk
  obtain ⟨T₁, o₁, m₁, z₁⟩ := aux_sym_9439.aux_sym_8248 rfl b₁.1 aux_sym_862
  have h_step_39053 := z₁.is
  obtain ⟨ρ, h_step_43338⟩ := aux_sym_676 _ _ _ l.one.1 b₁
  obtain ⟨T', m', e, L, -, ms, aux_sym_2767, lb, lp, aux_sym_5811⟩ := aux_sym_6455 _ _ _ _ o m (F (F R)) aux_sym_5578.up _ _ _ _ o₁ m₁ _ z z₁ (aux_lem_33514 h_step_47868) (aux_lem_25768 sz) l.aux_sym_4565.1
  refine of_prime_lem_48 (aux_sym_5037 _ _ ρ _ _ _ o₁ m₁ _ h_step_43338 z₁) fun r _ hr aux_sym_1028 den x aux_sym_3843 aux_sym_10513 I => ?_
  have := aux_sym_8744.aux_sym_78 (show aux_sym_6058 r from show 65536 ≤ r by omega)
  have c1 : c = aux_sym_4062 (φ.map Int.cast) *ᵥ D₁.y₀ + z := aux_sym_6928 (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, aux_sym_10818, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), aux_sym_2741 m' (F (F (F (F (F r))))) y ∧ o₁.pr (e.x y) = D₁.y₀ ∧
      t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (aux_sym_2103 _ _ _ _ o₁ m₁ _ z₁).1 _ (aux_sym_1168 _ _ _ l.one.1.1).1 z₁.sd.2.2
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := of_complex_lem_216 aux_sym_8744 L (y := y) ms.1.up (.aux_decl_157 fun i => by rw [e.aux_sym_5355.1, (e.act y).2.2]; exact (r1.aux_decl_274 _).up) aux_sym_10513 aux_sym_2767.up
      (by omega) fun t => (o.im.2 _ _).1 (by rw [lp, (e.act y).1, eq_of_complex_lem_887, p1, aux_sym_3843, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, eq_of_complex_lem_887, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := exists_of_complex_lem_35 (aux_lem_23606 (aux_sym_3437 T' m' _ ms)) (aux_lem_23606 ry.aux_sym_283)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  obtain ⟨u, u1, aux_sym_8753⟩ := c₀.2.1
  replace aux_sym_8753 : T'.ev y (aux_sym_260 m' u I₁) ≠ 0 := fun t => by simp [t] at aux_sym_8753
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ b
    exact (aux_sym_8814 T' m' _ ms.1.up y I₁ τ₁ _ k ry (right_ne_zero_of_mul (map_mul (T'.ev y) _ _ ▸ aux_sym_8753)) c₀.2.2 (aux_sym_2767.2 a _).up).up
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c aux_sym_8675.2.1.1.1).1.trans aux_sym_3843.symm)
    obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_sym_197 L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, aux_sym_6643, k, rfl⟩)
    · exact aux_sym_3055
    obtain ⟨w₁, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := complex_deriv_eq_lem ch aux_sym_1524 aux_sym_6407 l a aux_sym_6643 k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans aux_sym_10818.symm)
    refine aux_sym_2416 (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, aux_sym_3389, h']))
      (congrArg _ aux_sym_6643) (fun j f d => ?_) (fun i => complex_deriv_of_dist_lem_3 (aux_lem_19572 M0 is i) a.2.1 (aux_lem_11520 a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (aux_sym_6691 _ (aux_sym_5811 j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, eq_of_complex_lem_887, e.x.apply_symm_apply, (o₁.sc _ (aux_sym_8407 s u).1).1, (o.sc _ (a.2.1 s u)).1, aux_sym_6928, (aux_sym_8407 s u).2])
  obtain ⟨A, aux_sym_966, aux_sym_5055, dA⟩ := aux_sym_5807 T' m' _ (Finset.univ.image fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2))
    (Finset.forall_mem_image.2 fun q _ => aux_sym_2767.2 q.1 q.2)
  obtain ⟨Δ₁, -, g₁, -⟩ := (aux_sym_2311 _ _ _ _ o₁ m₁ three_pos dvd_rfl h_step_39053).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (by omega) M0
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_lem_18178 (aux_lem_32775 (b := aux_sym_8270 F r) (aux_lem_27277 (aux_sym_2103 _ _ _ _ o m _ aux_sym_5578).2)) (aux_lem_18178 (aux_lem_32775 (b := aux_sym_8270 F r)
    (aux_lem_13102 (aux_sym_3437 T₁ m₁ _ z₁.aux_decl_170))) (aux_lem_32775 (b := aux_sym_8270 F r) (aux_lem_13102 (aux_sym_3437 T' m' _ ms))))) (aux_lem_18178 (aux_lem_32775 (b := aux_sym_8270 F r) (aux_lem_13102 (aux_sym_9828 T' m' r ms.1.up T m L
    aux_sym_5578.aux_decl_170.1.up aux_sym_2767.up))) (aux_lem_18178 (aux_lem_32775 (b := aux_sym_8270 F r) (aux_lem_13102 (cp _ _ ρ _ _ _ o₁ m₁ _ h_step_43338 z₁))) (aux_lem_32775 (b := aux_sym_8270 F r) (aux_lem_13102 aux_sym_10513.aux_sym_283)))))
    (aux_lem_18178 (aux_lem_18178 (aux_lem_32775 (b := aux_sym_8270 F r) (aux_lem_13102 ry.aux_sym_283)) (aux_lem_18178 (aux_lem_32775 (b := aux_sym_8270 F r) (aux_lem_13102 (aux_eq_lem_1577 aux_sym_8744 ms.up ry aux_sym_8753)))
      (aux_lem_32775 (b := aux_sym_8270 F r) (aux_lt_lem_747 (F (F (F R))))))) (aux_lem_18178 (aux_lem_32775 (b := aux_sym_8270 F r) (aux_lem_27229 aux_sym_8744 aux_sym_5387 al aux_sym_5578.up hr))
      (aux_lem_18178 (aux_lem_32775 (b := aux_sym_8270 F r) (aux_lem_27229 aux_sym_8744 aux_sym_5387 al z₁.up hr)) (aux_lem_32775 (b := aux_sym_8270 F r) den)))))
    (fun p v hp ⟨⟨⟨⟨G, aux_sym_1028, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, aux_sym_703⟩, ⟨aux_sym_3715, aux_sym_10939, n⟩, K, K₁, den⟩ => ?_) (by simp only [max_self, le_refl])
  have aux_sym_6690 : ∀ a i y I τ, auxDef_1495 m' v.V y I τ → aux_sym_4592 v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (aux_sym_7513 T' m' _ p G' A aux_sym_966.1 aux_sym_966.2.1 (tm T' m' _ p G' A ⟨aux_sym_966.1, aux_sym_966.2.1, aux_sym_966.2.2⟩ fun d => n.not_ge
      (hp.dvd_factorial.1 (hp.dvd_of_dvd_pow (d.trans dA))))).1 y I τ c _
      (m'.aux_sym_7997.2 ⟨aux_sym_5055 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), (m'.aux_sym_7997.1 (b a _ (m.aux_le_lem_1756 bot_le (m.aux_mem_lem_1810 _ i)))).2⟩)
  obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_10823 _ _ m₁ m' e _ p G₁ G'
  have aux_sym_4565 : ∀ y' ∈ D.aux_sym_179 U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.aux_sym_3628 v.V y ∧ t.1 = L.s a y ∧ m.aux_sym_3628 v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := aux_sym_1588 (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [eq_of_complex_lem_887, lp, (e.act _).1, eq_of_complex_lem_887, e.x.apply_symm_apply, (o₁.sc _ k').1, aux_sym_6928]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f aux_sym_8407 f' aux_sym_6691 d d' h aux_sym_7754 => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := aux_sym_4565 y' k
    exact (aux_sym_1028 _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : auxDef_1495 m' v.V y I₁ τ₁ := ⟨aux_sym_3715, ⟨u, u1, aux_sym_10939⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.aux_sym_235 j f → (∀ y I τ, auxDef_1495 m v.V y I τ → aux_sym_4592 v.V (τ f)) → (∀ a, auxDef_2385 m' v.V (L.lam a f)) →
      (∀ y, m.aux_sym_3628 v.V y → o.pr y ∈ D.aux_sym_179 U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, auxDef_1495 m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f aux_sym_8407 d h aux_sym_1545 =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := aux_sym_4565 _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [aux_eq_lem_9302 d (aux_lem_21797 h3 P), ← aux_eq_lem_8344 L h2]
      exact (aux_sym_8217 T' m' _ p G').1 _ (b a f aux_sym_8407) (aux_sym_1545 a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := aux_sym_5084 T' m' _ p G' y I₁ τ₁ c₁
      rw [← (h_step_18006 T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (aux_lem_24426 L sub inj G q aux_sym_6690 d h a c₁)).2.1 (aux_sym_1545 a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (aux_sym_209 L sub inj G b q aux_sym_6690 aux_sym_8217 G' (Δ' := aux_sym_1951 o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) aux_sym_703
    ((aux_sym_2616 Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => aux_sym_2097 lv h_step_39053 g₁ ((e.aux_sym_5355.2.1 a).1 k)) aux_sym_3715 ((aux_sym_2616 Δ₁).2 y (den Δ₁ _ g₁ aux_sym_10818 ((f1 y).1 aux_sym_3715)))
    (f2 cp) ry.aux_sym_138 (aux_sym_204 (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    aux_sym_8407 aux_sym_6691 d d' h aux_sym_7754).elim (fun n => ⟨f, .inl rfl, fn j f aux_sym_8407 d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' aux_sym_6691 d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, eq_of_complex_lem_887, (e.act _).2.1, o.eqv, o₁.eqv, aux_sym_3843, aux_sym_10818, c1]
    show aux_sym_4062 _ *ᵥ _ = _ *ᵥ aux_sym_4062 (μ η') *ᵥ _ + _
    rw [mulVec_add, aux_eq_lem_15992 l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← aux_sym_6671.L.aux_eq_lem_15563, ← aux_sym_6671.L.aux_eq_lem_15563, w]

theorem aux_lem_14941 (h_step_25191 : AuxNs64.auxDef_9884) (h_step_29612 : AuxNs64.auxDef_3965) (h_step_51194 : aux_sym_3000.coeffDef_22) (h_step_18731 : aux_sym_3000.aux_sym_10087) (h_step_48327 : aux_sym_3000.coprimeDef_10) (h_step_28579 : aux_sym_3000.submoduleComplexIUnionDef) (aux_sym_2103 : complexDef_243 F S) (aux_sym_5387 : coprimeDef_26 F S)
    (al : auxDef_8567 F S) (aux_sym_6972 : auxDef_3265 F S) : auxDef_3736 (aux_sym_8270 F) S := by
  intro D c 𝔱 M T o m R aux_sym_8675 aux_sym_5578
  have := aux_sym_8744.aux_sym_78 aux_sym_8675.1.1
  have := aux_sym_5578.aux_decl_170.1.2.2.2.1
  obtain ⟨hM, h3, hIs, -⟩ := aux_sym_5578.aux_sym_6542
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (h_step_25191 T).1
  have h_step_35176 := (h_step_18731 D c 𝔱 aux_sym_8675.2.1).1
  obtain ⟨x₀, h_step_38206, hx₀⟩ := (aux_sym_2103 _ _ _ _ o m _ aux_sym_5578).1 c h_step_35176 aux_sym_8675.2.2.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c := (o.im.2 _ _).1 ((o.sc c h_step_35176.1).1.trans h_step_38206.symm)
  refine of_prime_lem_48 (aux_sym_6972 D c 𝔱 M T o m R aux_sym_8675 aux_sym_5578) fun r _ hr aux_sym_1028 hLr => ?_
  have := aux_sym_8744.aux_sym_78 (show aux_sym_6058 r from show 65536 ≤ r by omega)
  choose W _ h_step_29748 h_step_2235 h_step_36611 using fun q : auxDef_6672 c 𝔱 × aux_sym_6119 m => hLr q.1.1 q.1.2 x₀ h_step_38206 hx₀.up q.2
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (aux_lem_25320 h_step_36611) (aux_lem_27229 aux_sym_8744 aux_sym_5387 al aux_sym_5578.up hr)) (aux_lem_18178 (aux_lem_18178 (aux_lem_27277 (aux_sym_2103 _ _ _ _ o m _ aux_sym_5578).2) (aux_lem_13102 hx₀.aux_sym_283))
    (aux_lt_lem_747 (F (F r))))) fun p v hp ⟨⟨h1, h_step_54981⟩, ⟨⟨h_step_43943, _⟩, h5⟩, aux_sym_10106⟩ Δ x hΔ hxc h_step_22603 => ?_
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (h_step_38206.trans hxc.symm)
  have aux_sym_10045 : v.V.valuation s.1 = 1 := eq_of_complex_lem_1100 m v.V x₀ s h5 (hs ▸ h_step_22603)
  rw [hs]
  refine of_subgroup_complex_lem_17 m v.V Δ x₀ s aux_sym_10045 ?_
  obtain ⟨I, τ, h_step_50651⟩ := (h_step_29612 T m v.V p h_step_43943 x₀).1 h5
  apply h_step_51194 T m v.V p h_step_43943 Δ x₀ I τ (h_step_54981 Δ fun η k => ((hΔ η).1 k).1) h_step_50651
  intro j f hfB h_step_9062 hfI h_step_6581 b
  obtain ⟨c', hc', h_step_15449⟩ := h_step_50651.2.1
  have h_step_10306 : T.ev x₀ (aux_sym_260 m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_step_15449; exact zero_ne_one h_step_15449
  have aux_sym_8036 : T.ev (o.sec c) (aux_sym_260 m c' I) ≠ 0 :=
    ne_zero_of_complex_lem_59 (aux_lem_25626 hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact h_step_10306)
  have aux_sym_2720 := h_step_28579 D (S.C D) M T o m hM h3 hIs c 𝔱 aux_sym_8675.2.1 c' hc' I aux_sym_8036
  have h_step_33386 : Submodule.span ℂ (⋃ u : auxDef_6672 c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← aux_sym_2720, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : auxDef_6672 c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (h_step_2235 (⟨U, hU⟩, I) hξ)
  obtain ⟨g, E, hg, hE⟩ := aux_decl_33 h_step_33386
  refine lt_of_complex_sum_lem v.V _ (E b) g (fun i => aux_mem_lem_463 (aux_sym_8744.aux_lem_18589 (fun i j => (Set.mem_iUnion.1 (hg i)).elim fun u k => h_step_29748 (u, I) _ k j) hE
    (by rw [Fintype.card_fin]; omega) (by omega) b i) p hp aux_sym_10106 _ v.lt) (fun e => coeff (.single e 1) (τ f)) ?_ b (funext fun j => by
      simpa [mul_apply, one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hE b) j)
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨h_step_54303, Δ', -, h_step_49070⟩ := (h_step_48327 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have h_step_17180 : AuxNs6466 v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have aux_sym_600 : η ∈ Δ := (hΔ η).2 ((h_step_49070 η).1 hη).1
    have := h_step_6581 η aux_sym_600 t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨aux_sym_6713, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j h_step_49070 f hfB f hfB h_step_9062 h_step_9062
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) h_step_17180
  have h_step_2685 : aux_sym_6713 = f := by simpa using hg0
  subst h_step_2685
  exact hW τ h_step_50651 (g i) hu


end aux_sym_4729.M.aux_sym_7188
