import Proofs.IntermediateField.IntermediateFieldMatrixRingHom4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_2152
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 aux_sym_3395 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 aux_sym_6058 auxDef_8790)
open aux_sym_2902 (aux_sym_6933 aux_sym_9260)
open aux_sym_4504.K (aux_iff_lem_2089 aux_eq_lem_8832 aux_eq_lem_14076 aux_lem_33225 aux_lem_5129 aux_lem_3587 aux_iff_lem_611 aux_sym_10111)
variable {D : AuxStruct54} {d M N p j r : ℕ} {α β : aux_sym_5046 D.n ℚ} {γ : aux_sym_5527 D.n} {v : aux_sym_360 p}
  {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {C : D.AuxNs171} {g η : T.G} {A : Subgroup T.G}

theorem aux_lem_9608 (h : aux_sym_10430 D D d α) : ∃ A, aux_sym_2648 A = (d : ℚ) • α := (aux_iff_lem_2089.1 h).2.2.2.2.1
theorem aux_lem_6463 (h : aux_sym_9512 D r N α) (h' : aux_sym_9512 D r N β) : aux_sym_9512 D r N (α * β) := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨⟨j', b⟩, k', B, e'⟩ := h'
  obtain ⟨Z, z⟩ := aux_lem_9608 a
  refine ⟨⟨j + j', pow_add r j j' ▸ aux_lem_5129 a b⟩, k + k' + j, r ^ k • (Z * B) + r ^ (k' + j) • A, ?_⟩
  change _ = (N : ℚ) • aux_sym_2648 _ at e e' ⊢
  rw [map_add, map_nsmul, map_nsmul, map_mul, smul_add, smul_comm (N : ℚ), smul_comm (N : ℚ), ← mul_smul_comm, ← e, ← e', z]
  simp only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one]
  module
theorem aux_lem_26478 (h : aux_sym_9512 D r N α) : aux_sym_9512 D r N α⁻¹ := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨Z, z⟩ := aux_lem_9608 (aux_lem_33225 a)
  refine ⟨⟨j, aux_lem_33225 a⟩, k + j, -(Z * A), ?_⟩
  change _ = (N : ℚ) • aux_sym_2648 _ at e ⊢
  rw [map_neg, map_mul, smul_neg, ← mul_smul_comm, ← e, z]
  simp only [Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one, aux_eq_lem_14076 a]
  module
theorem aux_lem_27440 : aux_sym_9512 D r N 1 := ⟨⟨0, aux_lem_3587 (pow_zero r ▸ one_pos)⟩, 0, 0, by simp⟩
theorem aux_eq_lem_15517 (h : aux_sym_10430 D D d α) (x : aux_sym_3583 D.n ℚ) : α⁻¹ *ᵥ α *ᵥ x = x := by rw [mulVec_mulVec, aux_eq_lem_14076 h, one_mulVec]
theorem aux_sym_8744 (o : AuxNs895 T D) (P : aux_sym_5046 D.n ℚ → Prop) (a : P 1) (b : ∀ α β, P α → P β → P (α * β)) (c : ∀ α, P α → P α⁻¹) : ∃ Δ, AuxStruct114 o P Δ :=
  ⟨⟨⟨⟨{g | P (o.mat g)}, fun h k => (congrArg P (map_mul o.mat _ _)).mpr (b _ _ h k)⟩, (congrArg P (map_one o.mat)).mpr a⟩,
    fun h => (congrArg P (aux_lem_16098 o.mat _)).mpr (c _ h)⟩, fun _ => Iff.rfl⟩
theorem mem_of_coprime_lem_4 (p0 : p ≠ 0) (h : aux_sym_10430 D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ aux_decl_11 o (subgroupDef_39 v D (M * d ^ 2) j)) :
    η⁻¹ * g * η ∈ aux_decl_11 o (subgroupDef_39 v D M j) := by
  obtain ⟨δ, u, e⟩ := a
  exact (eq_of_coprime_lem_11 p0 h c u).imp fun γ w => ⟨w.1, by rw [map_mul, map_mul, aux_lem_16098, e, w.2]⟩
theorem mem_of_coprime_lem_3 (p0 : p ≠ 0) (h : aux_sym_10430 D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ aux_decl_11 o (subgroupDef_39 v D (M * d ^ 2) j)) :
    η * g * η⁻¹ ∈ aux_decl_11 o (subgroupDef_39 v D M j) := by
  simpa only [inv_inv] using mem_of_coprime_lem_4 (η := η⁻¹) p0 (aux_lem_16098 o.mat η ▸ aux_lem_33225 h) c a
theorem of_prime_coprime_lem (is : Is o 1 C M m) (M0 : 0 < M) (hp : p.Prime) (c : N.Coprime p) : AuxNs34 m (aux_decl_11 o (subgroupDef_39 v D (M * N) j)) :=
  ⟨(o.op _).2 ⟨_, Nat.mul_pos (Nat.mul_pos M0 (Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using c))) (pow_pos hp.pos j),
    fun _ γ a e => ⟨γ, aux_lem_22754 a, e⟩⟩, fun _ ⟨γ, a, e⟩ => (aux_sym_9676 is).2 ⟨γ, aux_sym_10111 (Dvd.intro _ rfl) a.1, e⟩,
    ⟨fun n a g => let ⟨_, b, e⟩ := (aux_sym_9676 is).1 g.2
      mem_of_coprime_lem_3 (η := g.1) (g := n.1) hp.ne_zero (e ▸ aux_lem_12499 b) (Nat.coprime_one_left p) (by rwa [one_pow, mul_one])⟩⟩
theorem aux_eq_lem_361 (C : D.AuxNs171) (h : γ ∈ D.aux_sym_5807 3) {a : aux_sym_3583 D.n ℚ} (k : ∀ y ∈ D.X, aux_sym_2902.aux_sym_8701 D y a) : aux_sym_9587 γ *ᵥ a = a := by
  obtain ⟨d, d0, A, e⟩ := aux_sym_9078.aux_sym_918.aux_lem_739 a
  replace e : aux_sym_7755 A = (d : ℚ) • a := funext fun i => (e i).symm
  have w := (C.wf _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => aux_sym_6933⟩)).2.2.2.2
  have : γ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((w (((γ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x u => by
      rw [show aux_sym_8218 (aux_sym_7755 A) = (d : ℝ) • aux_sym_8218 a from funext fun i => by simp [e, aux_sym_8218], mulVec_smul, k x u, smul_zero]) i)
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))
  have := congrArg aux_sym_7755 this
  rw [aux_sym_2902.aux_eq_lem_11509, e, mulVec_smul] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') this
theorem aux_lem_1683 (aux_sym_1168 : aux_sym_10087) {c : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} (b : aux_sym_6058 D c 𝔱) : aux_sym_1633 fun _ v => ∀ δ, aux_sym_6522 v c 𝔱 δ → complexDef_555 v.V δ ∧ complexDef_555 v.V δ⁻¹ := by
  obtain ⟨-, -, e, al, he⟩ := aux_sym_1168 D c 𝔱 b
  let E : aux_sym_5046 D.n aux_sym_4014 := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap aux_sym_4014 ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap aux_sym_4014 ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap aux_sym_4014 ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • aux_sym_135 c ∈ aux_sym_13 𝔱 := Submodule.smul_mem _ _
    (L.aux_lem_3956.2 fun φ => L.aux_lem_33201.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine of_prime_lem_133 (aux_lem_9917 (of_complex_lem_823 fun q : _ × _ => aux_mem_lem_463 (al q.1 q.2))
    (of_complex_lem_823 fun q : _ × _ => aux_mem_lem_463 (mem_algebraicClosure_iff.1 (E⁻¹ q.1 q.2).2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
  choose l hl using fun k => (he k).2 (aux_sym_7115 δ) (aux_lem_10617 hk.2.1.1) ((Submodule.span_le (p := LinearMap.eqLocus (aux_sym_7115 δ).mulVecLin .id)).2 (by
    rintro _ ⟨x, u, rfl⟩; exact (aux_sym_9275 δ x).symm.trans (by rw [fx x u]; rfl)))
  have u : ∀ k, μ k = 0 → V.valuation (l k) = 1 := fun k z => by
    simpa using ty (e k) 0 (l k) (e.ne_zero k) (by rw [hμ, z, Int.cast_zero]) (hl k)
  have key : ∀ β : aux_sym_5046 D.n ℚ, (∀ k, μ k = 0 → ∃ l ∈ V, aux_sym_7115 β *ᵥ e k = l • e k) → complexDef_555 V β := fun β h x aux_sym_8863 aux_sym_5653 i => by
    obtain ⟨a, aux_sym_7835, rfl⟩ : ∃ a : aux_sym_3583 D.n ℂ, (∀ k, a k ∈ V) ∧ x = ∑ k, a k • e k := ⟨x ᵥ* E⁻¹.map (algebraMap aux_sym_4014 ℂ),
      fun k => V.toSubring.sum_mem (t := .univ) fun t _ => V.mul_mem _ _ (aux_sym_8863 t) (v2 (t, k)), (vecMul_one x).symm.trans (by
        rw [← F, ← vecMul_vecMul, vecMul_eq_sum]; rfl)⟩
    have z : ad D.L ℂ (Complex.I • aux_sym_135 c) *ᵥ ∑ k, a k • e k = 0 := by
      rw [L.aux_sym_8511, smul_mulVec]; exact (congrArg _ (aux_sym_5653 c b.1.1)).trans (smul_zero _)
    simp only [mulVec_sum, mulVec_smul, hμ, smul_smul] at z
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_mem fun k _ => ?_
    obtain z | z := mul_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ z k)
    · simp [z]
    · obtain ⟨l, lv, w⟩ := h k z
      rw [mulVec_smul, w]; exact mul_mem (aux_sym_7835 k) (mul_mem lv (v1 (k, i)))
  refine ⟨key _ fun k z => ⟨_, (V.valuation_le_one_iff _).1 (u k z).le, hl k⟩, key _ fun k z =>
    ⟨(l k)⁻¹, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, u k z, inv_one]), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (fun w => by simpa [w] using u k z), ← mulVec_smul, ← hl, aux_lem_31895 (aux_eq_lem_14076 hk)]

theorem aux_sym_2311 (aux_sym_1168 : aux_sym_10087) (aux_sym_8806 : auxDef_13030) : coprimeDef_10 := fun D C M T o m M0 aux_sym_7414 is => by
  refine ⟨fun r N U => ?_, of_prime_lem_133 (aux_mem_lem_972 D.n M0) fun p V hp _ al lt N j c => ⟨aux_decl_11 o (subgroupDef_39 ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    of_prime_coprime_lem is M0 hp c, ?_, fun d η A' cd h l g a => mem_of_coprime_lem_3 hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      of_prime_lem_133 (aux_lem_9917 (aux_lem_1683 aux_sym_1168 b) (coprime_lem_5 M0)) fun p V hp _ ⟨aux_sym_5736, aux_sym_3979⟩ lt N j A δ cN l ty g hg fx => ?_⟩
  · obtain ⟨Δ, a⟩ := aux_sym_8744 o (aux_sym_9512 D r N) aux_lem_27440 (fun _ _ => aux_lem_6463) fun _ => aux_lem_26478
    refine (aux_sym_8744 o (auxDef_8318 r N U) ⟨aux_lem_27440, by simp, by simp⟩ (fun α β h k => ⟨aux_lem_6463 h.1 k.1, fun x u => ?_, fun x u => ?_⟩)
      fun α h => ⟨aux_lem_26478 h.1, fun x u => ?_, fun x u => ?_⟩).elim fun Δ' b => ⟨Δ, Δ', a, b⟩
    · rw [← mulVec_mulVec]; exact h.2.1 _ (k.2.1 x u)
    · rw [← mulVec_mulVec, k.2.2 x u, h.2.2 x u]
    · obtain ⟨_, k⟩ := h.1.1
      obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (α.mulVecLin.restrict h.2.1) from fun a b e =>
        Subtype.ext ((aux_eq_lem_15517 k _).symm.trans ((congrArg (α⁻¹ *ᵥ ·.1) e).trans (aux_eq_lem_15517 k _)))) ⟨x, u⟩
      rw [← show α *ᵥ z.1 = x from congrArg Subtype.val e, aux_eq_lem_15517 k]; exact z.2
    · exact (congrArg _ (h.2.2 x u).symm).trans (aux_eq_lem_15517 h.1.1.choose_spec x)
  · rintro rfl aux_sym_5446 aux_sym_3308
    have l := of_prime_coprime_lem (v := ⟨V, lt⟩) (j := 0) is M0 hp c
    have := l.2.2
    have := Fact.mk hp
    have : Finite (m.Γ ⧸ (aux_decl_11 o (subgroupDef_39 ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) := Nat.finite_of_card_ne_zero (m.op.2 _ l.1)
    obtain ⟨s, h_step_2333⟩ := exists_prime_orderOf_dvd_card' (G := m.Γ ⧸ (aux_decl_11 o (subgroupDef_39 ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) p aux_sym_3308
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨γ, u, f⟩ := (aux_sym_9676 is).1 g.2
    obtain ⟨e, e1, e2⟩ := aux_sym_61 hp (aux_lem_24486 al aux_sym_5446) (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ aux_sym_6933)
    exact e1 (h_step_2333 ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (g ^ e)).2 ⟨γ ^ e,
      aux_lem_22754 (aux_lem_26490 (pow_mem u e) (by rwa [pow_zero, mul_one])), (map_pow o.mat g.1 e).trans (by rw [f, map_pow])⟩))
  obtain rfl : A = aux_decl_11 o (subgroupDef_39 ⟨V, lt⟩ D (M * N) j) := Subgroup.ext l
  have aux_sym_966 := of_prime_coprime_lem (v := ⟨V, lt⟩) (j := j) is M0 hp cN
  obtain ⟨γ, hγ, e⟩ := (aux_sym_9676 is).1 hg
  obtain ⟨i, hk⟩ := ty.1
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat (δ * g * δ⁻¹))).1 ⟨_, rfl⟩
  obtain ⟨κ, hκ, w⟩ := aux_sym_8806 D d _ (aux_sym_326 ⟨V, lt⟩ D (M * N) j) hd (fun _ a => aux_sym_10111 (aux_sym_7414.mul_right N) a.1) (fun a k => by
    rw [map_mul, map_mul, aux_lem_16098, e, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_361 C (aux_sym_10111 aux_sym_7414 hγ)
      (aux_iff_lem_1804.1 (aux_sym_9275 _ a ▸ aux_lem_13568 (aux_lem_33225 hk) (aux_iff_lem_1804.2 k))), mulVec_mulVec, aux_eq_lem_8832 hk, one_mulVec]) fun y hy => by
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    obtain ⟨a, ⟨κ, u, w⟩, z⟩ := aux_decl_321 aux_sym_966.1 aux_sym_966.2.1 fx x
    exact ⟨κ, u, by rw [← o.eqv, z, aux_eq_lem_2915 w]⟩
  replace w : aux_sym_2648 γ.1 = (o.mat δ)⁻¹ * aux_sym_2648 κ.1 * o.mat δ := e.symm.trans (by
    rw [← show o.mat _ = aux_sym_2648 κ.1 from w, ← aux_lem_16098, ← map_mul, ← map_mul]; congr 1; group)
  refine ⟨γ, ⟨aux_lem_26490 hγ fun a b => ?_, (show aux_sym_3395 γ.1 = _ from w) ▸
    aux_lem_9826 hp.ne_zero hk (aux_sym_5736 lt _ ty).1 (aux_sym_5736 lt _ ty).2 (aux_lem_12499 hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := aux_lem_9608 hk
  obtain ⟨Z', z'⟩ := aux_lem_9608 (aux_lem_33225 hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := aux_sym_4504.K.aux_lem_3805 (show aux_sym_2648 _ = aux_sym_2648 _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      aux_eq_lem_14076 hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((aux_sym_3979.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (aux_sym_8451 hκ.1 t s).mul_left _).mul_right _

theorem aux_sym_7997 {V : ValuationSubring ℂ} {f : T.R} (h : f ∈ m.B V A) : IsIntegral (m.A V ⊤) f :=
  (Subring.closure_le (t := (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ a => a.2) h
theorem aux_sym_5387 (ta : aux_sym_7922.auxDef_3080) (h2 : aux_sym_7922.auxDef_11297) (aux_sym_7513 : idealRingHomDef_3) (aux_sym_2103 : complexDef_243) (aux_sym_6360 : coprimeDef_10) : coprimeDef_26 := fun D C M T o m M0 aux_sym_7414 is => by
  refine of_prime_lem_133 (aux_lem_9917 (aux_sym_2103 D C M T o m M0 aux_sym_7414 is).2 (aux_sym_6360 D C M T o m M0 aux_sym_7414 is).2.1) fun p V _ _ ⟨aux_sym_1028, aux_sym_6360⟩ lt aux_sym_6690 d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := aux_sym_1028 lt
  obtain ⟨k, hk⟩ : ∃ k, aux_sym_10430 D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := aux_sym_8744 o (fun α => ∃ k, aux_sym_10430 D D (d ^ k) α) ⟨0, aux_lem_3587 (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ aux_lem_5129 u w⟩) fun _ => .imp fun _ => aux_lem_33225
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have aux_sym_3549 := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, h_step_40520⟩ := aux_sym_6360 lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, aux_sym_9982, -⟩ := aux_sym_6360 lt _ 0 (aux_sym_3549.pow_left 2)
  have aux_sym_4369 := al.elim (fun a => ta T m V p G A l (aux_sym_9982 rfl (aux_lem_21119 (aux_lem_21119 a k) 2))) fun a => a _ A (aux_sym_3549.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (h_step_40520 _ η' A aux_sym_3549 hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (h_step_40520 _ η'⁻¹ A aux_sym_3549 (aux_lem_16098 o.mat η' ▸ aux_lem_33225 hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 aux_sym_4369 aux_sym_4369 c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ aux_sym_6690 _ _ _ hk a, fun a => ?_⟩
    have := aux_sym_6690 _ _ _ (aux_lem_33225 hk) a
    rwa [← aux_lem_16098, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (aux_sym_7513 T m V p G A l.1 l.2.1 aux_sym_4369).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, aux_sym_7997
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => aux_sym_961 m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← aux_eq_lem_12397, show a * η' = η' * (η'⁻¹ * a * η') by group, aux_eq_lem_12397, aux_sym_961 m i _ (c₂ a u)]
end aux_sym_6671.aux_sym_3000.aux_sym_2152
